#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Run the four computations of this release again and compare them with the shipped results.

usage: run_all.py <output directory> [exactlp] [system] [barrier] [gi_covers] [--sanitizers]

Needs Python 3.11+ and a C++20 compiler (g++, or the one named in $CXX); no packages, no network.
Without names all four computations run, which takes ten to twenty minutes on one core. With
--sanitizers every C++ program is also built with UBSan + _GLIBCXX_DEBUG and with ASan + UBSan, and
all builds must print the same bytes. A computation passes if every output file has the hash
recorded in receipts/dual_isa_receipts.json.
"""
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
BUILDS = {
    "o3": ["-O3"],
    "ubsan": ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-D_GLIBCXX_DEBUG", "-fstack-protector-strong"],
    "asan": ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-static-libasan", "-fno-omit-frame-pointer"],
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def python(script, *args):
    run = subprocess.run([sys.executable, "-I", "-B", "-S", str(SRC / script), *map(str, args)], capture_output=True)
    if run.returncode:
        raise RuntimeError(f"{script} exited with {run.returncode}: {run.stderr.decode()[-2000:]}{run.stdout.decode()[-2000:]}")
    return run.stdout


def cpp(script, work, builds, call):
    """Build and run a C++ program; `call(exe, build)` returns the bytes that all builds must agree on."""
    first = None
    for build in builds:
        exe = work / f"{Path(script).stem}_{build}"
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", *BUILDS[build], "-Wall", "-Wextra", "-Werror",
                        "-o", str(exe), str(SRC / script)], check=True)
        got = call(exe, build)
        exe.unlink()
        if first is None:
            first = got
        elif got != first:
            raise RuntimeError(f"{script}: build {build} prints different bytes")
    return first


def execute(exe, *args):
    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:halt_on_error=1", UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1")
    run = subprocess.run([str(exe), *map(str, args)], capture_output=True, env=env)
    if run.returncode:
        raise RuntimeError(f"{exe.name} exited with {run.returncode}: {run.stderr.decode()[-2000:]}")
    return run.stdout


def exactlp(work, corpus, builds):
    parts = [work / n for n in ("roundtrip.dat", "solver_certs.dat", "fixtures", "report.json")]
    python("exactlp/test_exact_lp.py", corpus, *parts)
    out = cpp("exactlp/verify_exactlp.cpp", work, builds, lambda exe, _: execute(exe, corpus, *parts[:3]))
    return {"exactlp_report.json": parts[3].read_bytes(), "exactlp_crosscheck.json": out}


def system(work, corpus, builds):
    report = python("system/check_chain_system.py", corpus)
    return {"system_report.json": report,
            "system_crosscheck.json": cpp("system/crosscheck_chain_system.cpp", work, builds, lambda exe, _: execute(exe, corpus))}


def barrier(work, _corpus, _builds):
    out = work / "barrier_out"
    python("barrier/barrier.py", SRC / "exactlp/exact_lp.py", SRC / "system/chain_system.py", SRC / "barrier/points_ab.json", out, 200)
    return {n: (out / n).read_bytes() for n in ("barrier_summary.json", "barrier_table.json", "barrier_certs.dat")}


def gi_covers(work, _corpus, builds):
    def call(exe, build):
        files = [work / f"{build}_{n}" for n in ("gi_covers.json", "t6_positivity_rows.json")]
        return [execute(exe, *files), *(f.read_bytes() for f in files)]
    out = cpp("gi_covers/gi_covers.cpp", work, builds, call)
    return dict(zip(("gi_covers_summary.json", "gi_covers.json", "t6_positivity_rows.json"), out))


STEPS = {f.__name__: f for f in (exactlp, system, barrier, gi_covers)}


def main(argv):
    names = [a for a in argv[2:] if a in STEPS] or list(STEPS)
    if len(argv) < 2 or set(argv[2:]) - set(STEPS) - {"--sanitizers"}:
        print(__doc__, file=sys.stderr)
        return 2
    out = Path(argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    corpus = out / "certs_115_137.dat"
    corpus.write_bytes(gzip.decompress((ROOT / "data/certs_115_137.dat.gz").read_bytes()))
    path = ROOT / "repro/receipts/dual_isa_receipts.json"
    known = json.loads(path.read_text(encoding="utf-8"))["computations"] if path.is_file() else {}
    builds = list(BUILDS) if "--sanitizers" in argv else ["o3"]
    log, good = {"isa": platform.machine(), "builds": builds, "computations": {}}, True
    for name in names:
        work = out / f"work_{name}"
        work.mkdir(exist_ok=True)
        start = time.monotonic()
        files = STEPS[name](work, corpus, builds)
        for n, data in files.items():
            (out / n).write_bytes(data)
        got = {n: sha(data) for n, data in files.items()}
        want = known.get(name, {}).get("output_sha256")
        same = want is None or got == want
        good &= same
        log["computations"][name] = {"output_sha256": got, "wall_s": round(time.monotonic() - start, 1), "matches_receipt": same if want else None}
        print(name, "PASS" if same else "DIFFERS FROM RECEIPT", log["computations"][name]["wall_s"], "s", flush=True)
    (out / "run_log.json").write_text(json.dumps(log, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
