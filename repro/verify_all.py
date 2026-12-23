#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Offline verifier of this release: python3 -B repro/verify_all.py

Python 3.11+ standard library only, no compiler and no network, about one minute on one core. It
checks the file manifest, the receipts and digests of the runs on two processor architectures, and
the mathematics itself (see checks.py). It then damages copies of the package and requires that
every damaged copy is rejected for the expected reason. Exit code 0 means that everything holds.
"""
import ast
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import checks as C  # noqa: E402
from checks import Bad, need  # noqa: E402

RECEIPTS = "repro/receipts/dual_isa_receipts.json"
RESULTS = "data/results"
NAMES = ("exactlp", "system", "barrier", "gi_covers")


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def read(root, rel):
    """Bytes of a shipped file; files stored compressed are read under their plain name."""
    path = root / rel
    return path.read_bytes() if path.is_file() else gzip.decompress((root / f"{rel}.gz").read_bytes())


def load(root, rel):
    return json.loads(read(root, rel))


def module(root, rel):
    spec = importlib.util.spec_from_file_location(Path(rel).stem, root / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------- package

def files_of(root):
    return {p.relative_to(root).as_posix() for p in root.rglob("*") if not p.is_dir() and ".git" not in p.relative_to(root).parts}


def check_sums(root):
    listed = {}
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        listed[name] = digest
    here = files_of(root) - {"SHA256SUMS"}
    need(here == set(listed), f"file set differs from SHA256SUMS: {sorted(here ^ set(listed))[:4]}")
    for name, digest in listed.items():
        need(sha((root / name).read_bytes()) == digest, f"checksum mismatch: {name}")
    return f"{len(listed)} files"


LABEL = re.compile(r"\b(?:R" r"E|B" r"DF?|P" r"OS)-\d|\bK" r"G ?#|\bexp" r"-[0-9a-f]{8}|\bg" r"p\d\d\b|priority\s+(?:is\s+)?un" r"assessed", re.I)


def check_hygiene(root):
    need(not (root / ".github").exists(), "workflow directory present")
    n = 0
    for name in files_of(root):
        if name.endswith(".pdf"):
            continue
        text = read(root, name.removesuffix(".gz")).decode("utf-8")
        hit = LABEL.search(text) or LABEL.search(name)
        need(hit is None, f"internal label in {name}: {hit and hit.group()}")
        n += 1
    return f"{n} text files, no workflow, no internal label"


CPP_TOKEN = re.compile(r"//[^\n]*|/\*.*?\*/|\"(?:\\.|[^\"\\])*\"|'(?:\\.|[^'\\])*'|[A-Za-z_]\w*|\d[\w.']*|\S", re.S)


def structure(name, text):
    """Hash of the code without comments and with every string literal blanked."""
    if name.endswith(".py"):
        tree = ast.parse(text)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                node.value = ""
        return sha(ast.dump(tree))
    tokens = [t for t in CPP_TOKEN.findall(text) if not t.startswith(("//", "/*"))]
    return sha("\n".join('""' if t[0] == '"' else t for t in tokens))


def check_receipts(root):
    rec = load(root, RECEIPTS)
    for name, info in rec["sources"].items():
        text = (root / name).read_text(encoding="utf-8")
        need(sha(text) == info["published_sha256"], f"source hash mismatch: {name}")
        if sys.version_info[:2] == tuple(rec["structure_python"]) or name.endswith(".cpp"):
            need(structure(name, text) == info["structure_sha256"], f"structure hash mismatch: {name}")
    need(tuple(rec["computations"]) == NAMES, "list of computations")
    for name, comp in rec["computations"].items():
        for kind in ("executed_runs", "published_source_runs"):
            runs = comp[kind]
            need(sorted(r["isa"] for r in runs) == ["aarch64", "x86_64"], f"{name}: {kind} do not cover both architectures")
            need(all(r["verdict"] == "PASS" for r in runs), f"{name}: a run did not pass")
        need({r["digest"] for r in comp["executed_runs"]} == {comp["executed_digest"]}, f"{name}: architectures disagree")
        got = {f: sha(read(root, f"{RESULTS}/{f}")) for f in comp["output_sha256"]}
        need(got == comp["output_sha256"], f"{name}: shipped output differs from the receipt")
        need(all(r["output_sha256"] == got for r in comp["published_source_runs"]), f"{name}: architectures disagree on the published source")
        need(sha(canon(got)) == comp["published_digest"], f"{name}: published digest does not recompute")
    comps = rec["computations"]
    need(sha(read(root, f"{RESULTS}/barrier_summary.json").rstrip(b"\n")) == comps["barrier"]["executed_digest"], "barrier: executed digest does not recompute")
    need(sha(json.dumps(comps["system"]["digest_payload"], sort_keys=True)) == comps["system"]["executed_digest"], "system: executed digest does not recompute")
    part = comps["exactlp"]["digest_payload"]
    report = {**load(root, f"{RESULTS}/exactlp_report.json"), "test_records_sha256": part["test_records_sha256"]}
    need(sha(canon({**part["hashes"], "py_summary": report, "cpp_verified_summary": load(root, f"{RESULTS}/exactlp_crosscheck.json")})) == comps["exactlp"]["executed_digest"],
         "exactlp: executed digest does not recompute")
    return "4 computations, 8 executed runs and 8 runs of the published source agree; 4 published and 3 executed digests recomputed"


# ---------------------------------------------------------------- mathematics

def check_identity(root):
    points = load(root, "src/barrier/points_ab.json")
    text = C.farkas_identity(points)
    rows = {r[1]: r[2].c for r in module(root, "src/barrier/rows.py").forms()}
    names = ("X - Y >= 0", "JM - 2X - Y >= 0", "w > 0", "3*eps1 - (x - 2f) > 0", "3*eps2 - (y - 2f) > 0")
    need([rows[n] for n in names] == C.five_rows(), "the five rows differ from src/barrier/rows.py")
    stated = load(root, f"{RESULTS}/barrier_summary.json")["every_slope"]["at_and_above"]
    need({r[1]: r[2] for r in stated["weights"]} == dict(zip(names, C.FIVE)), "weights differ from the shipped result")
    return text


def check_barrier(root):
    R = module(root, "src/barrier/rows.py")
    need((len(R.BRANCHES), len(R.VARS), len(R.COMMON)) == (88, 28, 82), "size of the system")
    return C.barrier_verdicts(R, read(root, f"{RESULTS}/barrier_certs.dat").decode(), load(root, f"{RESULTS}/barrier_table.json"))


def check_families(root):
    return C.families(module(root, "src/barrier/rows.py"), load(root, f"{RESULTS}/barrier_summary.json"))


def check_leaf(root):
    return C.full_leaf(module(root, "src/system/chain_system.py"), load(root, "src/barrier/points_ab.json"))


def check_limit_set(root):
    return C.limit_set(module(root, "src/barrier/rows.py"), module(root, "src/exactlp/exact_lp.py"), load(root, f"{RESULTS}/barrier_summary.json"))


def check_corpus(root):
    text = read(root, "data/certs_115_137.dat")
    need(sha(text) == load(root, f"{RESULTS}/exactlp_report.json")["anchor_sha256"], "corpus hash differs from the report")
    return C.corpus_replay(text.decode())


def check_covers(root):
    s = load(root, f"{RESULTS}/gi_covers_summary.json")
    return "; ".join((C.counts(s), C.corner(s), C.emitted_covers(load(root, f"{RESULTS}/gi_covers.json")), C.covers_at_b(load(root, "src/barrier/points_ab.json"), s)))


def at_pointer(obj, pointer):
    for key in pointer.split("/")[1:]:
        key = key.replace("~1", "/").replace("~0", "~")
        obj = obj[int(key)] if isinstance(obj, list) else obj[key]
    return obj




def check_strict_rows(root):
    rec = load(root, RECEIPTS)["strict_rows_erratum"]
    runs = rec["executed_runs"]
    need(sorted(r["isa"] for r in runs) == ["aarch64", "x86_64"], "strict_rows: executed_runs do not cover both architectures")
    need(all(r["verdict"] == "PASS" and r["cpp_verified"] == 256 for r in runs), "strict_rows: run did not PASS with 256 C++ checks")
    need({r["digest"] for r in runs} == {rec["executed_digest"]}, "strict_rows: architectures disagree")
    raw = read(root, rec["distributed_summary"])
    need(sha(raw) == rec["distributed_summary_sha256"], "strict_rows: distributed summary hash mismatch")
    s = json.loads(raw)
    need(s["verdict"] == "PASS", "strict_rows: summary verdict is not PASS")
    need(s["largest_threshold_with_strict_rows"] == "115/137", "strict_rows: threshold changed")
    law = s["law"]
    need((law["systems"], law["pairs"], law["keep_the_threshold"], law["close"], law["rows"]) == (256, 128, 128, 0, 28288), "strict_rows: law counts mismatch")
    need(law["rows_with_an_absolute_term"] == [] and law["mixes_that_fail"] == [], "strict_rows: homogeneity or mix failed")
    need(s["interval_witness"]["sweep"]["accepted"] == 75 and s["reach"]["strict_now"] == 83 and s["reach"]["A+_strict"] is True, "strict_rows: interval witness failed")
    need(len(s["negative_controls"]) == 10 and all(v["rejected"] is True for v in s["negative_controls"].values()), "strict_rows: negative controls failed")
    return "256 systems, 128 weak/strict pairs (0 closed), 28,288 homogeneous rows, 83 slacked rows strict at A+, 10 controls, x86_64 == aarch64"


def check_headlines(root):
    """Every quoted number is the value at a JSON pointer, and its printed form occurs in the paper."""
    entries = load(root, f"{RESULTS}/headline_values.json")["entries"]
    paper = re.sub(r"\s+", " ", (root / "paper/main.tex").read_text(encoding="utf-8"))
    need(len({e["id"] for e in entries}) == len(entries) >= 60, "headline ids")
    cache = {}
    for e in entries:
        doc = cache.setdefault(e["file"], load(root, e["file"]))
        try:
            got = at_pointer(doc, e["pointer"])
        except (KeyError, IndexError, ValueError):
            raise Bad(f"{e['id']}: pointer does not resolve") from None
        got = len(got) if e.get("measure") == "length" else got
        need(got == e["value"] and type(got) is type(e["value"]), f"{e['id']}: value differs from its source")
        need(e["in_paper"] in paper, f"{e['id']}: {e['in_paper']!r} is not in the paper")
    return f"{len(entries)} values match their JSON pointers and occur in the paper"


CHECKS = {
    "sha256sums": check_sums, "hygiene": check_hygiene, "receipts": check_receipts, "farkas_identity": check_identity,
    "witness_families": check_families, "points_on_full_leaf": check_leaf, "limit_set": check_limit_set,
    "barrier_verdicts": check_barrier, "certificate_corpus": check_corpus, "covers": check_covers,
    "strict_rows": check_strict_rows, "headline_values": check_headlines,
}


# ---------------------------------------------------------------- negative controls

def edit(root, rel, old, new):
    text = read(root, rel).decode("utf-8")
    if old not in text:
        raise RuntimeError(f"stale control: {old!r} not in {rel}")
    data = text.replace(old, new, 1).encode()
    path = root / rel
    path.write_bytes(data) if path.is_file() else (root / f"{rel}.gz").write_bytes(gzip.compress(data, mtime=0))


def edit_json(root, rel, change):
    doc = load(root, rel)
    change(doc)
    (root / rel).write_text(json.dumps(doc), encoding="utf-8")


def wrong_weight(root):
    C.farkas_identity(load(root, "src/barrier/points_ab.json"), (5, 10, 36, 3, 4))


def claim_feasible(root):
    """Move the surviving branch from 162/193 to 115/137."""
    def change(d):
        slope = {e["T/K"]: e for e in d["slopes"]}
        slope["115/137"]["feasible"] = slope["162/193"]["feasible"]
    edit_json(root, f"{RESULTS}/barrier_table.json", change)


def cheap_cover(root):
    """Shrink B C I at the point B: the search must then find covers that fit."""
    edit_json(root, "src/barrier/points_ab.json", lambda d: d["B"]["point"].update(YI=5))


CONTROLS = [
    ("changed_byte", "sha256sums", lambda r: edit(r, "README.md", "137", "138"), "checksum mismatch"),
    ("unlisted_file", "sha256sums", lambda r: (r / "extra.txt").write_text("x"), "file set differs"),
    ("workflow_added", "hygiene", lambda r: (r / ".github/workflows").mkdir(parents=True), "workflow directory"),
    ("internal_label", "hygiene", lambda r: (r / "note.md").write_text("see R" "E-1234"), "internal label"),
    ("changed_code", "receipts", lambda r: edit(r, "src/barrier/rows.py", "JM = 11 * K", "JM = 12 * K"), "source hash mismatch"),
    ("changed_result", "receipts", lambda r: edit(r, f"{RESULTS}/gi_covers_summary.json", "4082/21", "4083/21"), "shipped output differs"),
    ("one_architecture_differs", "receipts", lambda r: edit_json(r, RECEIPTS, lambda d: d["computations"]["barrier"]["executed_runs"][0].update(digest="0" * 64)), "architectures disagree"),
    ("one_architecture_missing", "receipts", lambda r: edit_json(r, RECEIPTS, lambda d: d["computations"]["gi_covers"]["executed_runs"].pop()), "both architectures"),
    ("wrong_farkas_weight", None, wrong_weight, "weighted sum of the five rows"),
    ("moved_box_row", "farkas_identity", lambda r: edit(r, "src/barrier/rows.py", "JM = 11 * K", "JM = 12 * K"), "five rows differ"),
    ("moved_slope_of_a", "farkas_identity", lambda r: edit_json(r, "src/barrier/points_ab.json", lambda d: d["A"].update(T=101)), "value at the points"),
    ("tilted_family", "witness_families", lambda r: edit_json(r, f"{RESULTS}/barrier_summary.json", lambda d: d["every_slope"]["below"]["over:s|gap:HLL"]["family_times_36"].update(w=[116, -137])), "family violates"),
    ("point_b_off_the_leaf", "points_on_full_leaf", lambda r: edit_json(r, "src/barrier/points_ab.json", lambda d: d["B"]["point"].update(R=4)), "B violates"),
    ("limit_set_enlarged", "limit_set", lambda r: edit_json(r, f"{RESULTS}/barrier_summary.json", lambda d: d["obstruction"]["ranges"]["R"].update(max="4/1")), "range of R"),
    ("forged_certificate", "barrier_verdicts", lambda r: edit(r, f"{RESULTS}/barrier_certs.dat", "\nW ", "\nW 1"), "certificate does not refute"),
    ("foreign_row", "barrier_verdicts", lambda r: edit(r, f"{RESULTS}/barrier_certs.dat", "\nR 1 ", "\nR 1 7"), "a row is not in the system"),
    ("feasible_claimed_at_115_137", "barrier_verdicts", claim_feasible, "two verdicts"),
    ("corpus_weight_changed", "certificate_corpus", lambda r: edit(r, "data/certs_115_137.dat", "W 0 0 49", "W 0 0 48"), "corpus hash differs"),
    ("shrunken_region", "covers", cheap_cover, "at B"),
    ("wrong_headline", "headline_values", lambda r: edit_json(r, f"{RESULTS}/headline_values.json", lambda d: d["entries"][0].update(value="114/137")), "value differs"),
    ("strict_rows_summary_tampered", "strict_rows", lambda r: edit_json(r, f"{RESULTS}/strict_rows_summary.json", lambda d: d.update(largest_threshold_with_strict_rows="114/137")), "distributed summary hash mismatch"),
    ("number_missing_from_paper", "headline_values", lambda r: edit_json(r, f"{RESULTS}/headline_values.json", lambda d: d["entries"][0].update(in_paper="116/137")), "is not in the paper"),
]


def run_controls(root):
    out = {}
    for name, check, damage, expect in CONTROLS:
        with tempfile.TemporaryDirectory(prefix="lp-barrier-control-") as tmp:
            copy = Path(tmp) / "pkg"
            shutil.copytree(root, copy, ignore=shutil.ignore_patterns(".git"))
            try:
                damage(copy)
                if check:
                    CHECKS[check](copy)
            except Bad as exc:
                need(expect in str(exc), f"control {name}: rejected for another reason: {exc}")
                out[name] = f"rejected: {exc}"
            else:
                raise Bad(f"control {name}: the damaged package was accepted")
    return out


def main():
    root = Path(__file__).resolve().parents[1]
    summary, failed = {"verdict": "PASS", "checks": {}}, []
    for name, check in CHECKS.items():
        try:
            summary["checks"][name] = f"PASS: {check(root)}"
        except Exception as exc:
            summary["checks"][name] = f"FAIL: {type(exc).__name__}: {exc}"
            failed.append(name)
    if not failed:
        try:
            summary["negative_controls"] = run_controls(root)
        except Exception as exc:
            summary["negative_controls"] = f"FAIL: {type(exc).__name__}: {exc}"
            failed.append("negative_controls")
    summary["scope"] = ("115/137 is the exact threshold of a linear relaxation of a local configuration system; "
                        "nothing here bounds f(k, 7) from below or above, and no feasible point is a hypergraph")
    if failed:
        summary.update(verdict="FAIL", failed=failed)
    print(json.dumps(summary, indent=1))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
