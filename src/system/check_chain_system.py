# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Faithfulness proof of chain_system.py against the shipped 115/137 certificates.

usage: check_chain_system.py certs_115_137.dat      (JSON report on stdout, exit 0 iff PASS)
"""
from collections import Counter, OrderedDict
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import chain_system as gs  # noqa: E402

BASE = (137, 115)
SLOPES = (BASE, (193, 162), (6, 5))
GUARD = 1 << 110
SCALE = 60  # every div divides it, so weighted sums stay integral at every slope
EXTENSION_GROUPS = ("nonneg", "gi_regions", "gi_forcing", "bgi_triple")
GI_HOST = "S9_core/oI_ok_e1a0_001_11_3e1_3e2"  # any main-chart leaf carries the same joint rows

# Feasible point of the 162/193 system, denominator 21: verify_nc09_162_193_feasible(), and for
# the joint regions the forced corner.
WITNESS_21 = dict(X=119, Y=119, w=1, C=0, Cp=0, D=1, Dp=0, R=89, S=89, i=400, j=236, o=1199, p=1686, q=948,
                  UG=90, UI=0, UGI=1360, U0=0, VG=0, VI=89, VGI=1361, V0=0, ZG=118, ZI=118, ZGI=0, Z0=799,
                  XG=1035, X0=533, YI=1036, Y0=532, GI=2721, OGI=0)


def load_certs(path):
    certs = []
    with open(path) as fh:
        tag, total = fh.readline().split()
        if tag != "CERTS_V1":
            raise ValueError("not a CERTS_V1 file")
        for _ in range(int(total)):
            tag, group, name, ncols, nrows, den = fh.readline().split()
            cols = fh.readline().split()
            weights = fh.readline().split()
            rows = [fh.readline().split() for _ in range(int(nrows))]
            if (tag, cols[0], weights[0]) != ("CERT", "COLS", "W") or any(r[0] != "R" for r in rows):
                raise ValueError(f"malformed certificate {group}/{name}")
            cert = {"group": group, "label": f"{group}/{name}", "den": int(den), "cols": cols[1:],
                    "w": [int(v) for v in weights[1:]],
                    "rows": [(r[1] == "1", [int(v) for v in r[2:]]) for r in rows]}
            if (cert["cols"][0] != "H" or len(cert["cols"]) != int(ncols) or len(cert["w"]) != int(nrows)
                    or any(len(v) != int(ncols) for _, v in cert["rows"]) or cert["den"] < 1):
                raise ValueError(f"malformed certificate {group}/{name}")
            certs.append(cert)
        if fh.read().strip():
            raise ValueError("trailing data")
    return certs


def cert_rows(label, k, t):
    """Generated rows that mirror the certificate of a leaf."""
    group = label.partition("/")[0]
    return [r for r in gs.system(k, t, label) if r["group"] == group]


def file_row(cert, row):
    """SCALE times a generated row at the certificate's scale and sign: -row_den/div * (const, coeffs)."""
    if set(row["coeffs"]) - set(cert["cols"]) or SCALE % row["div"]:
        raise ValueError(f"{cert['label']}: {row['src']} does not fit the certificate columns")
    factor = -cert["den"] * (SCALE // row["div"])
    vec = [row["const"]] + [row["coeffs"].get(v, 0) for v in cert["cols"][1:]]
    return row["strict"], [factor * v for v in vec]


def same_rows(cert, rows):
    return len(rows) == len(cert["rows"]) and all(
        file_row(cert, r) == (strict, [SCALE * v for v in vec]) for r, (strict, vec) in zip(rows, cert["rows"]))


def combine(cert, rows, weights=None):
    """(column sums, strict weight, largest partial sum) of the weighted rows, all times SCALE."""
    weights = cert["w"] if weights is None else weights
    if len(weights) != len(rows) or min(weights) < 0:
        return None
    sums, strict, peak = [0] * len(cert["cols"]), 0, 0
    for weight, row in zip(weights, rows):
        if weight:
            is_strict, vec = file_row(cert, row)
            strict += weight * is_strict
            for n, v in enumerate(vec):
                sums[n] += weight * v
                peak = max(peak, abs(sums[n]))
    if peak > GUARD:
        raise OverflowError(cert["label"])
    return sums, strict, peak


def refutes(cert, rows, weights=None):
    """Rows R . (H, vars) <= 0 (< 0 if strict), vars >= 0, H = 1 combine to a contradiction."""
    total = combine(cert, rows, weights)
    return total is not None and min(total[0]) >= 0 and (total[0][0] > 0 or total[1] > 0)


def normal(strict, const, coeffs):
    """Row divided by the gcd of its entries, orientation "<= 0" kept.

    The sign is not normalised away: X <= Y + w and X >= Y + w are different premises.
    """
    div = gcd(const, *coeffs.values()) or 1
    return strict, const // div, tuple(sorted((v, c // div) for v, c in coeffs.items() if c))


def normal_file(cert, row):
    strict, vec = row
    return normal(strict, vec[0], dict(zip(cert["cols"][1:], vec[1:])))


def normal_generated(row):
    return normal(row["strict"], -row["const"], {v: -c for v, c in row["coeffs"].items()})


def reconcile(certs, rows_of):
    """Per group: distinct normalised rows of the certificates against the generated ones."""
    groups = OrderedDict()
    for cert in certs:
        g = groups.setdefault(cert["group"], {"certs": 0, "file": set(), "used": set(), "gen": {}})
        g["certs"] += 1
        for weight, row in zip(cert["w"], cert["rows"]):
            key = normal_file(cert, row)
            g["file"].add(key)
            if weight:
                g["used"].add(key)
        for row in rows_of[cert["label"]]:
            g["gen"].setdefault(normal_generated(row), row["src"])
    table = OrderedDict()
    for name, g in groups.items():
        gen = set(g["gen"])
        table[name] = {
            "certs": g["certs"], "file_rows": len(g["file"]), "file_rows_with_weight": len(g["used"]),
            "generated_rows": len(gen), "in_both": len(gen & g["file"]),
            "missing_with_weight": len(g["used"] - gen), "missing_any": len(g["file"] - gen),
            "generated_not_in_file": sorted(g["gen"][k] for k in gen - g["file"]),
            "premises_never_weighted": sorted(g["gen"][k] for k in gen - g["used"]),
        }
    return table


def missing_rows(table):
    return sum(g["missing_any"] for g in table.values())


def combination(terms):
    """Exact symbolic sum of weight * row, rows in real scale and >= 0 orientation."""
    total = gs.Lin({})
    for weight, src in terms:
        total = total + weight * gs.ROWS[src][0]
    return total


def identities():
    K, T, L, JM, dl, cap = gs.K, gs.T, gs.L, gs.JM, gs.dl, gs.cap
    X, Y, w, C, Cp, D, Dp, R, S = (gs.sym(v) for v in ("X", "Y", "w", "C", "Cp", "D", "Dp", "R", "S"))
    U0, V0 = gs.sym("U0"), gs.sym("V0")
    row = {src: form for src, (form, _, _) in gs.ROWS.items()}
    checks = {
        "2cap + L - T == JM": 2 * cap + L - T == JM,
        "u == L + JM - X - 2Y + w": gs.u == L + JM - X - 2 * Y + w,
        "v0 == L + JM - 2X - Y + w": gs.v == L + JM - 2 * X - Y + w,
        "z == 2L - P + X + Y - w": gs.z == 2 * L - gs.P + X + Y - w,
        "g == Y - w, g' == X - w": gs.g == Y - w and gs.gp == X - w,
        "h == cap - X - D, h' == cap - Y - D'": gs.h == cap - X - D and gs.hp == cap - Y - Dp,
        "a == L + D - R, a' == L + D' - S": gs.a == L + D - R and gs.ap == L + Dp - S,
        "bG, bI == cap + 3 side - 2 side - 2w - ext":
            gs.bG == cap + 3 * Y - 2 * X - 2 * w - R and gs.bI == cap + 3 * X - 2 * Y - 2 * w - S,
        # The two Section 9 slack goals, the box and the order close exactly at 115/137.
        "S9 barrier: 3[3e1] + 3[3e2] + 10[box] + 5[order] + 36w == 2(115K - 137T)":
            combination([(3, "goal.S9.3e[1]"), (3, "goal.S9.3e[2]"), (10, "base.2x+y"), (5, "base.y<=x")]) + 36 * w
            == 2 * (115 * K - 137 * T),
        "offset e=1, a=1: 15X < 7JM - dl":
            combination([(7, "base.2x+y"), (1, "base.p>=x"), (1, "base.F_size"), (3, "F.j_ub[e=1]"),
                         (1, "strongF.C10a"), (1, "case.a=1")]) == 7 * JM - dl - 15 * X - 2 * D - R - 4 * w,
        "offset e=1, a=0: 25X < 14JM - cap":
            combination([(28, "base.2x+y"), (4, "base.q_triangle"), (4, "base.F_size"), (10, "F.j_ub[e=1]"),
                         (2, "strongF.C10o"), (2, "strongF.C11"), (6, "case.a=0")])
            == 2 * (14 * JM - cap) - 50 * X - 10 * D - 12 * w,
        "offset e=0, a=1: 9X < 4JM - dl":
            combination([(3, "base.2x+y"), (1, "base.a_ub"), (1, "base.p>=x"), (1, "base.F_size"), (3, "F.j_ub[e=0]"),
                         (1, "strongF.C10a"), (1, "case.a=1")]) == 4 * JM - dl - 9 * X - 3 * w,
        "(7JM - dl)/15 == dl exactly at 157/187": 7 * JM - 16 * dl == 157 * K - 187 * T,
        "H0/30 - (7JM - dl)/15 == (193T - 162K)/30":
            30 * (gs.H0 / 30 - (7 * JM - dl) / 15) == 193 * T - 162 * K,
        "F1 is the elimination of UG, UI, U0":
            combination([(1, "gi.U[<=]"), (1, "gi.c[>=]"), (1, "gi.a'[>=]"), (1, "gi.g")]) + U0
            == row["forcing F1"],
        "F2 is the elimination of VI, VG, V0":
            combination([(1, "gi.V[<=]"), (1, "gi.c'[>=]"), (1, "gi.a[>=]"), (1, "gi.g'")]) + V0
            == row["forcing F2"],
        "arm row on (B, G, I) follows from |G I| > 2Q/3 when 49T >= 41K":
            row["bgi.arm.hi"] == row["case.bgi.nonadm"] + X + Y + D + Dp + (49 * T - 41 * K) / 3,
        "|G I| >= y follows from |G I| > 2Q/3 when 5T >= 4K":
            row["case.bgi.gap.hi"] == row["case.bgi.nonadm"]
            + (row["base.2x+y"] + 2 * row["base.y<=x"]) / 3 + (5 * T - 4 * K) / 3,
    }
    # Contradictions that empty 16 of the 18 (B, G, I) sub-branches; each sum is a form in K, T only.
    reasons = {
        "admh": combination([(1, "bgi.adm.h")]) + D + X,
        "admhp": combination([(1, "bgi.adm.h'")]) + Dp + Y,
        "gaplo": combination([(1, "case.bgi.nonadm"), (1, "case.bgi.gap.lo")]),
        "armlo": combination([(1, "case.bgi.nonadm"), (1, "case.bgi.arm.lo")]),
    }
    closed = {name: set(form.c) <= {"K", "T"} and all(value(form, k, t) <= 0 for k, t in ((6, 5), (1, 1)))
              for name, form in reasons.items()}
    live = [s for s in gs.gi_branches()[1:]
            if not any(closed[name] and f".{name}." in s + "." for name in reasons)]
    checks["only two (B, G, I) sub-branches can be nonempty for T/K >= 5/6"] = (
        all(closed.values()) and live == ["@gi.armhi.admno.gaphi", "@gi.armoff.admno.gaphi"])
    for name, (form, _) in gs.SIDE_CONDITIONS.items():
        checks[f"side condition {name} on [5/6, 7/8]"] = (
            set(form.c) <= {"K", "T"} and all(value(form, k, t) >= 0 for k, t in ((6, 5), (8, 7))))
    return checks


def value(form, k, t):
    return form.c.get("K", 0) * k + form.c.get("T", 0) * t


def offset_supremum(certs):
    """sup X = 79/15 over the four offset leaves at (137, 115), below the claimed 53/10.

    identities() bounds three leaves, by 79/15, 129/25 and 43/9; the fourth is empty because its
    certificate does not weight the claim. The value is approached in e = 1, a = 1: the closed
    system contains a point with X = 79/15 and the strict one is not empty, so by convexity the
    segment between the two points is feasible up to its end.
    """
    rows = cert_rows("offset/e1_a1:X", *BASE)[:-1]
    zero = dict(C=0, Cp=0, R=0, S=0)
    end = {v: Fraction(n, 15) for v, n in dict(
        zero, X=79, Y=22, w=0, D=0, Dp=57, p=814, q=506, i=242, j=44, o=735).items()}
    inside = {v: Fraction(n, 10) for v, n in dict(
        zero, X=50, Y=18, w=1, D=2, Dp=34, p=540, q=337, i=160, j=33, o=493).items()}
    closed = [dict(r, strict=False) for r in rows]
    unweighted = [c["w"][-1] == 0 for c in certs if c["label"] == "offset/e0_a0:X"]
    return (not violated(closed, end) and not violated(rows, inside) and unweighted == [True]
            and Fraction(79, 15) == max(Fraction(79, 15), Fraction(129, 25), Fraction(43, 9)) < Fraction(53, 10))


def violated(rows, point):
    out = []
    for row in rows:
        v = row["const"] + sum(c * point[name] for name, c in row["coeffs"].items())
        if v < 0 or (v == 0 and row["strict"]):
            out.append(row["src"])
    return out


def lift_audit(forms):
    """Largest |cK|, |cT|. Two integer forms with the same value at (137, 115) differ by a
    multiple of (115, -137), so a form with |cT| <= 68 is the only one of that size."""
    height = max(max(abs(ck), abs(ct)) for _, ck, ct in forms)
    return height, height <= 57 and all(c1 == 0 for c1, _, _ in forms)


def slope_window(certs, rows_of):
    """How many weight vectors stay valid for every T/K >= 115/137, and for every slope.

    Column sums do not depend on the slope; the constant sum is the linear form sK*K + sT*T.
    """
    upward = every = 0
    for cert in certs:
        sk = st = Fraction(0)
        strict = 0
        for weight, row in zip(cert["w"], rows_of[cert["label"]]):
            scale = Fraction(-weight * cert["den"], row["div"])
            sk += scale * row["form"][1]
            st += scale * row["form"][2]
            strict += weight * row["strict"]
        upward += strict > 0 and st >= 0 and sk * BASE[0] + st * BASE[1] >= 0
        every += strict > 0 and st == sk == 0
    return upward, every


def canonical_text(k, t):
    """Text hashed by both generators: all leaves, then the joint blocks, in label order."""
    yield f"SLOPE {k} {t}\n"
    joint_vars = set(gs.VARIABLES["gi"])
    for label in sorted(gs.branches() + gs.gi_branches()):
        if label[0] == "@":
            rows = [r for r in gs.system(k, t, GI_HOST + label) if r["group"] in EXTENSION_GROUPS[1:]
                    or (r["group"] == "nonneg" and set(r["coeffs"]) <= joint_vars)]
        else:
            rows = gs.system(k, t, label)
        yield f"B {label}\n"
        for r in rows:
            coeffs = "".join(f" {v}={c}" for v, c in sorted(r["coeffs"].items()))
            yield f"{int(r['strict'])} {r['div']} {r['const']}{coeffs}\n"


def hashes():
    total, slopes = hashlib.sha256(), OrderedDict()
    for k, t in SLOPES:
        one = hashlib.sha256()
        for line in canonical_text(k, t):
            one.update(line.encode())
            total.update(line.encode())
        slopes[f"{k}/{t}"] = one.hexdigest()
    tags = hashlib.sha256()
    for src, (_, _, note) in sorted(gs.ROWS.items()):
        tags.update(f"{src}\t{note}\n".encode())
    return total.hexdigest(), slopes, tags.hexdigest()


def raises(call):
    try:
        call()
    except (ValueError, TypeError):
        return True
    return False


def negative_controls(certs, rows_of):
    """Each entry: what was broken, what the checks reported, whether it was rejected.

    Re-verification with the shipped weights is blind to three kinds of error: a tightened row,
    a consistent renaming of variables, and any slope above 115/137. For those the control must
    be stopped by the row-by-row identity check (weights_blind = True).
    """
    total = len(certs)
    out = OrderedDict()

    def run(name, transform, weights_blind=False):
        verified = identical = 0
        for cert in certs:
            rows = transform(cert, [dict(r) for r in rows_of[cert["label"]]])
            verified += refutes(cert, rows)
            identical += same_rows(cert, rows)
        out[name] = {"reverified": verified, "identical": identical, "weights_blind": weights_blind,
                     "rejected": identical < total and (verified < total) != weights_blind}

    def on_row(src, change):
        def transform(_, rows):
            for r in rows:
                if r["src"] == src:
                    change(r)
            return rows
        return transform

    def bump(amount):
        return lambda r: r.update(const=r["const"] + amount)

    run("NC01 JM + 1 (loosens the box 2X + Y <= JM)", on_row("base.2x+y", bump(1)))
    run("NC02 JM - 1 (tightens the box)", on_row("base.2x+y", bump(-1)), weights_blind=True)

    def at_slope(k, t):
        def transform(_, rows):
            for r in rows:
                c1, ck, ct = r["form"]
                r["const"] = c1 + ck * k + ct * t
            return rows
        return transform

    run("NC03 K and T swapped", at_slope(115, 137), weights_blind=True)
    run("NC04 rows of (193, 162) against the 115/137 certificates", at_slope(193, 162))
    run("NC05 premise o + p + q <= K removed",
        on_row("base.F_size", lambda r: r.update(const=0, coeffs={}, strict=False)))

    def all_rows(change):
        def transform(_, rows):
            for r in rows:
                change(r)
            return rows
        return transform

    run("NC06 strict flags cleared", all_rows(lambda r: r.update(strict=False)))
    run("NC07 file rows read as R.(H, vars) >= 0",
        all_rows(lambda r: r.update(const=-r["const"], coeffs={v: -c for v, c in r["coeffs"].items()})))
    mirror = {"C": "Cp", "Cp": "C", "D": "Dp", "Dp": "D", "R": "S", "S": "R"}
    run("NC08 replies G and I exchanged",
        all_rows(lambda r: r.update(coeffs={mirror.get(v, v): c for v, c in r["coeffs"].items()})), weights_blind=True)

    def other_branch(cert, rows):
        head, sep, tail = cert["label"].partition("_e1a0_1")
        return cert_rows(f"{head}_e1a0_0{tail}", *BASE) if sep else rows

    run("NC09 leaf b1 = 1 rebuilt as b1 = 0", other_branch)

    # NC10: a form that agrees at (137, 115) only. Invisible to the certificates at that slope.
    alias = {label: [dict(r) for r in rows] for label, rows in rows_of.items()}
    for rows in alias.values():
        for r in rows:
            if r["src"] == "base.2x+y":
                c1, ck, ct = r["form"]
                r["form"] = [c1, ck - 115, ct + 137]
    unseen = all(r["form"][1] * 137 + r["form"][2] * 115 == r["const"] for rows in alias.values() for r in rows)
    small = lift_audit([r["form"] for rows in alias.values() for r in rows])[1]
    upward = slope_window(certs, alias)[0]
    out["NC10 JM = 11K - 13T replaced by the alias -104K + 124T"] = {
        "same_values_at_137_115": unseen, "lift_audit_passes": small, "valid_above_115_137": upward,
        "rejected": unseen and not small and upward < total}

    cut = {label: [r for r in rows if r["src"] != "case.I3[b1=0]"] for label, rows in rows_of.items()}
    lost = sum(g["missing_with_weight"] for g in reconcile(certs, cut).values())
    out["NC11 generator without the row case.I3[b1=0]"] = {"missing_with_weight": lost, "rejected": lost > 0}

    forged = [dict(certs[0], rows=[(s, list(v)) for s, v in certs[0]["rows"]])]
    forged[0]["rows"][0][1][1] += 1
    lost = missing_rows(reconcile(forged, rows_of))
    out["NC12 one coefficient of a certificate row changed"] = {"missing_any": lost, "rejected": lost > 0}

    lighter = 0
    for cert in certs:
        weights = list(cert["w"])
        weights[next(n for n, v in enumerate(weights) if v)] -= 1
        lighter += refutes(cert, rows_of[cert["label"]], weights)
    out["NC13 one active weight lowered by 1"] = {"reverified": lighter, "rejected": lighter < total}

    point = {v: Fraction(n, 21) for v, n in WITNESS_21.items()}
    leaf = GI_HOST + "@gi.armhi.admno.gaphi"
    moved = {}
    for var, delta in (("X", 1), ("UGI", -1), ("R", 1), ("GI", 31)):
        near = dict(point)
        near[var] += Fraction(delta, 21)
        moved[f"{var} {delta:+d}/21"] = violated(gs.system(193, 162, leaf), near)
    out["NC14 162/193 witness moved off the constraints"] = {
        "violated": moved, "rejected": all(moved.values())}

    bad_calls = {
        "not coprime": lambda: gs.system(274, 230, GI_HOST), "T >= K": lambda: gs.system(115, 137, GI_HOST),
        "float slope": lambda: gs.constants(137.0, 115), "bool slope": lambda: gs.constants(True, 1),
        "unknown group": lambda: gs.system(*BASE, "S8_core/x"),
        "unknown goal": lambda: gs.system(*BASE, "cross_pre/oI_ok_e1a0_000:zz"),
        "truncated leaf": lambda: gs.system(*BASE, "S9_core/oI_ok_e1a0_000_11_m1y"),
        "type-4-free triple in noG4I4": lambda: gs.system(*BASE, "noG4I4/oI_ok_e1a0_000_011"),
        "I1 leaf under oI_ok": lambda: gs.system(*BASE, "oIhi_I1_G4/oI_ok_e1a0_100_0"),
        "joint rows on a lemma chart": lambda: gs.system(*BASE, "middle/3p_0:c1@gi"),
        "unknown joint suffix": lambda: gs.system(*BASE, GI_HOST + "@gi.armhi"),
        "float coefficient": lambda: 0.5 * gs.K,
    }
    refused = {name: raises(call) for name, call in bad_calls.items()}
    out["NC15 malformed slopes, labels and coefficients"] = {"refused": refused, "rejected": all(refused.values())}
    return out


def pinned_rows(certs, rows_of):
    """Rows with weight, and those among them whose constant cannot be loosened by one unit."""
    weighted, pinned = set(), set()
    for cert in certs:
        rows = rows_of[cert["label"]]
        sums, strict, _ = combine(cert, rows)
        for weight, row in zip(cert["w"], rows):
            if weight:
                weighted.add(row["src"])
                left = sums[0] - weight * cert["den"] * (SCALE // row["div"])
                if left < 0 or (left == 0 and strict == 0):
                    pinned.add(row["src"])
    return weighted, pinned


def main(path):
    certs = load_certs(path)
    labels = gs.branches()
    rows_of = {label: cert_rows(label, *BASE) for label in labels}
    tree_ok = len(set(labels)) == len(labels) and sorted(labels) == sorted(c["label"] for c in certs)
    if not tree_ok:
        return {"verdict": "FAIL", "tree_matches": False}

    table = reconcile(certs, rows_of)
    identical = sum(same_rows(c, rows_of[c["label"]]) for c in certs)
    reverified = sum(refutes(c, rows_of[c["label"]]) for c in certs)
    columns_ok = all(gs.columns(c["label"]) == sorted(c["cols"][1:]) for c in certs)
    peak = max(combine(c, rows_of[c["label"]])[2] for c in certs)

    leaf_rows = {}
    for c in certs:
        for r in rows_of[c["label"]]:
            leaf_rows.setdefault(normal_generated(r), r["src"])
    extension, touching = OrderedDict((g, OrderedDict()) for g in EXTENSION_GROUPS), {}
    for suffix in gs.gi_branches():
        for r in gs.system(*BASE, GI_HOST + suffix):
            if r["group"] in extension:
                extension[r["group"]][r["src"]] = None
                if normal_generated(r) in leaf_rows:
                    touching[r["src"]] = leaf_rows[normal_generated(r)]
    for label in labels:
        for r in gs.system(*BASE, label):
            if r["group"] == "nonneg":
                extension["nonneg"][r["src"]] = None

    forms = [r["form"] for src in gs.ROWS for r in [gs._instantiate(src, "", *BASE)]]
    height, lift_ok = lift_audit(forms)
    upward, every = slope_window(certs, rows_of)
    checks = identities()
    checks["offset: sup X = 79/15 < 53/10 at (137, 115)"] = offset_supremum(certs)
    point = {v: Fraction(n, 21) for v, n in WITNESS_21.items()}
    witness = {}
    for bits in ("001", "101"):
        leaf = f"S9_core/oI_ok_e1a0_{bits}_11_3e1_3e2@gi.armhi.admno.gaphi"
        witness[leaf] = {"rows": len(gs.system(193, 162, leaf)), "violated": violated(gs.system(193, 162, leaf), point)}
    floor = gs.constants(6, 5)
    floor_ok = floor["dl"] == 0 and all(
        isinstance(v, int) for label in labels + [GI_HOST + s for s in gs.gi_branches()]
        for r in gs.system(6, 5, label) for v in [r["const"], r["div"], *r["coeffs"].values()])
    system_hash, slope_hashes, src_hash = hashes()
    controls = negative_controls(certs, rows_of)
    weighted, pinned = pinned_rows(certs, rows_of)

    ok = {
        "tree_matches": tree_ok,
        "columns_match": columns_ok,
        "no_missing_row": missing_rows(table) == 0,
        "all_rows_identical": identical == len(certs),
        "all_reverified": reverified == len(certs),
        # The two "admissible" branches of (B, G, I) assume h > Q/2 or h' > Q/2, which cross_pre refutes.
        "extension_rows_new": touching == {"bgi.adm.h": "goal.cross.2mG", "bgi.adm.h'": "goal.cross.2mI"},
        "lift_is_unique": lift_ok,
        "weights_valid_for_all_slopes_above": upward == len(certs),
        "identities": all(checks.values()),
        "witness_162_193": not any(w["violated"] for w in witness.values()),
        "floor_slope_5_6": floor_ok,
        "controls": all(c["rejected"] for c in controls.values()),
    }
    return {
        "verdict": "PASS" if all(ok.values()) else "FAIL",
        "checks": ok,
        "certificates": len(certs),
        "rows_compared": sum(len(c["rows"]) for c in certs),
        "certs_with_identical_rows": identical,
        "certs_reverified": reverified,
        "max_abs_partial_sum_x60": peak,
        "registry_rows": len(gs.ROWS),
        "reconciliation": table,
        "generated_no_certificate_uses": {g: [s for s in rows if s not in touching] for g, rows in extension.items()},
        "extension_rows_equal_to_certificate_rows": touching,
        "rows_with_weight": len(weighted),
        "rows_with_weight_pinned_to_one_unit": len(pinned),
        "rows_with_weight_and_slack": sorted(weighted - pinned),
        "largest_lift_coefficient": height,
        "weights_valid_for_every_slope_at_or_above_115_137": upward,
        "weights_valid_for_every_slope": every,
        "identities": checks,
        "witness_162_193": witness,
        "constants": {f"{k}/{t}": gs.constants(k, t) for k, t in SLOPES + ((187, 157),)},
        "system_hash": system_hash,
        "slope_hashes": slope_hashes,
        "src_hash": src_hash,
        "negative_controls": controls,
        "negative_controls_rejected": sum(c["rejected"] for c in controls.values()),
    }


if __name__ == "__main__":
    report = main(sys.argv[1])
    print(json.dumps(report, indent=1))
    sys.exit(0 if report["verdict"] == "PASS" else 1)
