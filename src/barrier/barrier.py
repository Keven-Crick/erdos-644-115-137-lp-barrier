# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact barrier of the upgraded (7,2) subsystem on [5/6, 115/137].

Usage: barrier.py <exact_lp.py> <chain_system.py> <points_ab.json> <out_dir> [kmax]

Independent cross-check of the barrier found with chain_system.py: the rows come from the barrier
specification and are compared with that generator only afterwards. Order of work: gates (c), (a),
(b) and (d), the points A and B; the strict rows behind the exclusion at 115/137; the argument in
(K, T); search and sweep as a redundancy check; ablation; negative controls; certificate file.
A failed gate stops the run before the search. Every verdict comes from exact_lp.decide and is
re-verified by exact_lp.verify_farkas_cert or exact_lp.verify_witness.

Writes barrier_certs.dat, barrier_table.json and barrier_summary.json to <out_dir>.
"""

from fractions import Fraction
import hashlib
import importlib.util
import json
from math import gcd
from pathlib import Path
import sys

LO, HI = (6, 5), (137, 115)  # (K, T) at the ends of the interval
NEAR = (193, 162)            # largest slope below 115/137 with K <= 200
SEARCH_KMAX = 1000
NC09 = {
    "X": Fraction(119, 21), "Y": Fraction(119, 21), "w": Fraction(1, 21),
    "C": Fraction(0), "Cp": Fraction(0), "D": Fraction(1, 21), "Dp": Fraction(0),
    "R": Fraction(89, 21), "S": Fraction(89, 21),
}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R = load("rows", Path(__file__).resolve().parent / "rows.py")
COMPARE = load("compare", Path(__file__).resolve().parent / "compare.py")
LP = None  # exact_lp, loaded in main from the pinned path


class Failed(Exception):
    """An internal re-verification or a calibration gate did not hold."""


def rat(q):
    q = Fraction(q)
    return f"{q.numerator}/{q.denominator}"


def slope(kt):
    return Fraction(kt[1], kt[0])


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


# --- one system ------------------------------------------------------------------------------
def row(form, k, t, text, strict=False):
    """An auxiliary row (a query about the system, not part of it) in decide() format."""
    return R.instantiate([("query", text, form, strict)], k, t)[0]


def shifted(r, delta):
    return {**r, "const": r["const"] + delta}


def fix(rows, point):
    """Substitute exact values for some variables."""
    out = []
    for r in rows:
        const = r["const"] + sum(v * point[n] for n, v in r["coeffs"].items() if n in point)
        out.append({**r, "const": const, "coeffs": {n: v for n, v in r["coeffs"].items() if n not in point}})
    return out


def links(rows, idx, cert):
    """Certificate rows idx are exactly the negated input rows, with the same strictness."""
    den, names = cert["row_den"], cert["cols"][1:]
    return all(
        cert["rows"][j] == [-den * rows[i]["const"]] + [-den * rows[i]["coeffs"].get(n, 0) for n in names]
        and cert["strict"][j] == int(rows[i]["strict"])
        for j, i in enumerate(idx)
    )


def closes(cert):
    """Every variable column sums to zero, so the certificate assumes no sign of any variable."""
    return all(sum(v * r[j] for v, r in zip(cert["w"], cert["rows"])) == 0 for j in range(1, len(cert["cols"])))


def reduced(rows, cert):
    """Support of a certificate once the two halves of each equality row are netted.

    decide() may weight both halves of `= 0`; the common part sums to zero and carries no
    information, so leaving it in would credit rows that do no work.
    """
    wts = list(cert["w"])
    for i, r in enumerate(rows):
        if r["row"].endswith("[>=]"):
            both = min(wts[i], wts[i + 1])
            wts[i] -= both
            wts[i + 1] -= both
    common = gcd(*wts)
    idx = [i for i, v in enumerate(wts) if v]
    return idx, {
        "group": cert["group"], "name": cert["name"], "row_den": cert["row_den"], "cols": cert["cols"],
        "w": [wts[i] // common for i in idx],
        "strict": [cert["strict"][i] for i in idx],
        "rows": [cert["rows"][i] for i in idx],
    }


def settle(rows, names):
    """Decide one system; return a verdict that has been re-verified on these rows."""
    res = LP.decide(rows, names)
    if res["status"] == "FEASIBLE":
        ok, why = LP.verify_witness(rows, names, res["witness"])
        if not ok:
            raise Failed(f"witness rejected: {why}")
        return {"feasible": True, "witness": res["witness"]}
    if res["status"] != "INFEASIBLE":
        raise Failed(f"unknown status {res['status']!r}")
    full = res["cert"]
    idx, cert = reduced(rows, full)
    for c, rows_used in ((full, range(len(rows))), (cert, idx)):
        ok, why = LP.verify_farkas_cert(c)
        if not ok or not closes(c) or not links(rows, rows_used, c):
            raise Failed(f"certificate rejected: {why}")
    support = [[rows[i]["src"], rows[i]["row"], v] for i, v in zip(idx, cert["w"])]
    return {"feasible": False, "cert": cert, "support": support}


def feasible(rows, names=None):
    return settle(rows, R.VARS if names is None else names)["feasible"]


# --- all branches at one slope ---------------------------------------------------------------
class Slopes:
    """Verdict of every branch at every slope asked for; each slope is decided once."""

    def __init__(self):
        self.done = {}
        self.lps = 0

    def at(self, k, t):
        if (k, t) in self.done:
            return self.done[k, t]
        rec = {"K": k, "T": t, "feasible": {}, "infeasible": {}, "narrow_feasible": []}
        for branch in R.BRANCHES:
            out = settle(R.system(k, t, branch), R.VARS)
            rec["feasible" if out["feasible"] else "infeasible"][branch] = out
        for branch in R.NARROW:
            if feasible(R.system(k, t, branch)):
                rec["narrow_feasible"].append(branch)
        self.lps += len(R.BRANCHES) + len(R.NARROW)
        rec["excluded"] = not rec["feasible"]
        # The narrow reading of "keeps only sigma_bound" replaces the over branches by weaker ones.
        arm = any(b.startswith("arm") for b in rec["feasible"])
        rec["narrow_excluded"] = not (arm or rec["narrow_feasible"])
        self.done[k, t] = rec
        return rec


# --- calibration gates -----------------------------------------------------------------------
CLAIMS = {
    "UGI": Fraction(1360, 21), "VGI": Fraction(1361, 21), "UI": Fraction(0), "VG": Fraction(0),
    "U0": Fraction(0), "V0": Fraction(0),
    "ZG": NC09["Y"] - NC09["w"], "ZI": NC09["X"] - NC09["w"],
}
S_MIN = Fraction(2721, 21)


def query(coeffs, op, val):
    """Row for sum(coeffs) op val, op in '<', '>', '<=', '>='."""
    sign = 1 if op[0] == ">" else -1
    text = "+".join(coeffs) + f" {op} {rat(val)}"
    return {"coeffs": {n: sign * v for n, v in coeffs.items()}, "const": -sign * Fraction(val),
            "strict": len(op) == 1, "src": "query", "row": text}


def gate_c():
    """2cap + L - T == JM, and no row divides by dl or JM."""
    every = R.forms() + [r for group in (R.BRANCHES, R.NARROW) for rows in group.values() for r in rows]
    out = {
        "identity": 2 * R.cap + R.L - R.T == R.JM,
        "rows_checked": len(every),
        "integer_coefficients": all(type(v) is int for _, _, form, _ in every for v in form.c.values()),
        "zeros": {},
    }
    for name, kt in (("dl", (6, 5)), ("JM", (13, 11))):
        out["zeros"][name] = {
            "slope": rat(slope(kt)),
            "vanishes": R.CONSTANTS[name].value(*kt, {}) == 0,
            "inside_interval": slope(LO) <= slope(kt) <= slope(HI),
            "rows_built": sum(len(R.system(*kt, b)) for b in R.BRANCHES),
        }
    out["ok"] = out["identity"] and out["integer_coefficients"] and all(
        z["vanishes"] and z["rows_built"] for z in out["zeros"].values())
    return out


def authority():
    """Derived sizes at the NC09 point as verify_nc09_162_193_feasible() computes them (scale 21)."""
    K, Q, P, L, Jmax = (21 * v for v in (193, 131, 100, 69, 17))
    X = Y = 119
    w, C, Cp, D, Dp, Rv, Sv = 1, 0, 0, 1, 0, 89, 89
    x, y, z = L + X, L + Y, (2 * L - P) + X + Y - w
    g, gp = Y - w, X - w
    h, c, a = (K - 2 * L) - X - D, x + C, L + D - Rv
    hp, cp, ap = (K - 2 * L) - Y - Dp, y + Cp, L + Dp - Sv
    bG = y + a + 2 * g + h - x - L
    bI = x + ap + 2 * gp + hp - y - L
    return {
        "x": x, "y": y, "z": z, "g": g, "gp": gp, "J": Jmax - 2 * X - Y, "Jp": Jmax - X - 2 * Y,
        "h": h, "hp": hp, "c": c, "cp": cp, "a": a, "ap": ap, "u": K - y - z, "v0": K - x - z,
        "bG": bG, "bI": bI, "eps1": bG - (Q - y - Sv), "eps2": bI - (Q - x - Rv),
    }


def forced(rows, coeffs, val):
    """Is sum(coeffs) = val forced by rows? Both strict sides must be infeasible."""
    sides = {op: settle(rows + [query(coeffs, op, val)], R.REGION_VARS) for op in "<>"}
    out = {"claim": rat(val), "confirmed": not any(v["feasible"] for v in sides.values())}
    if out["confirmed"]:
        used = {tuple(r[:2]) for v in sides.values() for r in v["support"] if r[0] != "query"}
        out["forced_by"] = sorted(r[1] for r in used)
    else:
        out["counterexample"] = next(v["witness"] for v in sides.values() if v["feasible"])
    return out


def region_rows_at_nc09(drop=None):
    rows = [r for r in R.instantiate(R.forms(), *NEAR) if r["src"] == "regions"]
    if drop is not None:
        rows = [r for r in rows if not r["row"].startswith(drop)]
    return fix(rows, NC09)


def gate_a():
    """The shipped 162/193 witness on the coordinate rows, and what the region rows force there."""
    coord = [r for r in R.instantiate(R.forms(), *NEAR) if r["src"] not in ("regions", "triple_BGI")]
    point = {n: rat(v) for n, v in NC09.items()}
    ok, why = LP.verify_witness(coord, R.COORD_VARS, point)
    ref = authority()
    ours = {n: 21 * R.DERIVED[n].value(*NEAR, NC09) for n in ref}
    rows = region_rows_at_nc09()
    s_form = {"UGI": 1, "VGI": 1, "extGI": 1}
    below = settle(rows + [query(s_form, "<", S_MIN)], R.REGION_VARS)
    out = {
        "coordinate_rows": len(coord), "coordinate_rows_hold": ok, "reason": why,
        "matches_cpp_authority": ours == ref,
        "tight_rows": [r["row"] for r in fix(coord, NC09) if r["const"] == 0],
        "forced": {n: forced(rows, {n: 1}, v) for n, v in CLAIMS.items()},
        "s_min": {
            "claim": rat(S_MIN), "lower_bound_confirmed": not below["feasible"],
            "attained": feasible(rows + [query(s_form, "<=", S_MIN)], R.REGION_VARS),
        },
        "extends_to_branches": [
            b for b in R.BRANCHES if feasible(fix(R.system(*NEAR, b), NC09), R.REGION_VARS)
        ],
    }
    out["ok"] = (
        ok and out["matches_cpp_authority"] and all(v["confirmed"] for v in out["forced"].values())
        and out["s_min"]["lower_bound_confirmed"] and out["s_min"]["attained"]
    )
    return out


def gate_b(slopes):
    """The shipped bound: every branch is infeasible at 115/137, under both readings of the > Q branch."""
    rec = slopes.at(*HI)
    return {"infeasible_branches": len(rec["infeasible"]), "branches": len(R.BRANCHES),
            "feasible_branches": sorted(rec["feasible"]), "narrow_reading_excluded": rec["narrow_excluded"],
            "ok": rec["excluded"] and rec["narrow_excluded"]}


# --- the points A (slope 5/6) and B (slope 115/137) of the generator --------------------------
MIXES = ((6, 5), (257, 215), (56, 47), (6856, 5755))  # slopes at which the mixes were reported


def read_points(path):
    """A and B as integer points of this encoding.

    The file has no D0, extG, extI. D0 is K - x - y; the exterior sizes are the generator's own,
    R - C and S - C' less the common part OGI. So |G| = K and |I| = K are tested here, not built in.
    """
    data = json.loads(path.read_text(encoding="utf-8"))
    out = {}
    for name in "AB":
        k, t, v = data[name]["K"], data[name]["T"], data[name]["point"]
        p = {n: v[n] for n in R.VARS if n in v}
        p.update(extGI=v["OGI"], extG=v["R"] - v["C"] - v["OGI"], extI=v["S"] - v["Cp"] - v["OGI"])
        p["D0"] = R.d0.value(k, t, p)
        if v["ZGI"] != 0 or v["GI"] != R.s.value(k, t, p):
            raise Failed(f"point {name}: ZGI = {v['ZGI']}, GI = {v['GI']} do not fit this encoding")
        out[name] = (k, t, p)
    return out


def scaled(point, num, den):
    return {n: rat(Fraction(v * num, den)) for n, v in point.items()}


def mix(points, k, t):
    """The combination a A + b B at (K, T) = (k, t); a > 0 exactly below 115/137, b >= 0 from 5/6."""
    (ka, ta, pa), (kb, tb, pb) = points["A"], points["B"]
    det = ka * tb - kb * ta
    a, b = Fraction(k * tb - kb * t, det), Fraction(ka * t - k * ta, det)
    return a, b, {n: rat(a * pa[n] + b * pb[n]) for n in pa}


def relaxed(rows, names=None):
    """The same rows with the strict sign of the named rows (default: of all) replaced by >=."""
    return [{**r, "strict": False} if names is None or r["row"] in names else r for r in rows]


def gate_d(points):
    """Every row at A (strict rows strictly) and at B (strict signs relaxed), with exact slacks."""
    homes = {}
    for name, (k, t, p) in points.items():
        homes[name] = [b for b in R.BRANCHES if all(
            v > 0 if strict and name == "A" else v >= 0
            for v, strict in ((f.value(k, t, p), st) for _, _, f, st in R.forms(b)))]
    common = sorted(set(homes["A"]) & set(homes["B"]))
    out = {"branches_containing": homes, "ok": False}
    if not common:
        out["violated"] = {
            name: {b: [[text, rat(f.value(k, t, p))] for _, text, f, st in R.BRANCHES[b] + R.COMMON
                       if f.value(k, t, p) < 0 or (st and name == "A" and f.value(k, t, p) == 0)]
                   for b in ("arm:+--|gap:HLL", "over:s|gap:HLL")}
            for name, (k, t, p) in points.items()}
        return out
    home = common[0]
    table = []
    for src, text, form, strict in R.forms(home):
        if not text.endswith("[<=]"):
            table.append([src, text.removesuffix(" [>=]"), *(form.value(*points[n]) for n in "AB")])
    strict_rows = {text for _, text, _, strict in R.forms(home) if strict}
    (ka, ta, pa), (kb, tb, pb) = points["A"], points["B"]
    ga, gb = gcd(ka, ta), gcd(kb, tb)
    low, high = R.system(ka // ga, ta // ga, home), R.system(kb // gb, tb // gb, home)
    a_ok = LP.verify_witness(low, R.VARS, scaled(pa, 1, ga))[0]
    b_ok = LP.verify_witness(relaxed(high), R.VARS, scaled(pb, 1, gb))[0]
    b_strict, why = LP.verify_witness(high, R.VARS, scaled(pb, 1, gb))
    out.update({
        "branch": home, "slack_columns": ["group", "row", f"A at K={ka}", f"B at K={kb}"], "slack": table,
        "strict_rows_tight_at_B": [q[1] for q in table if q[1] in strict_rows and q[3] == 0],
        "s": {"A": R.s.value(*points["A"]), "B": R.s.value(*points["B"])},
        "engine_accepts_A_strictly": a_ok, "engine_accepts_B_relaxed": b_ok,
        "engine_refuses_B_strictly": [not b_strict, why],
        "mixes_accepted": [f"{t}/{k}" for k, t in MIXES
                           if LP.verify_witness(R.system(k, t, home), R.VARS, mix(points, k, t)[2])[0]],
    })
    out["ok"] = a_ok and b_ok and not b_strict and len(out["mixes_accepted"]) == len(MIXES)
    return out


# --- the barrier as a statement about every slope --------------------------------------------
SCALE = 36  # common denominator of the witness families


def along(form, fam):
    """SCALE * form on a family whose entries are SCALE * (linear forms in K and T)."""
    out = R.Form({})
    for n, v in form.c.items():
        out = out + v * (SCALE * R.Form({n: 1}) if n in ("K", "T") else fam[n])
    return out


def families():
    """Two witness families, linear in (K, T): X = Y = JM/3 and w = (115K - 137T)/36.

    over: R = S = 0, D = D' = w, so |G n I| = 2L + 2w > Q.
    arm : R = S = dl/2, D = D' = 0, so |G n I| = Q exactly.
    """
    zero, m, third, half = R.Form({}), 115 * R.K - 137 * R.T, 12 * R.JM, 18 * R.dl
    base = {n: zero for n in ("C", "Cp", "UI", "VG", "U0", "V0", "extGI")}
    base.update(X=third, Y=third, w=m)
    coords = {
        "over:s|gap:HLL": {"D": m, "Dp": m, "R": zero, "S": zero},
        "arm:+--|gap:HLL": {"D": zero, "Dp": zero, "R": half, "S": half},
    }
    rest = (
        ("UGI", R.ap), ("VGI", R.a), ("UG", R.u - R.UGI), ("VI", R.v0 - R.VGI), ("ZG", R.g), ("ZI", R.gp),
        ("Z0", R.z - R.ZG - R.ZI), ("XG", R.h), ("YI", R.hp), ("X0", R.x - R.h), ("Y0", R.y - R.hp),
        ("D0", R.d0), ("extG", R.R - R.C), ("extI", R.S - R.Cp),
    )
    out = {}
    for branch, extra in coords.items():
        fam = {**base, **extra}
        for name, form in rest:
            fam[name] = along(form, fam)
        out[branch] = fam
    return out


def member(fam, k, t):
    return {n: rat(Fraction(form.value(k, t, {}), SCALE)) for n, form in fam.items()}


def below_barrier():
    """Each family satisfies its branch at every slope in [5/6, 115/137).

    A row restricted to a family is a linear form in (K, T). Slopes in the half-open interval are
    the combinations a(6,5) + b(137,115) with a > 0, b >= 0, so the values at the two ends decide.
    """
    out = {}
    for branch, fam in families().items():
        bad, slack = [], {}
        for src, text, form, strict in R.forms(branch):
            on = along(form, fam)
            lo, hi = on.value(*LO, {}), on.value(*HI, {})
            if not (set(on.c) <= {"K", "T"} and (lo > 0 if strict else lo >= 0) and hi >= 0):
                bad.append(text)
            if src == "triple_BGI":
                slack[text] = [rat(Fraction(lo, SCALE)), rat(Fraction(hi, SCALE))]
        out[branch] = {"violations": bad, "triple_slack_at_ends": slack,
                       "family_times_36": {n: [f.c.get("K", 0), f.c.get("T", 0)] for n, f in fam.items()}}
    return out


def at_and_above_barrier():
    """The box and S9_fail rows alone are contradictory at every slope >= 115/137.

    Their certificate at 115/137 is a combination without variables; as a form in (K, T) it is
    c (115K - 137T) with c > 0, and it contains a strict row.
    """
    rows = [r for r in R.forms() if r[0] in ("box", "S9_fail")]
    res = settle(R.instantiate(rows, *HI), R.VARS)
    if res["feasible"]:
        raise Failed("box and S9_fail rows are feasible at 115/137")
    weight = {text: v for _, text, v in res["support"]}
    total, strict = R.Form({}), 0
    for _, text, form, st in rows:
        if text in weight:
            total = total + weight[text] * form
            strict += weight[text] * st
    ck, ct = total.c.get("K", 0), total.c.get("T", 0)
    ok = set(total.c) == {"K", "T"} and ck > 0 and ck * HI[0] == -ct * HI[1] and strict > 0
    return {"weights": res["support"], "sum_of_rows": {"K": ck, "T": ct}, "strict_weight": strict,
            "vanishes_at": rat(Fraction(ck, -ct)), "ok": ok}


# --- which rows do the work, and what a new row would have to cut ----------------------------
def stem(text):
    return text.removesuffix(" [>=]").removesuffix(" [<=]")


def ablation(branches):
    """At 115/137: groups and single rows whose removal makes a branch feasible."""
    out = {}
    for branch in branches:
        rows = R.system(*HI, branch)
        stems = list(dict.fromkeys(stem(r["row"]) for r in rows))
        out[branch] = {
            "groups_needed": [g for g in R.GROUPS if feasible([r for r in rows if r["src"] != g])],
            "rows_needed": [q for q in stems if feasible([r for r in rows if stem(r["row"]) != q])],
            "rows_tested": len(stems),
        }
    return out


def extent(rows, k, t, form, lo, hi):
    """Is [lo, hi] the exact range of a form over the system?"""
    def side(sign, bound, strict):
        r = row(sign * form, k, t, "extent", strict)
        return feasible(rows + [shifted(r, -sign * bound)])
    ok = not side(-1, lo, True) and side(-1, lo, False) and not side(1, hi, True) and side(1, hi, False)
    return {"min": rat(lo), "max": rat(hi), "exact": ok}


def obstruction():
    """Limit points at 115/137 (strict signs relaxed) and the slack of each triple row on them.

    Polyhedra depend continuously on their right-hand sides, so every limit point is approached by
    feasible points from below. A further row can lower the barrier only if no limit point satisfies
    it with positive slack; a triple row has to gain at least its largest slack here.
    """
    rows = [{**r, "strict": False} for r in R.instantiate(R.forms(), *HI)]
    ranges = {
        "X": (R.X, 4, 4), "Y": (R.Y, 4, 4), "w": (R.w, 0, 0), "C": (R.C, 0, 0), "Cp": (R.Cp, 0, 0),
        "R - S": (R.R - R.S, 0, 0), "R": (R.R, 0, 3), "h": (R.h, 32, 35), "hp": (R.hp, 32, 35),
        "s = |G n I|": (R.s, 92, 101),
    }
    slack = {
        "sigma_bound": (3 * R.K - 2 * R.T - (R.s + R.h + R.hp), 13, 19),
        "K - s": (R.K - R.s, 36, 45),
        "arm (s active)": (2 * R.s - R.Q - (R.s + R.h + R.hp - R.T), 44, 59),
        "gap: s - y": (R.s - R.y, 39, 48),
        "gap: (L - dl) - h": (R.L - R.dl - R.h, 9, 12),
        "gap: (L - dl) - hp": (R.L - R.dl - R.hp, 9, 12),
    }
    out = {
        "scale_K": HI[0], "Q": R.Q.value(*HI, {}),
        "ranges": {n: extent(rows, *HI, form, lo, hi) for n, (form, lo, hi) in ranges.items()},
        "triple_row_slack": {n: extent(rows, *HI, form, lo, hi) for n, (form, lo, hi) in slack.items()},
    }
    out["ok"] = all(v["exact"] for part in ("ranges", "triple_row_slack") for v in out[part].values())
    return out


def strict_signs(points, carriers):
    """Why 115/137 is excluded although B satisfies every relaxed row.

    carriers are the strict rows with zero slack at B. All of them are relaxed, then one at a time is
    made strict again; every other strict sign stays in force throughout. Further strict signs only
    shrink a system, so larger subsets need no separate test.
    """
    def open_branches(keep):
        names = [c for c in carriers if c != keep]
        return [b for b in R.BRANCHES if feasible(relaxed(R.system(*HI, b), names))]
    k, t, p = points["B"]
    free = open_branches(None)
    kept = {c: open_branches(c) for c in carriers}
    home = next((b for b in free if LP.verify_witness(
        relaxed(R.system(k, t, b), carriers), R.VARS, scaled(p, 1, 1))[0]), None)
    return {
        "rows": carriers, "feasible_when_all_relaxed": free, "B_is_a_witness_in": home,
        "feasible_when_one_is_strict": kept,
        "branches_infeasible_even_when_relaxed": len(R.BRANCHES) - len(free),
        "ok": home is not None and not any(kept.values()),
    }


# --- branch list against the specification ---------------------------------------------------
def holds(rows, k, t, point):
    return all(v > 0 if st else v >= 0 for v, st in ((f.value(k, t, point), st) for _, _, f, st in rows))


def coverage(branches):
    """Union of the branches against the disjunction of the specification, on a grid of (s, h, hp).

    The grid has the thresholds L - dl, Q/2, y, Q and values between and around them.
    """
    k, t = HI
    Q, T, top, y, cap = (f.value(k, t, {"Y": 4}) for f in (R.Q, R.T, R.L - R.dl, R.y, R.cap))
    grid = [Fraction(v) for v in (20, top, 45, Fraction(Q, 2), 50, y, 70, Q, 100)]
    missed = extra = 0
    for s in grid:
        for h in grid:
            for hp in grid:
                trio = (s, h, hp)
                want = all(p <= top or p >= y for p in trio) and (
                    any(p > Q for p in trio) or sum(max(2 * p - Q, 0) for p in trio) - (sum(trio) - T) > 0)
                point = dict.fromkeys(R.VARS, 0)
                point.update(Y=4, UGI=s, D=cap - h, Dp=cap - 4 - hp)
                got = any(holds(rows, k, t, point) for rows in branches.values())
                missed += want and not got
                extra += got and not want
    return {"points": len(grid) ** 3, "missed": missed, "extra": extra, "ok": not missed and not extra}


def arm_above_q():
    """Above Q the arm inequality holds by itself on this interval, so adding it changes nothing.

    With s active its slack is (s - Q) + X + Y + D + D' + (17T - 14K).
    """
    slack = 2 * R.s - R.Q - (R.s + R.h + R.hp - R.T)
    rest = 17 * R.T - 14 * R.K
    literal = R.system(*NEAR, "over:s|gap:HLL") + [row(slack, *NEAR, "arm inequality", True)]
    return {
        "identity": slack == (R.s - R.Q) + R.X + R.Y + R.D + R.Dp + rest,
        "17T-14K_at_ends": [rest.value(*LO, {}), rest.value(*HI, {})],
        "verdict_with_arm_added": "FEASIBLE" if feasible(literal) else "INFEASIBLE",
    }


# --- negative controls -----------------------------------------------------------------------
def raises(kind, call):
    try:
        call()
    except kind as exc:
        return True, f"{type(exc).__name__}: {exc}"
    return False, "accepted"


def edit(rows, text, delta):
    hit = [r for r in rows if r["row"] == text]
    if len(hit) != 1:
        raise Failed(f"control edits {len(hit)} rows named {text!r}")
    return [shifted(r, delta) if r is hit[0] else r for r in rows]


def controls(slopes, points, generator, tmp):
    """Each entry: (corruption was rejected, what happened). Nothing here is a constant."""
    b = "over:s|gap:HLL"
    at_hi, near = R.system(*HI, b), R.system(*NEAR, b)
    cert = slopes.at(*HI)["infeasible"][b]["cert"]
    wit = slopes.at(*NEAR)["feasible"][b]["witness"]
    point = {n: Fraction(v) for n, v in wit.items()}
    coord = [r for r in R.instantiate(R.forms(), *NEAR) if r["src"] not in ("regions", "triple_BGI")]
    nc09 = {n: rat(v) for n, v in NC09.items()}
    out = {}

    def gate_b_flips(name, rows):
        out[name] = (feasible(rows), "gate (b): 115/137 becomes FEASIBLE")

    gate_b_flips("s9_row_constant_plus_1", edit(at_hi, "3*eps1 - (x - 2f) > 0", 1))
    gate_b_flips("s9_fail_group_dropped", [r for r in at_hi if r["src"] != "S9_fail"])
    gate_b_flips("strict_signs_relaxed", [{**r, "strict": False} for r in at_hi])

    text = "JM - 2X - Y >= 0"
    dead = not any(feasible(edit(R.system(*NEAR, q), text, -1)) for q in R.BRANCHES)
    ok, why = LP.verify_witness(edit(coord, text, -1), R.COORD_VARS, nc09)
    out["box_row_constant_minus_1"] = (
        dead and not ok, f"gate (a): NC09 {why}; all {len(R.BRANCHES)} branches at 162/193 turn INFEASIBLE")

    for name, var, part in (("u_partition_dropped", "UGI", "UG + UI + UGI + U0 - u"),
                            ("v_partition_dropped", "VGI", "VG + VI + VGI + V0 - v0")):
        res = forced(region_rows_at_nc09(drop=part), {var: 1}, CLAIMS[var])
        out[name] = (not res["confirmed"],
                     f"gate (a): {var} no longer forced, e.g. {res.get('counterexample', {}).get(var)}")
    res = forced(region_rows_at_nc09(), {"UGI": 1}, Fraction(1359, 21))
    out["wrong_forced_value"] = (not res["confirmed"], "gate (a): UGI = 1359/21 is not what the rows force")

    bare = row(R.T - (R.s + R.h + R.hp), *NEAR, "arm inequality without positive parts", True)
    ok, why = LP.verify_witness(near + [bare], R.VARS, wit)
    out["arm_without_positive_part_above_q"] = (
        not feasible(near + [bare]) and not ok, f"wrongly INFEASIBLE at 162/193; the verified witness shows it: {why}")

    out["k_and_t_swapped"] = raises(ValueError, lambda: R.system(HI[1], HI[0], b))
    out["float_slope"] = raises(TypeError, lambda: R.system(193.0, 162, b))
    out["float_constant"] = raises(TypeError, lambda: LP.decide([{**near[0], "const": 0.5}] + near[1:], R.VARS))

    forged = {**cert, "w": [cert["w"][0] - 1] + cert["w"][1:]}
    ok, why = LP.verify_farkas_cert(forged)
    out["forged_weight"] = (not ok, why)
    names = {q[1]: w for q, w in zip(slopes.at(*HI)["infeasible"][b]["support"], cert["w"])}
    moved = [r for r in near if r["row"] in names]
    claim = {**cert, "w": [names[r["row"]] for r in moved], "strict": [int(r["strict"]) for r in moved],
             "rows": [[-r["const"]] + [-r["coeffs"].get(n, 0) for n in cert["cols"][1:]] for r in moved]}
    ok, why = LP.verify_farkas_cert(claim)
    out["infeasible_claimed_at_162_193"] = (not ok, why)
    alien = {**cert, "rows": [[cert["rows"][0][0] + 1] + cert["rows"][0][1:]] + cert["rows"][1:]}
    idx = [i for i, r in enumerate(at_hi) if r["row"] in names]
    out["certificate_about_other_rows"] = (
        LP.verify_farkas_cert(alien)[0] and not links(at_hi, idx, alien) and links(at_hi, idx, cert),
        "passes the Farkas check, fails the comparison with the rows of the system")

    ok, why = LP.verify_witness(coord, R.COORD_VARS, {**nc09, "R": "88/21"})
    out["tampered_witness"] = (not ok, why)
    ok, why = LP.verify_witness(at_hi, R.VARS, member(families()[b], *HI))
    out["feasible_claimed_at_115_137"] = (not ok, why)

    ka, ta, pa = points["A"]
    home = next(q for q in R.BRANCHES if holds(R.forms(q), ka, ta, pa))
    moved_a = {**pa, "X": pa["X"] + 1}
    ok, why = LP.verify_witness(R.system(6, 5, home), R.VARS, scaled(moved_a, 6, ka))
    out["point_a_with_x_moved_by_1"] = (not ok, why)
    ok, why = LP.verify_witness(R.system(*HI, home), R.VARS, scaled(points["B"][2], 1, 1))
    out["point_b_claimed_with_strict_signs"] = (not ok, why)
    mine = COMPARE.own_rows(R)
    coeffs, strict = mine["h >= 0"]
    found = COMPARE.compare({**mine, "h >= 0": ({**coeffs, "D": -2}, strict)}, generator)["differences"]
    out["row_differs_from_generator"] = (found == [["base.h>=0", "h >= 0"]], f"comparison reports {found}")

    left = {q: v for q, v in R.BRANCHES.items() if not holds(v, *NEAR, point)}
    cov = coverage(left)
    out["branches_missing"] = (cov["missed"] > 0, f"{len(R.BRANCHES) - len(left)} branches removed, {cov['missed']} grid points uncovered")

    path = tmp / "truncated.dat"
    LP.emit_certs_v1([{**cert, "group": "control"}], path)
    whole = path.read_text(encoding="utf-8")
    path.write_text(whole[: whole.rindex("R ")], encoding="utf-8")
    out["truncated_certificate_file"] = raises(ValueError, lambda: LP.load_certs_v1(path))
    path.unlink()
    return out


INDICATIVE = ("FEASIBLE: this relaxation cannot exclude the slope; not a counterexample, and no evidence "
              "that the barrier is reached")


# --- search and sweep ------------------------------------------------------------------------
def stern_brocot(slopes):
    """Walk the Stern-Brocot tree toward the barrier until denominators exceed SEARCH_KMAX.

    Nodes inside [5/6, 115/137] are decided; nodes outside only steer the walk. At the end the
    bracket (lo, hi] has determinant 1, so no other fraction with denominator <= SEARCH_KMAX
    could be the barrier.
    """
    lo, hi, steps = (1, 0), (0, 1), []
    while lo[0] + hi[0] <= SEARCH_KMAX:
        m = (lo[0] + hi[0], lo[1] + hi[1])
        inside = slope(LO) <= slope(m) <= slope(HI)
        excluded = slopes.at(*m)["excluded"] if inside else slope(m) > slope(HI)
        steps.append([f"{m[1]}/{m[0]}", ("INFEASIBLE" if excluded else "FEASIBLE") if inside else "outside"])
        lo, hi = (lo, m) if excluded else (m, hi)
    return {"steps": steps, "below": rat(slope(lo)), "alpha_star": rat(slope(hi)),
            "determinant": hi[1] * lo[0] - hi[0] * lo[1]}


def sweep_points(kmax):
    return sorted(((k, t) for k in range(2, kmax + 1) for t in range(1, k)
                   if gcd(k, t) == 1 and 6 * t >= 5 * k and 137 * t <= 115 * k), key=slope)


def threshold(table):
    """Least excluded slope if the verdicts are monotone in the slope, else None."""
    order = sorted(table, key=slope)
    flags = [table[kt] for kt in order]
    start = flags.index(True) if True in flags else len(flags)
    return rat(slope(order[start])) if start < len(flags) and all(flags[start:]) else None


# --- output ----------------------------------------------------------------------------------
def write_certs(slopes, path):
    """Write every certificate, read the file back and verify what was read."""
    certs = [
        {**rec["infeasible"][b]["cert"], "group": f"K{k}_T{t}", "name": b}
        for (k, t), rec in sorted(slopes.done.items(), key=lambda kv: slope(kv[0]))
        for b in R.BRANCHES if b in rec["infeasible"]
    ]
    LP.emit_certs_v1(certs, path)
    back = LP.load_certs_v1(path)
    ok = back == certs and all(LP.verify_farkas_cert(c)[0] and closes(c) for c in back)
    return {"certificates": len(back), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "ok": ok}


def table_of(slopes):
    names = sorted({q[1] for rec in slopes.done.values() for v in rec["infeasible"].values() for q in v["support"]})
    index = {n: i for i, n in enumerate(names)}
    return {
        "rows": names,
        "slopes": [
            {"T/K": f"{t}/{k}", "verdict": "INFEASIBLE" if rec["excluded"] else INDICATIVE,
             "feasible": {b: v["witness"] for b, v in rec["feasible"].items()},
             "infeasible": {b: [[index[q[1]], q[2]] for q in v["support"]] for b, v in rec["infeasible"].items()}}
            for (k, t), rec in sorted(slopes.done.items(), key=lambda kv: slope(kv[0]))
        ],
    }


def finish(out, summary, checks):
    summary["checks"] = checks
    summary["verdict"] = "PASS" if all(checks.values()) else "FAIL"
    (out / "barrier_summary.json").write_text(canonical(summary) + "\n", encoding="utf-8")
    print(summary["verdict"], canonical({k: v for k, v in checks.items() if not v}), flush=True)
    return 0 if summary["verdict"] == "PASS" else 1


def main(argv):
    global LP
    LP = load("exact_lp", Path(argv[1]))
    generator = load("chain_system", Path(argv[2]))
    points = read_points(Path(argv[3]))
    out = Path(argv[4])
    out.mkdir(parents=True, exist_ok=True)
    kmax = int(argv[5]) if len(argv) > 5 else 200
    slopes = Slopes()
    summary = {"interval": [rat(slope(LO)), rat(slope(HI))], "feasible_means": INDICATIVE, "branches": len(R.BRANCHES),
               "variables": len(R.VARS), "common_rows": len(R.COMMON)}

    gates = {"c": gate_c(), "a": gate_a()}
    gates["b"] = gate_b(slopes)
    gates["d"] = gate_d(points)
    summary["calibration"] = gates
    checks = {f"gate_{n}": g["ok"] for n, g in gates.items()}
    summary["branch_list_vs_specification"] = coverage(R.BRANCHES)
    checks["branch_list"] = summary["branch_list_vs_specification"]["ok"]
    summary["rows_vs_generator"] = COMPARE.compare(COMPARE.own_rows(R), generator)
    checks["rows_match_generator"] = not summary["rows_vs_generator"]["differences"]
    if not all(checks.values()):
        return finish(out, summary, checks)
    print("calibration ok", flush=True)

    summary["strict_signs_at_115_137"] = signs = strict_signs(points, gates["d"]["strict_rows_tight_at_B"])
    below, above = below_barrier(), at_and_above_barrier()
    slack = {q[1]: q[2:] for q in gates["d"]["slack"]}
    five = [sum(v * slack[text][i] for _, text, v in above["weights"]) for i in (0, 1)]
    total = R.Form(above["sum_of_rows"])
    above["value_at_A_and_B"] = five
    summary["every_slope"] = {"below": below, "at_and_above": above}
    search = stern_brocot(slopes)
    print("search", search["alpha_star"], flush=True)
    grid = sweep_points(kmax)
    for n, kt in enumerate(grid):
        slopes.at(*kt)
        if n % 10 == 0:
            print(f"sweep {n + 1}/{len(grid)}", flush=True)
    swept = threshold({kt: slopes.at(*kt)["excluded"] for kt in grid})
    table = {kt: rec["excluded"] for kt, rec in slopes.done.items()}

    home = gates["d"]["branch"]
    under = [kt for kt, rec in slopes.done.items() if kt != HI]
    mixed = [kt for kt in under if LP.verify_witness(R.system(*kt, home), R.VARS, mix(points, *kt)[2])[0]]
    summary["mixes_of_A_and_B"] = {"branch": home, "slopes_below_barrier": len(under), "accepted": len(mixed)}

    star = slopes.at(*HI)
    near = slopes.at(*NEAR)
    binding = sorted(near["feasible"])
    patterns = {}
    for kt, rec in slopes.done.items():
        patterns.setdefault(" ".join(sorted(rec["feasible"])) or "none", []).append(kt)
    summary.update({
        "alpha_star": search["alpha_star"], "alpha_star_is_excluded": star["excluded"], "search": search,
        "sweep": {"kmax": kmax, "slopes": len(grid), "least_excluded": swept,
                  "feasible_branch_sets": {p: len(v) for p, v in patterns.items()}},
        "slopes_decided": len(slopes.done), "systems_decided": slopes.lps,
        "at_alpha_star": {b: v["support"] for b, v in star["infeasible"].items()},
        "below_alpha_star": {"slope": f"{NEAR[1]}/{NEAR[0]}",
                             "witnesses": {b: v["witness"] for b, v in near["feasible"].items()},
                             "family_members": {b: member(f, *NEAR) for b, f in families().items()}},
        "ablation": ablation(binding), "obstruction": obstruction(), "arm_above_q": arm_above_q(),
    })
    ctl = controls(slopes, points, generator, out)
    ctl["verdict_flipped_at_47_56"] = (threshold({**table, (56, 47): True}) is None, "verdicts no longer monotone")
    summary["negative_controls"] = {n: {"rejected": bool(ok), "detail": why} for n, (ok, why) in ctl.items()}

    text = canonical(table_of(slopes))
    (out / "barrier_table.json").write_text(text + "\n", encoding="utf-8")
    summary["files"] = {"barrier_certs.dat": write_certs(slopes, out / "barrier_certs.dat"),
                        "barrier_table.json": {"sha256": sha(text + "\n")}}
    checks.update({
        "strict_signs": signs["ok"],
        "five_rows_at_A_and_B": five == [total.value(*points[n][:2], {}) for n in "AB"],
        "mixes_feasible_below": len(mixed) == len(under) > 0,
        "families_feasible_below": not any(v["violations"] for v in below.values()),
        "excluded_at_and_above": above["ok"],
        "alpha_star_agrees": search["alpha_star"] == swept == above["vanishes_at"],
        "monotone": threshold(table) == swept,
        "narrow_reading_agrees": all(r["narrow_excluded"] == r["excluded"] for r in slopes.done.values()),
        "search_bracket": search["determinant"] == 1 and near["excluded"] is False,
        "obstruction": summary["obstruction"]["ok"],
        "controls_rejected": len(ctl) >= 12 and all(ok for ok, _ in ctl.values()),
        "certificate_file": summary["files"]["barrier_certs.dat"]["ok"],
    })
    return finish(out, summary, checks)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
