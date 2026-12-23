# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Independent checks of the mathematics, written without the solver and the C++ enumerator.

verify_all.py calls these functions. Arithmetic is on int and Fraction only.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, lcm


class Bad(Exception):
    """A claim of the release does not hold."""


def need(ok, message):
    if not ok:
        raise Bad(message)


# ---------------------------------------------------------------- linear forms

def lin(**terms):
    return Counter({k: F(v) for k, v in terms.items()})


def comb(*parts):
    """Sum of (factor, form) pairs, zero coefficients removed."""
    out = Counter()
    for factor, form in parts:
        for k, v in form.items():
            out[k] += F(factor) * v
    return {k: v for k, v in out.items() if v}


K, T = lin(K=1), lin(T=1)
FIVE = (5, 10, 36, 3, 3)


def five_rows():
    """The five rows of the certificate, typed in again from the definitions in the paper."""
    f, q, el = comb((1, K), (-1, T)), comb((2, T), (-1, K)), comb((4, T), (-3, K))
    jm, cap = comb((11, K), (-13, T)), comb((7, K), (-8, T))
    x, y, w, r, s = (lin(**{n: 1}) for n in ("X", "Y", "w", "R", "S"))
    side_x, side_y = comb((1, el), (1, x)), comb((1, el), (1, y))
    b_g = comb((1, cap), (3, y), (-2, x), (-2, w), (-1, r))
    b_i = comb((1, cap), (3, x), (-2, y), (-2, w), (-1, s))
    eps1 = comb((1, b_g), (-1, q), (1, side_y), (1, s))
    eps2 = comb((1, b_i), (-1, q), (1, side_x), (1, r))
    return [comb((1, x), (-1, y)), comb((1, jm), (-2, x), (-1, y)), dict(w),
            comb((3, eps1), (-1, side_x), (2, f)), comb((3, eps2), (-1, side_y), (2, f))]


def value(form, point, k, t):
    env = {**point, "K": k, "T": t}
    return sum(v * env[n] for n, v in form.items())


def farkas_identity(points, weights=FIVE):
    rows = five_rows()
    total = comb(*zip(weights, rows))
    need(total == {"K": 230, "T": -274}, f"weighted sum of the five rows is {total}, not 2(115K - 137T)")
    at = [[value(r, points[n]["point"], points[n]["K"], points[n]["T"]) for r in rows] for n in "AB"]
    sums = [sum(a * b for a, b in zip(weights, vals)) for vals in at]
    need(sums == [200, 0], f"value at the points A and B is {sums}")
    need(at[1] == [0] * 5 and min(at[0][2:]) > 0, "rows at A or B have unexpected signs")
    return "5(X-Y) + 10(JM-2X-Y) + 36w + 3(3eps1-(x-2f)) + 3(3eps2-(y-2f)) == 2(115K-137T); value 200 at A, 0 at B"


# ---------------------------------------------------------------- certificates and witnesses

def read_certs(text):
    lines = iter(text.splitlines())
    head = next(lines).split()
    need(head[0] == "CERTS_V1", "certificate file has a wrong header")
    for _ in range(int(head[1])):
        tag, group, name, ncols, nrows, den = next(lines).split()
        cols, weights = next(lines).split(), next(lines).split()
        rows = [next(lines).split() for _ in range(int(nrows))]
        need((tag, cols[0], weights[0]) == ("CERT", "COLS", "W") and len(cols) == int(ncols) + 1
             and all(r[0] == "R" and len(r) == int(ncols) + 2 for r in rows) and len(weights) == int(nrows) + 1, f"malformed certificate {name}")
        yield group, name, cols[1:], int(den), [int(v) for v in weights[1:]], [(int(r[1]), [int(v) for v in r[2:]]) for r in rows]
    need(next(lines, None) is None, "text after the last certificate")


def refutes(den, cols, weights, rows, nonneg=False):
    """0 >= sum w_i R_i(H, v) is contradictory for H > 0; columns must cancel (or be >= 0 if v >= 0)."""
    sums = [sum(w * r[j] for w, (_, r) in zip(weights, rows)) for j in range(len(cols))]
    strict = any(w and s for w, (s, _) in zip(weights, rows))
    return (den > 0 and cols[0] == "H" and min(weights) >= 0 and (min(sums[1:], default=0) >= 0 if nonneg else not any(sums[1:]))
            and (sums[0] > 0 or sums[0] == 0 and strict))


def barrier_verdicts(R, text, table):
    """Every verdict at every slope: a refutation built from rows of the system, or a witness."""
    verdicts, cache = {}, {}
    for group, name, cols, den, weights, rows in read_certs(text):
        k, t = (int(v[1:]) for v in group.split("_"))
        if (k, t, name) not in cache:
            cache.clear()
            cache[k, t, name] = {(int(r["strict"]), -r["const"], tuple(sorted((n, -v) for n, v in r["coeffs"].items() if v)))
                                 for r in R.system(k, t, name)}
        system = cache[k, t, name]
        for s, r in rows:
            need((s, F(r[0], den), tuple(sorted((n, F(v, den)) for n, v in zip(cols[1:], r[1:]) if v))) in system, f"{group} {name}: a row is not in the system")
        need(refutes(den, cols, weights, rows), f"{group} {name}: certificate does not refute")
        need((k, t, name) not in verdicts, "repeated certificate")
        verdicts[k, t, name] = False
    for entry in table["slopes"]:
        t, k = map(int, entry["T/K"].split("/"))
        for name, wit in entry["feasible"].items():
            need((k, t, name) not in verdicts, "two verdicts for one system")
            point = {n: F(v) for n, v in wit.items()}
            for r in R.system(k, t, name):
                v = r["const"] + sum(c * point[n] for n, c in r["coeffs"].items())
                need(v > 0 if r["strict"] else v >= 0, f"{t}/{k} {name}: witness violates {r['row']}")
            verdicts[k, t, name] = True
    slopes = sorted({v[:2] for v in verdicts}, key=lambda kt: F(kt[1], kt[0]))
    need(len(verdicts) == len(slopes) * len(R.BRANCHES), "a branch has no verdict")
    for k, t in slopes:
        alive = {b for b in R.BRANCHES if verdicts[k, t, b]}
        need(bool(alive) == (F(t, k) < F(115, 137)), f"wrong verdict at slope {t}/{k}")
        need(alive in (set(), {"arm:+--|gap:HLL", "over:s|gap:HLL"}), "unexpected surviving branch")
    need(len(slopes) == 81 and slopes[-1] == (137, 115) and slopes[0] == (6, 5), "slopes differ from the stated list")
    dead = sum(not v for v in verdicts.values())
    return f"{dead} refutations and {len(verdicts) - dead} witnesses at {len(slopes)} slopes; threshold 115/137"


def corpus_replay(text):
    groups = Counter()
    for group, name, cols, den, weights, rows in read_certs(text):
        need(refutes(den, cols, weights, rows, nonneg=True), f"corpus certificate {group}/{name} does not refute")
        groups[group] += 1
    need(sum(groups.values()) == 2846 and len(groups) == 20, "corpus size")
    return f"{sum(groups.values())} certificates in {len(groups)} groups"


def families(R, summary):
    """Both witness families satisfy every row at both ends, hence on [5/6, 115/137)."""
    checked = 0
    for branch, data in summary["every_slope"]["below"].items():
        fam = data["family_times_36"]
        for _, text, form, strict in R.forms(branch):
            ends = []
            for k, t in ((6, 5), (137, 115)):
                ends.append(sum(v * (36 * {"K": k, "T": t}[n] if n in "KT" else fam[n][0] * k + fam[n][1] * t) for n, v in form.c.items()))
            need((ends[0] > 0 if strict else ends[0] >= 0) and ends[1] >= 0, f"{branch}: family violates {text}")
            checked += 1
    return f"2 families, {checked} rows at both ends"


def full_leaf(G, points):
    """A and B on the 109-row leaf of the generator, and on one valid row that the generator lacks."""
    leaf = points["leaf"]
    tight = []
    for name in "AB":
        k, t, p = points[name]["K"], points[name]["T"], points[name]["point"]
        g = gcd(k, t)
        rows = G.system(k // g, t // g, leaf)
        need(len(rows) == 109, "leaf size")
        for r in rows:
            v = r["const"] + sum(F(c) * F(p[n], g) for n, c in r["coeffs"].items())
            need(v > 0 if r["strict"] and name == "A" else v >= 0, f"{name} violates {r['src']}")
            if name == "B" and r["strict"] and v == 0:
                tight.append(r["src"])
        u = sum(p[n] for n in ("UG", "UI", "UGI", "U0"))
        need(p["p"] - p["j"] <= u, f"{name} violates |CF| - |CEF| <= |U|")
    slack = [points[n]["point"]["X0"] - points[n]["point"]["i"] for n in "AB"]
    need(slack == [-6, 6], "slack of |BEF| <= |BE minus G| at A and B")  # zero at A + B, slope 215/257
    need(tight == ["base.w>0", "goal.S9.3e[1]", "goal.S9.3e[2]"], f"strict rows tight at B: {tight}")
    return "109 rows hold at A strictly and at B with 3 strict signs relaxed; |CF| - |CEF| <= |U| holds at both, |BEF| <= |BE minus G| at B and from slope 215/257"


def limit_set(R, LP, summary):
    """Exact range of each listed form over the relaxed common rows at 115/137, by the exact solver."""
    rows = [{**r, "strict": False} for r in R.instantiate(R.forms(), 137, 115)]
    s, h, hp = R.s, R.h, R.hp
    forms = {"X": R.X, "Y": R.Y, "w": R.w, "C": R.C, "Cp": R.Cp, "R - S": R.R - R.S, "R": R.R, "h": h, "hp": hp, "s = |G n I|": s}
    slack = {"sigma_bound": 3 * R.K - 2 * R.T - (s + h + hp), "K - s": R.K - s, "arm (s active)": 2 * s - R.Q - (s + h + hp - R.T),
             "gap: s - y": s - R.y, "gap: (L - dl) - h": R.L - R.dl - h, "gap: (L - dl) - hp": R.L - R.dl - hp}

    def feasible(sign, form, bound, strict):
        extra = R.instantiate([("query", "query", sign * form, strict)], 137, 115)[0]
        return LP.decide(rows + [{**extra, "const": extra["const"] - sign * bound}], R.VARS)["status"] == "FEASIBLE"
    for part, table in (("ranges", forms), ("triple_row_slack", slack)):
        need(set(table) == set(summary["obstruction"][part]), "list of ranges")
        for name, form in table.items():
            lo, hi = (int(F(summary["obstruction"][part][name][e])) for e in ("min", "max"))
            need(not feasible(-1, form, lo, True) and feasible(-1, form, lo, False)
                 and not feasible(1, form, hi, True) and feasible(1, form, hi, False), f"range of {name} is not [{lo}, {hi}]")
    return f"{len(forms) + len(slack)} exact ranges"


# ---------------------------------------------------------------- covers

TRACE = dict(X0="BE", XG="BEG", Y0="BC", YI="BCI", D0="B", Z0="CE", ZG="CEG", ZI="CEI", U0="C", UG="CG", UI="CI", UGI="CGI",
             V0="E", VG="EG", VI="EI", VGI="EGI", EG="G", EI="I", EGI="GI", ZGI="CEGI")


def antichains(b):
    out = []

    def grow(i, cur):
        if i == 1 << b:
            if cur:
                out.append(tuple(cur))
            return
        grow(i + 1, cur)
        if all(i & c not in (i, c) for c in cur):
            grow(i + 1, cur + [i])
    grow(1, [])
    return out


def prices(b, dens):
    return sorted({tuple(F(c, d) for c in cs) for d in dens for cs in product(range(d + 1), repeat=b) if sum(cs) == d})


def hitting_graph(anchors, sizes):
    """Classes of points with the same trace on the anchors; edges join classes whose traces cover them."""
    full, size = frozenset(anchors), Counter()
    for name, v in sizes.items():
        if v > 0:
            size[frozenset(TRACE[name]) & full] += F(v)
    adj = {a: [b for b in size if a | b == full] for a in size}
    need(full not in size, "a single point meets all anchors")
    return {a: size[a] for a in size if adj[a]}, {a: n for a, n in adj.items() if n}


def no_cheap_cover(anchors, blocks, sizes, budget, coarse, fine):
    """Search all assignments of block menus to classes; return how many have every load <= budget.

    A menu is an antichain of block sets; it says in which blocks the points of a class may lie. An
    assignment is a cover if any two choices from the menus of adjacent classes share a block. For
    nonnegative prices summing to 1, the average load is a lower bound on the largest load, however
    points are split, and it only grows when classes are added. So a partial assignment with a priced
    load above the budget can be dropped.
    """
    size, adj = hitting_graph(anchors, sizes)
    menus = antichains(blocks)
    order, rest = [], set(size)
    while rest:
        front = [a for a in rest if any(b in order for b in adj[a])] or list(rest)
        best = max(front, key=lambda a: (sum(b in order for b in adj[a]), size[a], sorted(a)))
        order.append(best)
        rest.remove(best)
    unit = lcm(*(size[a].denominator for a in order), F(budget).denominator)
    weight = [int(size[a] * unit) for a in order]
    before = [[j for j in range(i) if order[j] in adj[order[i]]] for i in range(len(order))]

    def table(price_list):
        scale = lcm(*(q.denominator for p in price_list for q in p))
        return scale, [[min(sum(int(p[i] * scale) for i in range(blocks) if m >> i & 1) for m in menu) for p in price_list] for menu in menus]
    scale, cost = table(prices(blocks, coarse))
    scale2, cost2 = table(prices(blocks, fine))
    limit, limit2 = int(F(budget) * unit * scale), int(F(budget) * unit * scale2)
    fits = [[all(a & b for a in m for b in n) for n in menus] for m in menus]

    def moved(menu, p):
        return tuple(sorted(sum(1 << p[i] for i in range(blocks) if m >> i & 1) for m in menu))
    first = [i for i, m in enumerate(menus) if tuple(sorted(m)) == min(moved(m, p) for p in permutations(range(blocks)))]
    chosen, left = [0] * len(order), 0

    def search(i, load):
        nonlocal left
        if i == len(order):
            fine_load = max(sum(w * cost2[c][n] for w, c in zip(weight, chosen)) for n in range(len(cost2[0])))
            left += fine_load <= limit2
            return
        for m in first if i == 0 else range(len(menus)):
            if all(fits[m][chosen[j]] for j in before[i]):
                new = [a + weight[i] * c for a, c in zip(load, cost[m])]
                if max(new) <= limit:
                    chosen[i] = m
                    search(i + 1, new)
    search(0, [0] * len(cost[0]))
    return left


def two_block_optimum(anchors, sizes):
    """Smallest possible largest load of a two-block cover, by trying the four menus on every class."""
    size, adj = hitting_graph(anchors, sizes)
    names = list(size)
    menus = ((1,), (2,), (3,), (1, 2))
    best = None
    for pick in product(range(4), repeat=len(names)):
        d = dict(zip(names, pick))
        if all(m & n for a in names for b in adj[a] for m in menus[d[a]] for n in menus[d[b]]):
            one, two, both, split = (sum(size[a] for a in names if d[a] == c) for c in range(4))
            load = max(one + both, two + both, (one + two + split) / 2 + both)
            best = load if best is None else min(best, load)
    return best


def region_sizes(p, d0):
    out = {n: F(p[n]) for n in TRACE if n in p}
    return {**out, "D0": F(d0), "EG": F(p["R"] - p["C"] - p["OGI"]), "EI": F(p["S"] - p["Cp"] - p["OGI"]), "EGI": F(p["OGI"])}


def covers_at_b(points, summary):
    p = points["B"]["point"]
    el = 4 * 115 - 3 * 137
    size = region_sizes(p, 137 - (el + p["X"]) - (el + p["Y"]))
    seg = summary["points_ab_segment_filter"]["per_test_summary"]
    three, eight = (1, 2, 3, 4), tuple(range(1, 9))
    need(two_block_optimum("BCEGI", size) == 115 + F(seg["T5_2_BCEGI_zgi0"]["min_slack_B_realizable"]) == 138, "two-block optimum at B")
    for anchors in ("BCGI", "BEGI"):
        claim = 115 + F(seg[f"T4_3_{anchors}_zgi0"]["min_slack_B_realizable"])
        need(claim == F(233, 2) and no_cheap_cover(anchors, 3, size, claim - F(1, 10**6), three, three) == 0, f"three-block cover for {anchors} at B")
    need(no_cheap_cover("CEGI", 3, size, 115, (1, 2, 3), three) == 0, "three-block cover for CEGI at B")
    need(no_cheap_cover("BGI", 4, size, 115, three, eight) == 0, "four-block cover for BGI at B")
    need(six_edge_load(p) == [115 + F(seg[f"T6_1_BCEGIF_zgi0_{e}F"]["min_slack_B_realizable"]) for e in ("min", "max")] == [194, 201], "six-edge load at B")
    return "at B no valid cover of any of the six kinds has all loads <= 115 (search over all covers, closed or not)"


def six_edge_load(p):
    """The single block for the anchors B, C, E, G, I, F at B, for the two extreme traces of F.

    F avoids B C, B E G and C E G. With one block every class that has a partner lies in it.
    """
    loads = []
    for low in (True, False):
        def trace(total, inside, outside):
            return max(0, total - outside) if low else min(total, inside)
        ugf = trace(p["p"] - p["j"], p["UGI"], p["UG"] + p["UI"] + p["U0"])
        vgf = trace(p["o"], p["VGI"], p["VG"] + p["VI"] + p["V0"])
        zif = trace(p["j"], p["ZI"], p["Z0"])
        size = {"BEF": p["i"], "BE": p["X0"] - p["i"], "BF": p["q"] - p["i"], "BEG": p["XG"], "BCI": p["YI"], "BC": p["Y0"], "CEG": p["ZG"],
                "CGIF": ugf, "CGI": p["UGI"] - ugf, "EGIF": vgf, "EGI": p["VGI"] - vgf, "CEIF": zif, "CEI": p["ZI"] - zif, "CEF": p["j"] - zif}
        live = {k: v for k, v in size.items() if v > 0}
        loads.append(sum(v for k, v in live.items() if any(set(k) | set(m) == set("BCEGIF") for m in live)))
    return loads


def corner(summary):
    """The two-block test at the forced corner of the known 162/193 point."""
    size = {n: F(v) for n, v in summary["forcing_audit_193_162"]["forced_regions"].items() if n in TRACE}
    vert, adj = hitting_graph("BCEGI", size)
    edges = {frozenset((a, b)) for a in adj for b in adj[a]}
    seen, todo = set(), [next(iter(vert))]
    while todo:
        a = todo.pop()
        if a not in seen:
            seen.add(a)
            todo += adj[a]
    total, inner = sum(vert.values()), min(vert[a] for a in vert if len(adj[a]) > 1)
    d = summary["t5_death_proof_193_162"]
    need(len(vert) == 8 and len(edges) == 7 and seen == set(vert), "hitting graph is not a tree on 8 vertices")
    need((total, inner, (total + inner) / 2) == tuple(F(d[k]) for k in ("live_total", "min_internal_cut_cost", "structural_lower_bound")), "structural bound")
    need(two_block_optimum("BCEGI", size) == F(d["exhaustive_min_max_load"]) == F(4082, 21) and (total + inner) / 2 > 162, "two-block optimum")
    need(size["UGI"] + size["VGI"] == F(907, 7), "size of the forced intersection")
    return "tree with 8 vertices; load >= 1188/7 > 162, optimum 4082/21; |G n I| >= 907/7"


def emitted_covers(listing):
    """Check every shipped cover again: any two menu choices on a hitting pair share a block."""
    pairs = 0
    six = {"XF": "BEF", "X0_noF": "BE", "DF": "BF", "ZIF": "CEIF", "Z0F": "CEF", "UGF": "CGF", "UIF": "CIF", "UGIF": "CGIF", "U0F": "CF",
           "VGF": "EGF", "VIF": "EIF", "VGIF": "EGIF", "V0F": "EF", "EGF": "GF", "EIF": "IF", "EGIF": "GIF", "E0F": "F"}
    trace = {**TRACE, **six, **{f"{n}_noF": v for n, v in TRACE.items()}, "E0": ""}
    done = 0
    for e in listing["entries"]:
        anchors, menu = frozenset(e["anchors"]), {}
        if "W" in anchors or "A" in anchors:
            continue
        for n, a in e["assignment"].items():
            menu[n] = [set(x) for x in (a if isinstance(a[0], list) else [a])]
        for a in menu:
            for b in menu:
                if (set(trace[a]) | set(trace[b])) & anchors == anchors:
                    pairs += 1
                    need(all(m & n for m in menu[a] for n in menu[b]), f"cover {e['test']} misses the pair {a}, {b}")
        done += 1
    need(done == 1378, f"{done} covers checked, expected 1378")
    return f"{done} of {len(listing['entries'])} shipped covers checked on {pairs} ordered pairs"


def counts(summary):
    t = {k: v["unique_covers_enumerated"] for k, v in summary["tests"].items()}
    joint = sum(t.values()) + summary["bgi_good_triple_4block"]["covers_enumerated_mod_S4"] + summary["t5_zgi1_covers_enumerated"] + 1
    pos = summary["positive_controls"]["charge_covers_enumerated"] + summary["positive_controls"]["pivot_covers_enumerated"]
    need((joint, pos, joint + pos) == (384520, 8011, summary["grand_covers_verified"]) and summary["grand_uncovered"] == 0, "cover counts")
    seg = summary["points_ab_segment_filter"]["per_test_summary"].values()
    need(all(s["realizable_violated_any_pt"] == 0 for s in seg), "a cover excludes a point of the segment")
    need(all(r["excludes_193_162"] is False for r in summary["t5_emptiness_regimes"]) and sum(r["branch_count"] for r in summary["t5_emptiness_regimes"]) == 1024, "T5/2 branches")
    need(len(summary["negative_controls"]) == 18 and all(c["rejected"] and c["uncovered"] > 0 for c in summary["negative_controls"]), "negative controls")
    return f"{joint} covers of the joint tests and {pos} of the positive controls; {sum(s['realizable_covers_checked'] for s in seg)} evaluated on the segment, 0 violated"
