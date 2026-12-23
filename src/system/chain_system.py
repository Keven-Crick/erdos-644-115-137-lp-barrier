# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Slope-parametric constraint system of the r = 7 four-test chain (Erdos #644).

Every row is derived once, symbolically, from the geometry of the chain (edge doubles,
reply traces, query sizes, block loads) as an exact linear form over 1, K, T and the chart
variables. Nothing is read from or transcribed out of a certificate file, and no row divides
by a slope-dependent quantity, so any coprime 0 < T < K can be instantiated, including
(K, T) = (6, 5) where dl = 0.

Public API
    constants(K, T)      -> dict of exact ints
    branches()           -> the 2,846 leaf labels "<group>/<name>" of the shipped tree
    gi_branches()        -> suffixes "@gi..." that inject the joint (G, I) rows
    system(K, T, branch) -> list of rows; branch is a leaf label, optionally + a suffix

Row format
    {"coeffs": {var: int}, "const": int, "strict": bool, "src": str, "group": str,
     "form": [c1, cK, cT], "div": int}
    meaning:  const + sum(coeffs[v] * v) >= 0      (> 0 if strict)
    form   :  const == c1 + cK*K + cT*T in exact integers
    div    :  row / div is the inequality in units where an edge has K points
    src    :  key into ROWS (derivation text); "goal." = negated claim, "case." = case split,
              anything else = premise

Sign convention. CERTS_V1 stores the negative: a file row R means R . (H, vars) <= 0 (< 0 if
strict) over vars >= 0, and equals -row_den/div times the row above. The sign constraint on
the variables is implicit in the file; here it is emitted as explicit rows of group "nonneg",
so a list returned by system() can be handed to a free-variable LP as it stands.

system() accepts every well-formed label, also below nodes that the shipped tree prunes: a
node that is empty at 115/137 need not be empty at another slope.
"""
from fractions import Fraction
from math import gcd
import re


# --------------------------------------------------------------------------------------
# Exact linear forms
# --------------------------------------------------------------------------------------
def _num(s):
    if isinstance(s, bool) or not isinstance(s, (int, Fraction)):
        raise TypeError("exact int or Fraction required")
    return Fraction(s)


class Lin:
    """Linear form with Fraction coefficients over the symbols '1', 'K', 'T' and variables."""

    __slots__ = ("c",)
    __hash__ = None

    def __init__(self, c):
        self.c = {k: v for k, v in c.items() if v}

    def __add__(self, other):
        out = dict(self.c)
        for k, v in _lin(other).c.items():
            out[k] = out.get(k, 0) + v
        return Lin(out)

    def __neg__(self):
        return Lin({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self + (-_lin(other))

    def __rsub__(self, other):
        return _lin(other) + (-self)

    def __mul__(self, s):
        s = _num(s)
        return Lin({k: v * s for k, v in self.c.items()})

    def __truediv__(self, s):
        return self * (1 / _num(s))

    def __eq__(self, other):
        return self.c == _lin(other).c

    __radd__ = __add__
    __rmul__ = __mul__


def _lin(v):
    return v if isinstance(v, Lin) else Lin({"1": _num(v)})


def sym(name):
    return Lin({name: Fraction(1)})


# --------------------------------------------------------------------------------------
# Slope constants (edge size K, block budget T)
# --------------------------------------------------------------------------------------
K, T = sym("K"), sym("T")
f = K - T             # points of an edge left over by a full block
H0 = 2 * K - T        # double-count bound: 2*max + mid <= H0
Q = 2 * T - K         # two-block budget beyond one edge
P = 3 * T - 2 * K     # triangle constant: smallest double < sum of the other two - P
L = P - f             # = 4T - 3K, floor of the two large doubles, origin of the X, Y chart
dl = L - 2 * f        # = 6T - 5K
JM = H0 - 3 * L       # = 11K - 13T
cap = 4 * f - L       # = 7K - 8T
STAR = 3 * K - 2 * T  # Lemma star: the doubles of a good triple sum to less than STAR

CONSTANTS = {"f": f, "H0": H0, "Q": Q, "P": P, "L": L, "dl": dl, "JM": JM, "cap": cap,
             "STAR": STAR}


def _check_slope(k, t):
    for v in (k, t):
        if isinstance(v, bool) or not isinstance(v, int):
            raise TypeError("K and T must be ints")
    if not 0 < t < k:
        raise ValueError(f"need 0 < T < K, got K={k} T={t}")
    if gcd(k, t) != 1:
        raise ValueError(f"K and T must be coprime, got K={k} T={t}")


def constants(k, t):
    _check_slope(k, t)
    out = {"K": k, "T": t}
    for name, form in CONSTANTS.items():
        out[name] = int(form.c.get("K", 0) * k + form.c.get("T", 0) * t)
    return out


# --------------------------------------------------------------------------------------
# Row registry: src -> (form >= 0, strict, derivation)
# --------------------------------------------------------------------------------------
ROWS = {}
VARIABLES = {}


def _row(src, lhs, op, rhs, note):
    if src in ROWS or op not in ("<=", "<", ">=", ">"):
        raise AssertionError(f"bad row {src} {op}")
    if op[0] == "<":
        lhs, rhs = rhs, lhs
    ROWS[src] = (_lin(lhs) - _lin(rhs), len(op) == 1, note)
    return src


def _eq(src, lhs, rhs, note):
    return [_row(src + "[>=]", lhs, ">=", rhs, note), _row(src + "[<=]", lhs, "<=", rhs, note)]


def _chart(chart, **docs):
    VARIABLES[chart] = docs
    return [sym(v) for v in docs]


# "Good" triple: three edges without a common point; "double": size of a pairwise intersection.
# C01..C15 are the incidence covers audited in Part 1 of the 115/137 verifier.

def _lemma_middle():
    """A good triple with all doubles <= 2Q/3 has its middle double > Q/2."""
    p, q, r, a, b, d, h = _chart(
        "middle",
        p="|A1 A3|, largest double of a good triple (A1, A2, A3)",
        q="|A1 A2|, middle double",
        r="|A2 A3|, smallest double",
        a="trace of the reply N on the private part of A2 (opposite p)",
        b="trace of N on the private part of A3 (opposite q)",
        d="trace of N on the private part of A1 (opposite r)",
        h="trace of N on A1 A3",
    )
    base = [
        _row("middle.q<=p", q, "<=", p, "order of the doubles"),
        _row("middle.r<=q", r, "<=", q, "order of the doubles"),
        _row("middle.p<=2Q/3", p, "<=", 2 * Q / 3, "admissibility hypothesis"),
        _row("case.middle.q<=Q/2", q, "<=", Q / 2, "negated conclusion of the lemma"),
        _row("middle.h<=p", h, "<=", p, "h is a part of A1 A3"),
        _row("middle.a_fits", a, "<=", K - q - r, "private part of A2"),
        _row("middle.b_fits", b, "<=", K - p - r, "private part of A3"),
        _row("middle.d_fits", d, "<=", K - p - q, "private part of A1"),
        _row("middle.N_size", a + b + d + h, "<=", K, "|N| = K"),
    ]
    _row("case.middle.p<=f", p, "<=", f, "all doubles are small; N avoids all three")
    pairs = {"a": a + p, "b": b + q, "d": d + r}
    for n1, n2 in ("ab", "ad", "bd"):
        _row(f"goal.middle.sep2.{n1}{n2}", pairs[n1] + pairs[n2], ">", 2 * T,
             "separate-product cover C06: the split region overflows blocks 2 or 3")
    for n, side in (("a", p), ("b", q), ("d", r)):
        _row(f"goal.middle.sep3.{n}", pairs["a"] + pairs["b"] + pairs["d"] + pairs[n] + side, ">", 4 * T,
             "separate-product cover C06: total load over 3T")
    _row("case.middle.p>f", p, ">", f, "complement of p <= f")
    _row("case.middle.reg0", p + q + r, "<=", T, "one query contains all three doubles")
    _row("middle.reg0.h", h, "<=", 0, "A1 A3 is fully queried")
    _row("middle.reg0.b", b, "<=", (K - p - r) - (T - p - q - r),
         "the rest of the query is spent on the private part of A3")
    _row("case.middle.reg1", p + q + r, ">=", T, "the query runs out inside A1 A3")
    _row("middle.reg1.h", h, "<=", p - (T - q - r), "T - q - r points of A1 A3 are queried")
    _row("middle.reg1.arm", p + (K - q - r), ">=", T,
         "Lemma star by central block + arms C02: with q, r <= Q/2 only this arm can overflow")
    _row("goal.middle.b1", h + q + b, ">", T, "Row I cover C03, block 1")
    _row("goal.middle.b2", h + r + d, ">", T, "Row I cover C03, block 2")
    _row("case.middle.h>0", h, ">", 0, "N meets A1 A3")
    _row("goal.middle.tot", 2 * h + b + d + p + K, ">=", 3 * T, "Row I cover C03, total load")
    over = a + p - T
    _row("case.middle.excess", over, ">", 0, "Row I block 3 overflows")
    _row("goal.middle.e1", h + p + q + r + b + d + 2 * over, ">", 2 * T, "symmetric excess cover C07, blocks 1 + 2")
    _row("goal.middle.e2", h + 2 * p + b + d + K + over, ">", 3 * T, "symmetric excess cover C07, total load")
    _row("case.middle.as0", h + q + b + over, ">", T, "C07: block 1 alone overflows")
    _row("case.middle.as1", h + r + d + over, ">", T, "C07: block 2 alone overflows")
    _row("goal.middle.as0.a1", p + r + d, ">", T, "asymmetric excess cover C08, block 2 base")
    _row("goal.middle.as0.a2", p + r + d + over, ">", T, "asymmetric excess cover C08, block 2")
    _row("goal.middle.as1.a1", p + q + b, ">", T, "C08 mirrored, block 1 base")
    _row("goal.middle.as1.a2", p + q + b + over, ">", T, "C08 mirrored, block 1")
    _row("goal.middle.a3", h + b + d + 2 * p + K, ">", 3 * T, "asymmetric excess cover C08, total load")
    return base


def _lemma_min():
    """The good triple minimising its largest double x has x <= 2Q/3."""
    x, y, z, a, b, d, h = _chart(
        "min",
        x="largest double of the good triple that minimises its largest double",
        y="middle double",
        z="smallest double",
        a="trace of the reply N on the private part opposite x",
        b="trace of N on the private part opposite y",
        d="trace of N on the private part opposite z (case 1)",
        h="trace of N on the double x (case 2)",
    )
    base = [
        _row("case.min.x>2Q/3", x, ">", 2 * Q / 3, "negated conclusion of the lemma"),
        _row("min.y<=x", y, "<=", x, "order of the doubles"),
        _row("min.z<=y", z, "<=", y, "order of the doubles"),
        _row("min.2x+y", 2 * x + y, "<=", H0,
             "query an intersection of t < x points and split the other T - t: both new doubles "
             "would be < x unless 2x + t <= H0; here t = y"),
    ]
    _row("goal.min.xyf", x - y, "<=", f, "claim x - y > f")
    _row("goal.min.yub", y, ">=", H0 - 4 * Q / 3, "claim y < H0 - 4Q/3")
    _row("case.min.1", x, ">=", y + P, "case 1")
    _row("min.1.b", 2 * x + b, "<=", H0, "2x + t <= H0 for t = b, and b < x since b <= K - x and 2x >= 2P >= K")
    _row("min.1.d", 2 * x + d, "<=", H0, "2x + t <= H0 for t = d, and d < x since d <= K - x and 2x >= 2P >= K")
    _row("min.1.a", a, "<=", (K - y - z) - (T - x - y - z),
         "N avoids all doubles; the rest of the query is spent opposite x")
    _row("goal.min.1.s", x + y + z, ">=", T, "claim: one query contains the three doubles")
    _row("goal.min.1.p1", a + x + b + y, ">", 2 * T, "separate-product cover C06, block 2")
    _row("goal.min.1.p2", a + x + d + z, ">", 2 * T, "separate-product cover C06, block 3")
    _row("goal.min.1.p3", 2 * a + 3 * x + b + y + d + z, ">", 4 * T, "separate-product cover C06, total load")
    _row("case.min.2", x, "<", y + P, "case 2")
    _row("min.2.a", a, "<=", (K - y - z) - (T - y - z - (K - x - y)),
         "N avoids y, z and the private part opposite z; the rest of the query is spent opposite x")
    _row("min.2.bh", b + h, "<=", K - x, "|N| = K, and a >= x by minimality of x")
    _row("case.min.2_0", x, "<", P, "case 2 with x < P")
    _row("case.min.2_1", x, ">=", P, "case 2 with x >= P")
    _row("min.2_1.bh", 2 * x + b + h, "<=", H0, "2x + t <= H0 for t = b + h <= K - x < x")
    _row("goal.min.2.q", y + z + (K - x - y), ">=", T, "claim: the case-2 query fits")
    _row("goal.min.2.l1", h + y + b, ">=", T, "case-2 cover C09, block 1")
    _row("goal.min.2.l2", 2 * x + a, ">=", 2 * T, "case-2 cover C09, blocks 2 + 3")
    _row("goal.min.2.tot", h + b + 2 * x + K, ">=", 3 * T, "case-2 cover C09, total load")
    return base


def _lemma_gpos():
    """z > x - f for the extremal good triple, i.e. g = z - (x - f) > 0."""
    x, y, z, a, h = _chart(
        "gpos",
        x="|B E|, largest double of the extremal good triple (B, C, E)",
        y="|B C|, middle double",
        z="|C E|, smallest double",
        a="|V G|, V = E minus (B u C), for the reply G avoiding B C, C E and B minus (C u E)",
        h="|B G| = |B E G|",
    )
    base = [
        _row("gpos.2x+y", 2 * x + y, "<=", H0, "double-count bound of the extremal triple"),
        _row("gpos.y<=x", y, "<=", x, "order of the doubles"),
        _row("gpos.y>Q/2", y, ">", Q / 2, "Lemma middle"),
        _row("gpos.triangle", z, "<", x + y - P, "Lemma star by C02 when exactly x, y > Q/2"),
        _row("gpos.h_ub", h, "<", y + (H0 - x - y) - P, "triangle on (B, C, G) with |C G| <= H0 - x - y"),
        _row("gpos.a_fits", a, "<=", K - x - z, "|V|"),
        _row("gpos.G_size", a + h, "<=", K - x, "|G| = K, and |C G| >= x by extremality"),
        _row("case.gpos", z, "<=", x - f, "negated conclusion of the lemma"),
    ]
    _row("case.gpos.c1", h + y + z, "<=", T, "Row II base block 1 fits")
    _row("case.gpos.c2", h + y + z, ">", T, "Row II base block 1 overflows")
    _row("goal.gpos.hx", h + x + K, ">", 2 * T, "Row II / III covers C04, C05, blocks 1 + 2")
    _row("goal.gpos.g2", h + 2 * y + z + a, ">", 2 * T, "Row II cover C04, blocks 1 + 3")
    _row("goal.gpos.g3", h + x + y + a + K, ">", 3 * T, "Row II cover C04, total load")
    _row("goal.gpos.g4", a + y, ">", T, "Row III cover C05, block 3")
    _row("goal.gpos.g5", h + z, ">", T, "Row III cover C05, block 1 base")
    return base


def _lemma_orient():
    """Block-room lemmas for the first replies G and I, by a second reply N at the double ll."""
    aa, bb, cc, hh, ii, ll, zz = _chart(
        "orient",
        aa="|A N|, A = C (orientG) or E (orientI)",
        bb="|B N|",
        cc="c = |C G| (orientG) or c' = |E I| (orientI)",
        hh="h = |B G| (orientG) or h' = |B I| (orientI)",
        ii="other large double at B: x (orientG) or y (orientI)",
        ll="|A B|: y (orientG) or x (orientI)",
        zz="z = |C E|",
    )
    _row("orient.ll>L", ll, ">", L, "triangle + Lemma gpos: y > P - f, and x >= y")
    _row("orient.ii>L", ii, ">", L, "triangle + Lemma gpos: y > P - f, and x >= y")
    _row("orientG.ll<=ii", ll, "<=", ii, "y <= x")
    _row("orientG.H0", 2 * ii + ll, "<=", H0, "2x + y <= H0")
    _row("orientI.ii<=ll", ii, "<=", ll, "y <= x")
    _row("orientI.H0", 2 * ll + ii, "<=", H0, "2x + y <= H0")
    _row("orientI.offset", (ll - L) - 2 * (ii - L), "<", dl / 2, "offset lemma X - 2Y < dl/2")
    _row("orient.g>0", zz, ">", ii - f, "Lemma gpos")
    _row("orient.triangle", zz, "<", ii + ll - P, "z < x + y - P")
    _row("orient.cc_lb", cc, ">=", ii, "extremality: c >= x (orientG), c' >= y (orientI)")
    _row("orient.cc_ub", cc, "<=", H0 - ii - ll, "what the first query leaves of A")
    _row("case.orientG", ll + zz + hh, "<=", T - dl, "negated conclusion y + z + h > T - dl")
    _row("case.oI_ok.orient", cc + ll + zz - L, "<=", Q, "reverse orientation fits without shift: R2.3 then holds")
    _row("case.orientI_bnd", ll + zz + hh, "<=", T - (ll - L), "negated conclusion x + z + h' > T - X")
    _row("case.orientI_I1", cc - hh, ">=", ll - f, "negated conclusion c' - h' < x - f")
    _row("orient.aa_ub", aa, "<=", K - ll - zz, "N avoids ll and zz")
    _row("orient.bb_ub", bb, "<=", (K - ll - hh) - (T - ll - zz - hh),
         "N avoids ll, zz and hh; the rest of the query is spent on B")
    _row("goal.orient.a62", aa, ">=", 2 * Q / 3, "claim: (A, B, N) is admissible")
    _row("goal.orient.b62", bb, ">=", 2 * Q / 3, "claim: (A, B, N) is admissible")
    _row("goal.orient.sum", ll + aa + bb, ">", H0, "claim: not all doubles of (A, B, N) exceed Q/2")
    _row("case.orient.R3", aa, ">", Q / 2, "Lemma middle: aa exceeds Q/2")
    _row("orient.R3.triangle", bb, "<", aa + ll - P, "triangle on (A, B, N)")
    _row("goal.orient.R3.1", bb + zz, ">", T, "Row III C05 on (B, C, E; N), block 1 base")
    _row("goal.orient.R3.2", aa + ii, ">", T, "Row III C05, block 2 base")
    _row("goal.orient.R3.3", ll + (K - ii - zz), ">", T, "Row III C05, block 3")
    _row("goal.orient.R3.4", K + ii + bb, ">", 2 * T, "Row III C05, blocks 1 + 2")
    _row("case.orient.R2", bb, ">", Q / 2, "Lemma middle: bb exceeds Q/2")
    _row("orient.R2.triangle", aa, "<", bb + ll - P, "triangle on (A, B, N)")
    _row("goal.orient.R2.1", aa + hh + ll, ">", T, "Row II C04 on (A, B, first reply; N), block 1 base")
    _row("goal.orient.R2.2", bb + cc, ">", T, "Row II C04, block 2 base")
    _row("goal.orient.R2.3", K + aa + cc, ">", 2 * T, "Row II C04, blocks 1 + 2")
    _row("goal.orient.R2.4", aa + hh + 2 * ll + (K - aa - bb), ">", 2 * T, "Row II C04, blocks 1 + 3")
    _row("goal.orient.R2.5", K + aa + cc + ll + (K - aa - bb), ">", 3 * T, "Row II C04, total load")
    order_g = ["orientG.ll<=ii", "orientG.H0"]
    order_i = ["orientI.ii<=ll", "orientI.H0", "orientI.offset"]
    head = ["orient.ll>L", "orient.ii>L"]
    body = ["orient.g>0", "orient.triangle", "orient.cc_lb", "orient.cc_ub"]
    tail = ["orient.aa_ub", "orient.bb_ub"]
    return {
        "orientG": head + order_g + body + ["case.orientG"] + tail,
        "orientI_bnd": head + order_i + body + ["case.oI_ok.orient", "case.orientI_bnd"] + tail,
        "orientI_I1": head + order_i + body + ["case.oI_ok.orient", "case.orientI_I1"] + tail,
    }


MIDDLE, MIN, GPOS, ORIENT = _lemma_middle(), _lemma_min(), _lemma_gpos(), _lemma_orient()


# --------------------------------------------------------------------------------------
# Main chart: extremal good triple (B, C, E), first replies G and I, third reply F
# --------------------------------------------------------------------------------------
X, Y, w, C, Cp, D, Dp, R, S, p, q, i, j, o = _chart(
    "main",
    X="x - L, x = |B E| the largest double of the extremal good triple (B, C, E)",
    Y="y - L, y = |B C| the middle double",
    w="triangle slack: z = |C E| = x + y - P - w",
    C="c - x, c = |C G|",
    Cp="c' - y, c' = |E I|",
    D="4f - x - h, h = |B G| = |B E G|",
    Dp="4f - y - h', h' = |B I| = |B C I|",
    R="C + |G minus (B u C u E)|",
    S="C' + |I minus (B u C u E)|",
    p="|C F|",
    q="|B F|",
    i="|B E F|",
    j="|C E F|",
    o="|V F|, V = E minus (B u C)",
)
x, y = L + X, L + Y
z = x + y - P - w
g, gp = z - (x - f), z - (y - f)            # points of C E left unqueried for G and for I
h, hp = 4 * f - x - D, 4 * f - y - Dp       # |B G|, |B I|
c, cp = x + C, y + Cp                       # |C G|, |E I|
eG, eI = R - C, S - Cp                      # points of G and I outside B u C u E
a, ap = K - h - c - eG, K - hp - cp - eI    # |V G|, |U I|
u, v, d0 = K - y - z, K - x - z, K - x - y  # private parts of C, E and B
# A charge reply W has |V W| < bG (|U W| < bI): cover C14 bounds |B W| + |C E W| from below and
# Lemma star bounds |B W| + |E W| from above.
bG = (STAR - x) - (2 * T - (y + a + 2 * g + h))
bI = (STAR - y) - (2 * T - (x + ap + 2 * gp + hp))
# Exterior allowance of a charge query: [0] room in block 2 of C14, [1] room in the query.
lamGI = (T - f - x - h, T - x - u - g - gp)
lamIG = (T - f - y - hp, T - y - v - gp - g)
lamIF = (T - f - y - hp, T - y - v - gp - j)
# Points of C E that query leaves for W.
AGI = tuple(f + x - y + lam for lam in lamGI)
AIG = tuple(f + y - x + lam for lam in lamIG)
AIF = tuple(f + y - x + lam for lam in lamIF)
ell = (Lin({}), Y - D)                      # max(0, Y - D): extra room left by F's query
eps1 = cp + eI + bG - Q                     # Section 9 slack of witness (G, I)
eps2 = c + eG + bI - Q                      # Section 9 slack of witness (I, G)
eps2C = c + bI - Q                          # the same when G has no usable exterior point

DERIVED = {
    "x": x, "y": y, "z": z, "g": g, "g'": gp, "h": h, "h'": hp, "c": c, "c'": cp, "a": a, "a'": ap,
    "u": u, "v0": v, "d0": d0, "bG": bG, "bI": bI, "ell[e=0]": ell[0], "ell[e=1]": ell[1],
    "lambda_GI[b1=0]": lamGI[0], "lambda_GI[b1=1]": lamGI[1],
    "lambda_IG[b2=0]": lamIG[0], "lambda_IG[b2=1]": lamIG[1],
    "lambda_IF[b3=0]": lamIF[0], "lambda_IF[b3=1]": lamIF[1],
    "d1[b1=0]": AGI[0] + bG, "d1[b1=1]": AGI[1] + bG,
    "d2[b2=0]": AIG[0] + bI, "d2[b2=1]": AIG[1] + bI,
    "eps1": eps1, "eps2": eps2, "eps2[Reff=C]": eps2C,
}

MAIN = [
    _row("base.y<=x", y, "<=", x, "order of the doubles"),
    _row("base.w>0", w, ">", 0, "triangle inequality z < x + y - P"),
    _row("base.g>0", g, ">", 0, "Lemma gpos"),
    _row("base.2x+y", 2 * x + y, "<=", H0, "double-count bound; reads 2X + Y <= JM"),
    _row("base.c_ub", c, "<=", g + u, "G avoids B C and all but g points of C E"),
    _row("base.h_triangle", h, "<=", y + c - P, "triangle on (B, C, G)"),
    _row("base.eG>=0", eG, ">=", 0, "size"),
    _row("base.a_ub", a, "<=", v, "V G is a part of V"),
    _row("base.c'_ub", cp, "<=", gp + v, "I avoids B E and all but g' points of C E"),
    _row("base.h'_triangle", hp, "<=", x + cp - P, "triangle on (B, E, I)"),
    _row("base.eI>=0", eI, ">=", 0, "size"),
    _row("base.a'_ub", ap, "<=", u, "U I is a part of U"),
    _row("base.h>=0", h, ">=", 0, "size"),
    _row("base.a>=0", a, ">=", 0, "size"),
    _row("base.h'>=0", hp, ">=", 0, "size"),
    _row("base.a'>=0", ap, ">=", 0, "size"),
    _row("base.p>=x", p, ">=", x, "extremality on (B, C, F)"),
    _row("base.q_triangle", q, "<", y + p - P, "triangle on (B, C, F)"),
    _row("base.i<=q", i, "<=", q, "B E F is a part of B F"),
    _row("base.o_ub", o, "<=", v, "V F is a part of V"),
    _row("base.F_size", o + p + q, "<=", K, "|F| = K and F avoids B C"),
]
ELL = tuple([
    _row(f"case.e={e}", D, "<" if e else ">=", Y, "selects ell = max(0, Y - D)"),
    _row(f"F.p_ub[e={e}]", p, "<=", g + u + ell[e], "what F's query leaves of C"),
    _row(f"F.j_ub[e={e}]", j, "<=", g + ell[e], "what F's query leaves of C E"),
] for e in (0, 1))
for e in (0, 1):
    _row(f"goal.strongF.l7[e={e}]", q, ">=", y + (g + u + ell[e]) - P, "claim q < y + max(p) - P")
_row("goal.strongF.l1", x + u + g + j, ">", T, "strongF cover C10, block 1 base")
_row("goal.strongF.l2", y + v + g, ">", T, "strongF cover C10, block 2 base")
_row("goal.strongF.l3", z + i + d0, ">", T, "strongF cover C11, block 2")
_row("goal.strongF.l4", x + u + j, ">", T, "strongF cover C11, block 3")
_row("goal.strongF.l5", y + j + o, ">", T, "strongF cover C12, block 1 base")
_row("goal.strongF.l6", z + q, ">", T, "strongF cover C12, block 2 base")
STRONGF = [
    _row("strongF.C10a", (x + u + g + j) + (y + a + g) + (q - i), ">", 2 * T, "C10 does not fit; |V G F| <= a"),
    _row("strongF.C10o", (x + u + g + j) + (y + o + g) + (q - i), ">", 2 * T, "C10 does not fit; |V G F| <= o"),
    _row("strongF.C11", y + i + j + o, ">", T, "C11 does not fit: block 1"),
]
ALT = (
    _row("case.a=0", (z + q) + (x + u + j) + y, ">", 2 * T, "C12 does not fit: second copy of B C in blocks 2 + 3"),
    _row("case.a=1", (y + o + j) + (z + q) + (x + u + j) + y + (d0 - (q - i)), ">", 3 * T,
         "C12 does not fit: total load"),
)
_row("goal.offset.X", X, ">=", H0 / 30,
     "claim X < 53/10 at 115/137. CHOSEN, NOT DERIVED: 53/10 is a hand-rounded value above the "
     "supremum (7 JM - dl)/15 = 79/15; H0/30 is a homogeneous form that takes it at (137, 115)")
_row("goal.offset.X2Y", X - 2 * Y, ">=", dl / 2, "claim X - 2Y < dl/2")
_row("goal.offset.o", o, "<", L - JM, "claim o >= L - JM")

ORIENTG = _row("orientG.concl", y + z + h, ">", T - dl, "conclusion of orientG")
OI = {
    "ok": [
        _row("case.oI_ok", cp + x + z - L, "<=", Q, "hypothesis of the reverse orientation lemmas"),
        _row("orientI_bnd.concl", x + z + hp, ">", T - X, "conclusion of orientI_bnd"),
        _row("orientI_I1.concl", cp - hp, "<", x - f, "conclusion of orientI_I1"),
    ],
    "hi": [_row("case.oI_hi", cp + x + z - L, ">", Q, "the reverse orientation lemmas are not available")],
}
BITS = (
    (_row("case.b1=0", D, "<=", Y - gp, "block room limits lambda_GI"),
     _row("case.b1=1", D, ">=", Y - gp, "query room limits lambda_GI")),
    (_row("case.b2=0", Dp, "<=", X - g, "block room limits lambda_IG"),
     _row("case.b2=1", Dp, ">=", X - g, "query room limits lambda_IG")),
    (_row("case.b3=0", Dp, "<=", X - j, "block room limits lambda_IF"),
     _row("case.b3=1", Dp, ">=", X - j, "query room limits lambda_IF")),
)


def _cross_tests():
    """Witness A in {G, I} with a partner P: charge query for W, then the pivot cover C15.

    With M = B P, N the trace of P on the third edge, ext = points of P outside B u C u E and
    b the charge bound of A, the pivot leaves four possibilities:
      type 1  |N| - |M| >= side - f            type 2  |N| + b >= Q
      type 3  |N| + (ext - lambda) + b >= Q    type 4  2 (|M| + ext - lambda) >= Q
    """
    for t in (0, 1):
        b1, b2, b3 = f"[b1={t}]", f"[b2={t}]", f"[b3={t}]"
        for name, bit, lam, avail, room in (
            ("GI", b1, lamGI[t], AGI[t], z - g - gp),
            ("IG", b2, lamIG[t], AIG[t], z - g - gp),
            ("IF", b3, lamIF[t], AIF[t], z - gp - j),
        ):
            _row(f"goal.cross.l{name}{bit}", lam, "<=", 0, f"claim lambda_{name} > 0")
            _row(f"goal.cross.a{name}1{bit}", avail, ">", room, "claim: C E has that many points outside both replies")
            _row(f"goal.cross.a{name}2{bit}", avail, "<=", 0, "claim: the query leaves a point of C E")
        _row(f"goal.cross.cGb2{b1}", (f + x + lamGI[t]) + h, ">", T, "charge cover C14 for (G, I), block 2")
        _row(f"goal.cross.cIb2g{b2}", (f + y + lamIG[t]) + hp, ">", T, "charge cover C14 for (I, G), block 2")
        _row(f"goal.cross.cIb2f{b3}", (f + y + lamIF[t]) + hp, ">", T, "charge cover C14 for (I, F), block 2")
        _row(f"case.F3{b3}", (K - q - o) - lamIF[t] + bI, ">=", Q, "(I, F) type 3")
        _row(f"case.F4{b3}", (K - p - o) - lamIF[t], ">=", Q / 2, "(I, F) type 4")
        _row(f"case.G3{b2}", c + eG - lamIG[t] + bI, ">=", Q, "(I, G) type 3")
        _row(f"case.G4{b2}", h + eG - lamIG[t], ">=", Q / 2, "(I, G) type 4")
        _row(f"case.I3{b1}", cp + eI - lamGI[t] + bG, ">=", Q, "(G, I) type 3")
        _row(f"case.I4{b1}", hp + eI - lamGI[t], ">=", Q / 2, "(G, I) type 4")
        _row(f"case.Reff=C{b2}", eG - lamIG[t], "<=", 0, "no usable exterior point of G is left")
        _row(f"goal.rpr{b2}", eG - lamIG[t], ">=", 0, "claim: no usable exterior point of G is left")
    _row("goal.cross.cGb1", y + a + g, ">", T, "charge cover C14 for G, block 1")
    _row("goal.cross.cIb1", x + ap + gp, ">", T, "charge cover C14 for I, block 1")
    _row("goal.cross.2mG", 2 * h, ">", Q, "claim 2 |M| <= Q, M = B G")
    _row("goal.cross.2mI", 2 * hp, ">", Q, "claim 2 |M| <= Q, M = B I")
    _row("goal.cross.2mF", 2 * q, ">", Q, "claim 2 |M| <= Q, M = B F")
    _row("goal.cross.mvG", hp + v, ">", T, "pivot cover C15 for (G, I): M and V in one block")
    _row("goal.cross.muI", h + u, ">", T, "pivot cover C15 for (I, G): M and U in one block")
    _row("goal.cross.muF", q + u, ">", T, "pivot cover C15 for (I, F): M and U in one block")
    _row("case.F1", p - q, ">=", y - f, "(I, F) type 1")
    _row("case.F2", p + bI, ">=", Q, "(I, F) type 2")
    _row("case.G1", c - h, ">=", y - f, "(I, G) type 1")
    _row("case.G2", c + bI, ">=", Q, "(I, G) type 2")
    _row("case.I1", cp - hp, ">=", x - f, "(G, I) type 1")
    _row("case.I2", cp + bG, ">=", Q, "(G, I) type 2")


def _section9(tag, x0, eps, bit, d):
    """Closing step for one witness with base double x0, charge reply W and slack eps.

    Here |third-edge part of W| <= d[bit] and the good triple (base pair, W) has doubles summing
    to between STAR - eps and STAR. A second query leaves the private parts of the base pair,
    (x0 - eps)/2 points of the double x0 and m = f + (x0 + eps)/2 points of W, the latter split
    so that both side cuts of Lemma balance are equally loaded. If all cuts hold the lemma
    contradicts (7, 2); if only the size cut fails, the reply meets W in more than
    m - 2 eps >= L - dl and at most m < y points, which no two edges do.
    """
    m = f + (x0 + eps) / 2
    _row(f"case.S9.eps>0{tag}", eps, ">", 0, "otherwise the cross test is already contradictory")
    _row(f"case.S9.my_ok{tag}", 2 * m, "<", 2 * y, "complement of goal my")
    _row(f"case.S9.3e_ok{tag}", 3 * eps, "<=", x0 - 2 * f, "complement of goal 3e")
    _row(f"goal.S9.my{tag}", 2 * m, ">=", 2 * y, "claim m < y")
    _row(f"goal.S9.3e{tag}", 3 * eps, ">", x0 - 2 * f, "claim: both side cuts fit, and m - 2 eps >= 2f")
    _row(f"goal.S9.1+2e{tag}", K + 2 * eps, ">", 2 * Q, "claim: the two pair cuts fit on average")
    _row(f"goal.S9.v{tag}", m + x0 - K + (2 * f - eps), "<=", 0, "claim: the piece of W on the third edge is nonempty")
    _row(f"goal.S9.mbd{tag}", m, ">", STAR - eps - x0, "claim: W has m points on the base pair")
    for t in (0, 1):
        _row(f"goal.S9.dP{tag}[{bit}={t}]", d[t], ">=", P, "claim d < P")
        _row(f"goal.S9.mqB{tag}[{bit}={t}]", m + (d[t] + eps - 2 * f), ">", Q, "claim: pair cut m + q_B <= Q")
        _row(f"goal.S9.vp{tag}[{bit}={t}]", m + (STAR - eps - x0 - 2 * d[t]), "<=", 0,
             "claim: the piece of W on B is nonempty")


_cross_tests()
_section9("[1]", x, eps1, "b1", (AGI[0] + bG, AGI[1] + bG))
_section9("[2]", y, eps2, "b2", (AIG[0] + bI, AIG[1] + bI))
_section9("[2C]", y, eps2C, "b2", (AIG[0] + bI, AIG[1] + bI))


# --------------------------------------------------------------------------------------
# Joint (G, I) rows: no 115/137 certificate uses them
# --------------------------------------------------------------------------------------
def _gi_block():
    UG, UI, UGI, U0, VG, VI, VGI, V0, ZG, ZI, ZGI, Z0, XG, X0, YI, Y0, GI, OGI = _chart(
        "gi",
        UG="|U G minus I|, U = C minus (B u E)",
        UI="|U I minus G|",
        UGI="|U G I|",
        U0="|U minus (G u I)|",
        VG="|V G minus I|, V = E minus (B u C)",
        VI="|V I minus G|",
        VGI="|V G I|",
        V0="|V minus (G u I)|",
        ZG="|C E G minus I|",
        ZI="|C E I minus G|",
        ZGI="|C E G I|",
        Z0="|C E minus (G u I)|",
        XG="|B E G| (I avoids B E)",
        X0="|B E minus G|",
        YI="|B C I| (G avoids B C)",
        Y0="|B C minus I|",
        GI="|G I|",
        OGI="|G I minus (B u C u E)|",
    )
    regions = (
        _eq("gi.U", UG + UI + UGI + U0, u, "partition of U")
        + _eq("gi.V", VG + VI + VGI + V0, v, "partition of V")
        + _eq("gi.Z", ZG + ZI + ZGI + Z0, z, "partition of C E")
        + _eq("gi.X", XG + X0, x, "partition of B E")
        + _eq("gi.Y", YI + Y0, y, "partition of B C")
        + _eq("gi.h", XG, h, "trace B G")
        + _eq("gi.h'", YI, hp, "trace B I")
        + _eq("gi.c", ZG + ZGI + UG + UGI, c, "trace C G")
        + _eq("gi.c'", ZI + ZGI + VI + VGI, cp, "trace E I")
        + _eq("gi.a", VG + VGI, a, "trace V G")
        + _eq("gi.a'", UI + UGI, ap, "trace U I")
        + [_row("gi.g", ZG + ZGI, "<=", g, "seed: G meets only the g unqueried points of C E"),
           _row("gi.g'", ZI + ZGI, "<=", gp, "seed: I meets only the g' unqueried points of C E")]
    )
    forcing = [
        _row("forcing F1", S, ">=", L + 2 * X + Y + C + Dp - JM - UGI, "eliminate UG, UI, U0"),
        _row("forcing F2", R, ">=", L + X + 2 * Y + Cp + D - JM - VGI, "eliminate VI, VG, V0"),
    ]
    triple = _eq("bgi.GI", GI, ZGI + UGI + VGI + OGI, "G I misses B: G B lies in B E, I B in B C") + [
        _row("bgi.OGI<=eG", OGI, "<=", eG, "exterior part of G"),
        _row("bgi.OGI<=eI", OGI, "<=", eI, "exterior part of I"),
        _row("bgi.star", GI + h + hp, "<", STAR, "Lemma star on the good triple (B, G, I)"),
    ]
    # h, h' <= cap <= Q/2 for 6T >= 5K, so |G I| is the only double of (B, G, I) that can exceed
    # Q/2 and each lemma splits on |G I| alone.
    axes = {
        "arm": {
            "lo": [_row("case.bgi.arm.lo", GI, "<=", Q / 2, "no double exceeds Q/2"),
                   _row("bgi.arm.lo", GI + h + hp, "<", T, "C02 with no double above Q/2")],
            "hi": [_row("case.bgi.arm.hi", GI, ">=", Q / 2, "|G I| exceeds Q/2"),
                   _row("case.bgi.arm.guard", GI, "<=", Q, "hypothesis of C02: every double <= Q"),
                   _row("bgi.arm.hi", h + hp, "<", GI + f, "C02 with |G I| the only double above Q/2")],
            "off": [_row("case.bgi.arm.off", GI, ">", Q, "C02 is not available")],
        },
        "adm": {
            "h": [_row("case.bgi.adm", GI, "<=", 2 * Q / 3, "(B, G, I) is admissible"),
                  _row("bgi.adm.h", h, ">", Q / 2, "Lemma middle: a second double exceeds Q/2")],
            "hp": ["case.bgi.adm",
                   _row("bgi.adm.h'", hp, ">", Q / 2, "Lemma middle: a second double exceeds Q/2")],
            "no": [_row("case.bgi.nonadm", GI, ">", 2 * Q / 3, "(B, G, I) is not admissible")],
        },
        "gap": {
            "lo": [_row("case.bgi.gap.lo", GI, "<=", L - dl, "no two edges meet in (L - dl, y)")],
            "hi": [_row("case.bgi.gap.hi", GI, ">=", y, "no two edges meet in (L - dl, y)")],
        },
    }
    return {"gi_regions": regions, "gi_forcing": forcing, "bgi_triple": triple}, axes


GI_ROWS, GI_AXES = _gi_block()

# Slope facts the derivations above rely on but no certificate row carries. Each form is >= 0
# for 5/6 <= T/K <= 7/8, so the rows are justified on that window.
SIDE_CONDITIONS = {
    "2P >= K": (2 * P - K, "min.1.b, min.1.d, min.2_1.bh: the intersection t is < x"),
    "3Q - T >= H0": (3 * Q - T - H0, "triangle rows: a good triple with doubles summing to <= H0 has at most two > Q/2"),
    "Q >= 2cap": (Q - 2 * cap, "h, h' <= Q/2: the (B, G, I) lemmas split on |G I| alone"),
    "T >= Q/2 + max|V|": (T - Q / 2 - (8 * K - 9 * T), "pivot: M, exterior trace and V share a block when lambda < ext"),
    "3K >= 4Q": (3 * K - 4 * Q, "Section 9: x0 <= 2Q/3 <= K/2, so the cut on W follows from goal 3e"),
    "2f + 4Q/3 >= H0": (2 * f + 4 * Q / 3 - H0, "gap (L - dl, y): the test triple is admissible"),
}


# --------------------------------------------------------------------------------------
# Branch tree
# --------------------------------------------------------------------------------------
MIN_CASES = {
    "case1": ("abdxyz", ["case.min.1", "min.1.b", "min.1.d", "min.1.a"], "goal.min.1.", ("s", "p1", "p2", "p3")),
    "case2_0": ("abhxyz", ["case.min.2", "min.2.a", "min.2.bh", "case.min.2_0"], "goal.min.2.",
                ("q", "l1", "l2", "tot")),
    "case2_1": ("abhxyz", ["case.min.2", "min.2.a", "min.2.bh", "case.min.2_1", "min.2_1.bh"], "goal.min.2.",
                ("q", "l1", "l2", "tot")),
}
CROSS_BIT = {
    "lGI": "b1", "lIG": "b2", "lIF": "b3", "aGI1": "b1", "aGI2": "b1", "aIG1": "b2", "aIG2": "b2",
    "aIF1": "b3", "aIF2": "b3", "cGb1": None, "cIb1": None, "cGb2": "b1", "cIb2g": "b2", "cIb2f": "b3",
    "2mG": None, "2mI": None, "2mF": None, "mvG": None, "muI": None, "muF": None,
}
# File name of a Section 9 goal for witness n -> (registry stem, depends on the lambda bit).
S9_GOALS = {
    "m{n}y": ("my", False), "3e{n}": ("3e", False), "d{n}P": ("dP", True), "m{n}qB": ("mqB", True),
    "1+2e{n}": ("1+2e", False), "v{n}": ("v", False), "v{n}p": ("vp", True), "m{n}bd": ("mbd", False),
}
BIT_OF_WITNESS = {1: "b1", 2: "b2"}

# Nodes of the shipped tree: (reverse orientation, e, a) -> live and pruned bit patterns.
ALL_BITS = [f"{n:03b}" for n in range(8)]
SHIPPED_NODES = {
    "oI_ok_e0a0": None,
    "oI_ok_e0a1": (["100", "101", "110", "111"], ["000", "001", "010", "011"]),
    "oI_ok_e1a0": (ALL_BITS, []),
    "oI_ok_e1a1": (ALL_BITS, []),
    "oI_hi_e0a0": None,
    "oI_hi_e0a1": None,
    "oI_hi_e1a0": (["100", "101", "111"], ["000", "001", "010", "011", "110"]),
    "oI_hi_e1a1": (["100", "101", "111"], ["000", "001", "010", "011", "110"]),
}


def _bad(label):
    raise ValueError(f"unknown branch {label!r}")


def _s9_goal(name, witness, bits, tag=None):
    for pattern, (stem, needs_bit) in S9_GOALS.items():
        if pattern.format(n=witness) == name:
            bit = BIT_OF_WITNESS[witness]
            suffix = f"[{bit}={bits[bit]}]" if needs_bit else ""
            return f"goal.S9.{stem}{tag or f'[{witness}]'}{suffix}"
    return None


def _node(name, with_bits):
    pattern = r"oI_(ok|hi)_e([01])a([01])" + (r"_([01])([01])([01])" if with_bits else "")
    hit = re.match(pattern, name)
    if not hit:
        return None
    oi, e, a = hit.group(1), int(hit.group(2)), int(hit.group(3))
    keys = MAIN + [ORIENTG] + OI[oi] + ELL[e] + STRONGF + [ALT[a]]
    bits = {}
    if with_bits:
        for n in range(3):
            bits[f"b{n + 1}"] = int(hit.group(4 + n))
            keys = keys + [BITS[n][bits[f"b{n + 1}"]]]
    return oi, keys, bits, name[hit.end():]


def _partner_types(bits):
    """Digit of a leaf name -> cross-test outcome for the partners F, G and I."""
    b1, b2, b3 = (f"[{b}={bits[b]}]" for b in ("b1", "b2", "b3"))
    return (
        {"0": "case.F1", "1": "case.F2", "2": "case.F3" + b3},
        {"1": "case.G2", "2": "case.G3" + b2, "3": "case.G4" + b2},
        {"1": "case.I2", "2": "case.I3" + b1, "3": "case.I4" + b1},
    )


def _leaf(group, name):
    """(chart, columns, row tags) of one leaf, tags in CERTS_V1 order."""
    label = f"{group}/{name}"
    if group == "middle":
        return "middle", "abdhpqr", MIDDLE + _middle_tail(name, label)
    if group == "min":
        head, _, goal = name.partition(":")
        if head == "free" and goal in ("xyf", "yub"):
            return "min", "xyz", MIN + [f"goal.min.{goal}"]
        if head in MIN_CASES and goal in MIN_CASES[head][3]:
            cols, extra, stem, _ = MIN_CASES[head]
            return "min", cols, MIN + extra + [stem + goal]
        _bad(label)
    if group == "gpos":
        goals = {"c1:g1": "hx", "c1:g2": "g2", "c1:g3": "g3", "c2:g4": "g4", "c2:g5": "g5", "c2:g6": "hx"}
        if name not in goals:
            _bad(label)
        return "gpos", "ahxyz", GPOS + [f"case.gpos.{name[:2]}", f"goal.gpos.{goals[name]}"]
    if group in ORIENT:
        head, _, goal = name.partition(":")
        if head == "base" and goal in ("a62", "b62", "sum"):
            tail = [f"goal.orient.{goal}"]
        elif (head, goal) in {("R3", n) for n in "1234"} | {("R2", n) for n in "12345"}:
            tail = [f"case.orient.{head}", f"orient.{head}.triangle", f"goal.orient.{head}.{goal}"]
        else:
            _bad(label)
        return "orient", ("aa", "bb", "cc", "hh", "ii", "ll", "zz"), ORIENT[group] + tail
    return "main", tuple(VARIABLES["main"]), _main_leaf(group, name, label)


def _middle_tail(name, label):
    head, _, goal = name.partition(":")
    if head in ("3p_0", "3p_1", "3p_2") and goal in ("c1", "c2", "c3"):
        n = int(head[-1])
        if goal == "c3":
            return ["case.middle.p<=f", f"goal.middle.sep3.{'abd'[n]}"]
        other = "abd"[(n + int(goal[1])) % 3]
        return ["case.middle.p<=f", "goal.middle.sep2." + "".join(sorted("abd"[n] + other))]
    region = {
        "reg0": ["case.middle.p>f", "case.middle.reg0", "middle.reg0.h", "middle.reg0.b"],
        "reg1": ["case.middle.p>f", "case.middle.reg1", "middle.reg1.h", "middle.reg1.arm"],
    }.get(head[:4])
    sub = {
        ("", "b1"): ["goal.middle.b1"],
        ("", "b2"): ["goal.middle.b2"],
        ("_h", "tot"): ["case.middle.h>0", "goal.middle.tot"],
        ("_ex", "e1"): ["case.middle.excess", "goal.middle.e1"],
        ("_ex", "e2"): ["case.middle.excess", "goal.middle.e2"],
    }
    for s in "01":
        for g_, key in (("a1", f"as{s}.a1"), ("a2", f"as{s}.a2"), ("a3", "a3")):
            sub[f"_as{s}", g_] = ["case.middle.excess", f"case.middle.as{s}", f"goal.middle.{key}"]
    if region is None or (head[4:], goal) not in sub:
        _bad(label)
    return region + sub[head[4:], goal]


def _main_leaf(group, name, label):
    if group in ("strongF", "offset"):
        hit = re.fullmatch(r"loads_([01]):l([1-7])" if group == "strongF" else r"e([01])_a([01]):(X|X2Y|o)", name)
        if not hit:
            _bad(label)
        e = int(hit.group(1))
        if group == "strongF":
            goal = f"goal.strongF.l{hit.group(2)}" + (f"[e={e}]" if hit.group(2) == "7" else "")
            return MAIN + ELL[e] + [goal]
        return MAIN + ELL[e] + STRONGF + [ALT[int(hit.group(2))], f"goal.offset.{hit.group(3)}"]
    if group == "prune0":
        node = _node(name, False)
        if node is None or node[3]:
            _bad(label)
        return node[1]
    node = _node(name, True)
    if node is None:
        _bad(label)
    oi, keys, bits, rest = node
    if group == "prune" and not rest:
        return keys
    f_type, g_type, i_type = _partner_types(bits)
    b1, b2, b3 = (f"[{b}={bits[b]}]" for b in ("b1", "b2", "b3"))
    if group == "cross_pre" and rest[:1] == ":" and rest[1:] in CROSS_BIT:
        bit = CROSS_BIT[rest[1:]]
        return keys + [f"goal.cross.{rest[1:]}" + (f"[{bit}={bits[bit]}]" if bit else "")]
    if group == "no14":
        goal = {"_G1": "case.G1", "_F4": "case.F4" + b3, "_I1": "case.I1"}.get(rest)
        if goal:
            return keys + [goal]
    if group == "noG4I4":
        hit = re.fullmatch(r"_([012])([123])([123])", rest)
        if hit and "3" in hit.group(2) + hit.group(3):
            return keys + [f_type[hit.group(1)], g_type[hit.group(2)], i_type[hit.group(3)]]
    if group in ("S9_core", "S9_aux1", "S9_aux2"):
        hit = re.fullmatch(r"_([12])([12])(?:_(m1y|3e1)_(m2y|3e2)|:(.+))", rest)
        if hit:
            keys = keys + [g_type[hit.group(1)], i_type[hit.group(2)], "case.S9.eps>0[1]", "case.S9.eps>0[2]"]
            if group == "S9_core" and hit.group(3):
                return keys + [_s9_goal(hit.group(3), 1, bits), _s9_goal(hit.group(4), 2, bits)]
            if group != "S9_core" and hit.group(5):
                n = int(group[-1])
                goal = _s9_goal(hit.group(5), n, bits)
                if goal and not goal.startswith(("goal.S9.my", "goal.S9.3e")):
                    return keys + [f"case.S9.my_ok[{n}]", f"case.S9.3e_ok[{n}]", goal]
    if oi == "hi":
        if group == "oIhi_I1_G4":
            hit = re.fullmatch(r"_([012])", rest)
            if hit:
                return keys + ["case.I1", f_type[hit.group(1)], "case.G4" + b2]
        hit = re.fullmatch(r"_([012])([12])(?:_(0:(.+)|1))?", rest)
        if hit:
            keys = keys + ["case.I1", f_type[hit.group(1)], g_type[hit.group(2)]]
            if group == "oIhi_I1_prune" and not hit.group(3):
                return keys
            if group == "oIhi_I1_rpr" and hit.group(3) == "1":
                return keys + ["goal.rpr" + b2]
            if group == "oIhi_I1_S9" and hit.group(4):
                goal = _s9_goal(hit.group(4), 2, bits, "[2C]")
                if goal:
                    return keys + ["case.Reff=C" + b2, "case.S9.eps>0[2C]", goal]
    _bad(label)


def branches():
    """Leaf labels of the shipped 115/137 tree."""
    out = [f"middle/3p_{n}:c{k}" for n in range(3) for k in (1, 2, 3)]
    out += [f"middle/reg{n}{tail}" for n in (0, 1)
            for tail in (":b1", ":b2", "_h:tot", "_ex:e1", "_ex:e2", "_as0:a1", "_as0:a2", "_as0:a3",
                         "_as1:a1", "_as1:a2", "_as1:a3")]
    out += ["min/free:xyf", "min/free:yub"]
    out += [f"min/{case}:{goal}" for case, spec in MIN_CASES.items() for goal in spec[3]]
    out += [f"gpos/{name}" for name in ("c1:g1", "c1:g2", "c1:g3", "c2:g4", "c2:g5", "c2:g6")]
    out += [f"strongF/loads_{e}:l{n}" for e in (0, 1) for n in range(1, 8)]
    out += [f"offset/e{e}_a{a_}:{goal}" for e in (0, 1) for a_ in (0, 1) for goal in ("X", "X2Y", "o")]
    out += [f"{group}/{name}" for group in ORIENT
            for name in ["base:a62", "base:b62", "base:sum"] + [f"R3:{n}" for n in range(1, 5)]
            + [f"R2:{n}" for n in range(1, 6)]]
    for stem, patterns in SHIPPED_NODES.items():
        if patterns is None:
            out.append(f"prune0/{stem}")
            continue
        live, pruned = patterns
        out += [f"prune/{stem}_{bits}" for bits in pruned]
        for node in (f"{stem}_{bits}" for bits in live):
            hi = stem.startswith("oI_hi")
            out += [f"cross_pre/{node}:{goal}" for goal in CROSS_BIT]
            out += [f"no14/{node}_{t}" for t in (("G1", "F4") if hi else ("G1", "F4", "I1"))]
            out += [f"noG4I4/{node}_{f_}{gi}" for f_ in "012" for gi in ("13", "23", "31", "32", "33")]
            for gi in ("11", "12", "21", "22"):
                out += [f"S9_core/{node}_{gi}_{g1}_{g2}" for g1 in ("m1y", "3e1") for g2 in ("m2y", "3e2")]
                for n in (1, 2):
                    out += [f"S9_aux{n}/{node}_{gi}:{pat.format(n=n)}" for pat in list(S9_GOALS)[2:]]
            if hi:
                out += [f"oIhi_I1_G4/{node}_{f_}" for f_ in "012"]
                for fg in ("01", "02", "11", "12", "21", "22"):
                    if node.endswith("_111") and fg == "11":  # the one survivor needs Section 9
                        out += [f"oIhi_I1_S9/{node}_11_0:{pat.format(n=2)}" for pat in S9_GOALS]
                        out.append(f"oIhi_I1_rpr/{node}_11_1")
                    else:
                        out.append(f"oIhi_I1_prune/{node}_{fg}")
    return out


def gi_branches():
    """"@gi" = unconditional joint rows; the others add one branch of each (B, G, I) lemma."""
    return ["@gi"] + [f"@gi.arm{arm}.adm{adm}.gap{gap}" for arm in GI_AXES["arm"]
                      for adm in GI_AXES["adm"] for gap in GI_AXES["gap"]]


def _gi_keys(suffix, label):
    hit = re.fullmatch(r"gi(?:\.arm(lo|hi|off)\.adm(h|hp|no)\.gap(lo|hi))?", suffix)
    if not hit:
        _bad(label)
    keys = [(group, key) for group, rows in GI_ROWS.items() for key in rows]
    if hit.group(1):
        for axis, value in zip(("arm", "adm", "gap"), hit.groups()):
            keys += [("bgi_triple", key) for key in GI_AXES[axis][value]]
    return keys


# --------------------------------------------------------------------------------------
# Instantiation
# --------------------------------------------------------------------------------------
def _integer_form(form):
    div = 1
    for coef in form.c.values():
        div = div * coef.denominator // gcd(div, coef.denominator)
    ints = {name: int(coef * div) for name, coef in form.c.items()}
    head = tuple(ints.pop(name, 0) for name in ("1", "K", "T"))
    return head, ints, div


_INTEGER_FORMS = {src: _integer_form(form) for src, (form, _, _) in ROWS.items()}


def _instantiate(src, group, k, t):
    (c1, ck, ct), coeffs, div = _INTEGER_FORMS[src]
    return {"coeffs": dict(coeffs), "const": c1 + ck * k + ct * t, "strict": ROWS[src][1], "src": src,
            "group": group, "form": [c1, ck, ct], "div": div}


def _nonneg(var):
    return {"coeffs": {var: 1}, "const": 0, "strict": False, "src": f"nonneg.{var}",
            "group": "nonneg", "form": [0, 0, 0], "div": 1}


def columns(branch):
    """Variables of a branch, sorted."""
    leaf, _, suffix = branch.partition("@")
    group, _, name = leaf.partition("/")
    cols = list(_leaf(group, name)[1])
    return sorted(cols + (list(VARIABLES["gi"]) if suffix else []))


def system(k, t, branch):
    _check_slope(k, t)
    leaf, at, suffix = branch.partition("@")
    group, _, name = leaf.partition("/")
    chart, cols, keys = _leaf(group, name)
    tagged = [(group, key) for key in keys]
    names = sorted(cols)
    if at:
        if chart != "main":
            raise ValueError(f"{branch!r}: joint (G, I) rows need the main chart")
        tagged += _gi_keys(suffix, branch)
        names += sorted(VARIABLES["gi"])
    return [_instantiate(key, grp, k, t) for grp, key in tagged] + [_nonneg(n) for n in names]
