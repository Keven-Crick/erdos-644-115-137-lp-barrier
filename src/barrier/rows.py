# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Slope-parametric rows of the upgraded (7,2) subsystem (Erdos #644, r = 7).

Each row is written once as an integer linear form over K, T and the 28 variables and is then
evaluated at a slope T/K. `src` is the constraint group of the specification, `row` the text of
the row. The forms are closed under integer combinations only: no row can divide by anything, so
the slopes where dl or JM vanish need no special treatment.
"""

from itertools import product
from math import gcd

COORD_VARS = ("X", "Y", "w", "C", "Cp", "D", "Dp", "R", "S")
REGION_VARS = (
    "XG", "X0", "YI", "Y0", "ZG", "ZI", "Z0", "D0", "UG", "UI", "UGI", "U0",
    "VG", "VI", "VGI", "V0", "extG", "extI", "extGI",
)
VARS = COORD_VARS + REGION_VARS
GROUPS = ("box", "coordG", "coordI", "gpos", "branch_G2I2", "S9_fail", "regions", "triple_BGI")


class Form:
    """Integer linear form; `c` maps "K", "T" and variable names to nonzero ints."""

    __slots__ = ("c",)
    __hash__ = None

    def __init__(self, c):
        self.c = {k: v for k, v in c.items() if v}

    def __add__(self, other):
        out = dict(self.c)
        for k, v in other.c.items():
            out[k] = out.get(k, 0) + v
        return Form(out)

    def __neg__(self):
        return Form({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rmul__(self, n):
        if type(n) is not int:
            raise TypeError("Form: integer multiplier required")
        return Form({k: n * v for k, v in self.c.items()})

    def __eq__(self, other):
        return isinstance(other, Form) and self.c == other.c

    def value(self, k, t, point):
        """Exact value at the slope t/k (scaled to edge size k) and a variable assignment."""
        env = {"K": k, "T": t}
        return sum(v * (env[n] if n in env else point[n]) for n, v in self.c.items())


K, T = Form({"K": 1}), Form({"T": 1})

# --- specification section 0 ---------------------------------------------------------------
f = K - T
H0 = 2 * K - T
Q = 2 * T - K
P = 3 * T - 2 * K
L = 4 * T - 3 * K
dl = 6 * T - 5 * K
JM = 11 * K - 13 * T
cap = 7 * K - 8 * T
CONSTANTS = {"f": f, "H0": H0, "Q": Q, "P": P, "L": L, "dl": dl, "JM": JM, "cap": cap}

# --- specification section 1 ---------------------------------------------------------------
V = {name: Form({name: 1}) for name in VARS}
X, Y, w, C, Cp, D, Dp, R, S = (V[n] for n in COORD_VARS)
XG, X0, YI, Y0, ZG, ZI, Z0, D0, UG, UI, UGI, U0, VG, VI, VGI, V0, extG, extI, extGI = (
    V[n] for n in REGION_VARS
)

x, y = L + X, L + Y
z = 2 * L - P + X + Y - w
d0 = K - x - y
u = L + JM - X - 2 * Y + w
v0 = L + JM - 2 * X - Y + w
g, gp = Y - w, X - w
J, Jp = JM - 2 * X - Y, JM - X - 2 * Y
h, hp = cap - X - D, cap - Y - Dp
c, cp = L + X + C, L + Y + Cp
a, ap = L + D - R, L + Dp - S
bG = cap + 3 * Y - 2 * X - 2 * w - R
bI = cap + 3 * X - 2 * Y - 2 * w - S
eps1 = bG - Q + y + S
eps2 = bI - Q + x + R
s = UGI + VGI + extGI

DERIVED = {
    "x": x, "y": y, "z": z, "d0": d0, "u": u, "v0": v0, "g": g, "gp": gp, "J": J, "Jp": Jp,
    "h": h, "hp": hp, "c": c, "cp": cp, "a": a, "ap": ap, "bG": bG, "bI": bI,
    "eps1": eps1, "eps2": eps2, "s": s,
}


# --- specification section 2 ---------------------------------------------------------------
def _ge(src, text, form):
    return [(src, text + " >= 0", form, False)]


def _gt(src, text, form):
    return [(src, text + " > 0", form, True)]


def _eq(src, text, form):
    return [(src, text + " = 0 [>=]", form, False), (src, text + " = 0 [<=]", -form, False)]


def _coord(src, names, c_, j_, d_, r_, h_, a_):
    nc, nj, nd, nr, nh, na = names
    return (
        _ge(src, nc, c_)
        + _ge(src, f"{nj} - {nc}", j_ - c_)
        + _ge(src, nd, d_)
        + _ge(src, f"{nd} + {nc} - {nj}", d_ + c_ - j_)
        + _ge(src, f"{nr} - {nc}", r_ - c_)
        + _ge(src, f"{nj} + w + {nr} - {nd}", j_ + w + r_ - d_)
        + _ge(src, nh, h_)
        + _ge(src, na, a_)
    )


COMMON = (
    _ge("box", "X - Y", X - Y)
    + _gt("box", "w", w)
    + _gt("box", "Y - w", Y - w)
    + _ge("box", "JM - 2X - Y", JM - 2 * X - Y)
    + _ge("box", "JM - X - 2Y", JM - X - 2 * Y)
    + _ge("box", "X", X)
    + _ge("box", "Y", Y)
    + _coord("coordG", ("C", "J", "D", "R", "h", "a"), C, J, D, R, h, a)
    + _coord("coordI", ("Cp", "Jp", "Dp", "S", "hp", "ap"), Cp, Jp, Dp, S, hp, ap)
    + _gt("gpos", "g", g)
    + _gt("gpos", "gp", gp)
    + _ge("branch_G2I2", "c + bI - Q", c + bI - Q)
    + _ge("branch_G2I2", "cp + bG - Q", cp + bG - Q)
    + _gt("S9_fail", "eps1", eps1)
    + _gt("S9_fail", "eps2", eps2)
    + _gt("S9_fail", "3*eps1 - (x - 2f)", 3 * eps1 - (x - 2 * f))
    + _gt("S9_fail", "3*eps2 - (y - 2f)", 3 * eps2 - (y - 2 * f))
    + _eq("regions", "XG - h", XG - h)
    + _eq("regions", "X0 - (x - h)", X0 - (x - h))
    + _eq("regions", "YI - hp", YI - hp)
    + _eq("regions", "Y0 - (y - hp)", Y0 - (y - hp))
    + _eq("regions", "ZG + ZI + Z0 - z", ZG + ZI + Z0 - z)
    + _eq("regions", "D0 - d0", D0 - d0)
    + _eq("regions", "UG + UI + UGI + U0 - u", UG + UI + UGI + U0 - u)
    + _eq("regions", "VG + VI + VGI + V0 - v0", VG + VI + VGI + V0 - v0)
    + _eq("regions", "ZG + UG + UGI - c", ZG + UG + UGI - c)
    + _eq("regions", "ZI + VI + VGI - cp", ZI + VI + VGI - cp)
    + _eq("regions", "VG + VGI - a", VG + VGI - a)
    + _eq("regions", "UI + UGI - ap", UI + UGI - ap)
    + _eq("regions", "|G| - K", XG + ZG + UG + UGI + VG + VGI + extG + extGI - K)
    + _eq("regions", "|I| - K", YI + ZI + UI + UGI + VI + VGI + extI + extGI - K)
    + _ge("regions", "g - ZG", g - ZG)
    + _ge("regions", "gp - ZI", gp - ZI)
    + [row for name in REGION_VARS for row in _ge("regions", name, V[name])]
    + _gt("triple_BGI", "sigma_bound: (3K - 2T) - (s + h + hp)", 3 * K - 2 * T - (s + h + hp))
    + _ge("triple_BGI", "K - s", K - s)
)

DOUBLES = (("s", s), ("h", h), ("hp", hp))


def _arm(active):
    """All doubles <= Q, one choice of active positive parts, and the arm inequality."""
    out = []
    for name, p in DOUBLES:
        out += _ge("triple_BGI", f"arm: Q - {name}", Q - p)
    total = -(s + h + hp - T)
    for (name, p), on in zip(DOUBLES, active):
        if on:
            out += _ge("triple_BGI", f"arm: 2{name} - Q", 2 * p - Q)
            total = total + (2 * p - Q)
        else:
            out += _ge("triple_BGI", f"arm: Q - 2{name}", Q - 2 * p)
    return out + _gt("triple_BGI", "arm: sum of active (2p - Q) - (s + h + hp - T)", total)


def _gap(high):
    out = []
    for (name, p), up in zip(DOUBLES, high):
        if up:
            out += _ge("triple_BGI", f"gap: {name} - y", p - y)
        else:
            out += _ge("triple_BGI", f"gap: (L - dl) - {name}", L - dl - p)
    return out


def _over(name, p):
    return _gt("triple_BGI", f"over: {name} - Q", p - Q)


def _build_branches():
    regimes = [
        ("arm:" + "".join("+" if on else "-" for on in active), _arm(active))
        for active in product((True, False), repeat=3)
    ]
    regimes += [(f"over:{name}", _over(name, p)) for name, p in DOUBLES]
    gaps = [
        ("gap:" + "".join("H" if up else "L" for up in high), _gap(high))
        for high in product((True, False), repeat=3)
    ]
    return {f"{r}|{q}": extra + side for r, extra in regimes for q, side in gaps}


# Regime (8 sign patterns of the arm inequality, or which double exceeds Q) times gap side
# (H: p >= y, L: p <= L - dl), both in the order s, h, hp. The union covers every point allowed
# by the triple rows; the three "over" regimes may overlap.
BRANCHES = _build_branches()

# The other reading of "that branch keeps only sigma_bound": no gap rows and no s <= K above Q.
NARROW = {f"narrow-over:{name}": _over(name, p) for name, p in DOUBLES}


def check_slope(k, t):
    for v in (k, t):
        if type(v) is not int:
            raise TypeError(f"K and T must be int, got {type(v).__name__}")
    if not 0 < t < k:
        raise ValueError(f"need 0 < T < K, got K={k} T={t}")
    if gcd(k, t) != 1:
        raise ValueError(f"K and T must be coprime, got K={k} T={t}")


def forms(branch=None):
    """Symbolic rows (src, text, form, strict) of a branch, or the common rows alone."""
    if branch is None:
        return list(COMMON)
    if branch in NARROW:
        return [r for r in COMMON if r[1] != "K - s >= 0"] + NARROW[branch]
    return COMMON + BRANCHES[branch]


def instantiate(rows, k, t):
    """Rows at the slope t/k in the format of exact_lp.decide."""
    check_slope(k, t)
    return [
        {
            "coeffs": {n: v for n, v in form.c.items() if n not in ("K", "T")},
            "const": form.c.get("K", 0) * k + form.c.get("T", 0) * t,
            "strict": strict,
            "src": src,
            "row": text,
        }
        for src, text, form, strict in rows
    ]


def system(k, t, branch):
    return instantiate(forms(branch), k, t)
