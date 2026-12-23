# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Row-by-row comparison of rows.py with the generator chain_system.py.

The two encodings were written separately: rows.py from the barrier specification, the generator
from the geometry of the chain. Certificates cannot reveal a row that is wrong in the same way in
both the system and its certificate, so the rows themselves are compared as forms in K, T and the
variables, with strictness, up to a positive factor.
"""

from fractions import Fraction

# generator key -> row text in rows.py
PAIRS = {
    "base.y<=x": "X - Y >= 0", "base.w>0": "w > 0", "base.g>0": "g > 0", "base.2x+y": "JM - 2X - Y >= 0",
    "base.c_ub": "J - C >= 0", "base.h_triangle": "D + C - J >= 0", "base.eG>=0": "R - C >= 0",
    "base.a_ub": "J + w + R - D >= 0", "base.h>=0": "h >= 0", "base.a>=0": "a >= 0",
    "base.c'_ub": "Jp - Cp >= 0", "base.h'_triangle": "Dp + Cp - Jp >= 0", "base.eI>=0": "S - Cp >= 0",
    "base.a'_ub": "Jp + w + S - Dp >= 0", "base.h'>=0": "hp >= 0", "base.a'>=0": "ap >= 0",
    "case.G2": "c + bI - Q >= 0", "case.I2": "cp + bG - Q >= 0",
    "case.S9.eps>0[1]": "eps1 > 0", "case.S9.eps>0[2]": "eps2 > 0",
    "goal.S9.3e[1]": "3*eps1 - (x - 2f) > 0", "goal.S9.3e[2]": "3*eps2 - (y - 2f) > 0",
    "gi.U": "UG + UI + UGI + U0 - u = 0", "gi.V": "VG + VI + VGI + V0 - v0 = 0", "gi.Z": "ZG + ZI + Z0 - z = 0",
    "gi.h": "XG - h = 0", "gi.h'": "YI - hp = 0", "gi.c": "ZG + UG + UGI - c = 0",
    "gi.c'": "ZI + VI + VGI - cp = 0", "gi.a": "VG + VGI - a = 0", "gi.a'": "UI + UGI - ap = 0",
    "gi.g": "g - ZG >= 0", "gi.g'": "gp - ZI >= 0",
    "bgi.star": "sigma_bound: (3K - 2T) - (s + h + hp) > 0",
    "case.bgi.arm.hi": "arm: 2s - Q >= 0", "case.bgi.arm.lo": "arm: Q - 2s >= 0",
    "case.bgi.arm.guard": "arm: Q - s >= 0", "case.bgi.arm.off": "over: s - Q > 0",
    "bgi.arm.hi": "arm:+-- inequality", "bgi.arm.lo": "arm:--- inequality",
    "case.bgi.gap.lo": "gap: (L - dl) - s >= 0", "case.bgi.gap.hi": "gap: s - y >= 0",
}
# X0 - (x - h) = (XG + X0 - x) - (XG - h), and the same for Y0.
SUMS = {"X0 - (x - h) = 0": ("gi.X", "gi.h"), "Y0 - (y - hp) = 0": ("gi.Y", "gi.h'")}


def own_rows(R):
    """All distinct rows of rows.py: text -> (coefficients, strict), equalities once.

    The arm inequality has one text but a different form for each sign pattern.
    """
    out = {}
    for branch in R.BRANCHES:
        for _, text, form, strict in R.forms(branch):
            key = f"{branch.split('|')[0]} inequality" if text.startswith("arm: sum") else text.removesuffix(" [>=]")
            if not text.endswith("[<=]"):
                out[key] = (dict(form.c), strict)
    return out


def _normal(coeffs):
    """Write |G n I| through its parts, set ZGI = 0 as the specification does, and scale."""
    c = {k: Fraction(v) for k, v in coeffs.items()}
    whole, outer = c.pop("GI", 0), c.pop("OGI", 0)
    c.pop("ZGI", None)
    for name, extra in (("UGI", whole), ("VGI", whole), ("extGI", whole + outer)):
        c[name] = c.get(name, 0) + extra
    top = max(map(abs, c.values()))
    return {k: v / top for k, v in c.items() if v}


def compare(mine, G):
    def theirs(key):
        form, strict, _ = G.ROWS[key if key in G.ROWS else key + "[>=]"]
        return form.c, strict

    differences = [[key, f"missing: {text}"] for key, text in PAIRS.items() if text not in mine]
    for key, text in PAIRS.items():
        coeffs, strict = theirs(key)
        if text in mine and (_normal(coeffs) != _normal(mine[text][0]) or strict != mine[text][1]):
            differences.append([key, text])
    for text, (one, two) in SUMS.items():
        a, b = theirs(one)[0], theirs(two)[0]
        if _normal({k: a.get(k, 0) - b.get(k, 0) for k in {**a, **b}}) != _normal(mine[text][0]):
            differences.append([f"{one} - {two}", text])
    matched = set(PAIRS.values()) | set(SUMS)
    signs = {t for t, (c, strict) in mine.items() if len(c) == 1 and not strict and set(c.values()) == {1}}
    return {
        "compared": len(PAIRS) + len(SUMS), "differences": differences, "sign_rows": len(signs),
        "only_in_specification": sorted(t for t in mine if t not in matched and t not in signs),
    }
