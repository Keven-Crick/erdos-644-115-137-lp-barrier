# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Verification suite for exact_lp.py.

Runs:
  1. Anchor check: verifies all 2,846 certificates in certs_115_137.dat (exact 20 groups).
  2. Round-trip check: emit_certs_v1(load_certs_v1(anchor)) == anchor byte-for-byte + SHA-256.
  3. 48 solver self-tests covering empty/constant/unbounded/degenerate/cycling/strict-only/
     rational-denominator/systems of the transversal problem + permutation determinism; writes all
     solver-generated Farkas certs to solver_certs.dat for C++20 cross-checking.
  4. 14 genuine fail-closed negative controls (and emits malformed CERTS_V1 fixtures for C++).

Usage:
  python3 test_exact_lp.py <anchor_dat> <roundtrip_dat> <solver_certs_dat> <nc_dir> <out_json>
"""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from exact_lp import (
    decide,
    emit_certs_v1,
    load_certs_v1,
    verify_farkas_cert,
    verify_witness,
)

EXPECTED_GROUPS = {
    "cross_pre": 520,
    "gpos": 6,
    "middle": 31,
    "min": 14,
    "no14": 72,
    "noG4I4": 390,
    "oIhi_I1_G4": 18,
    "oIhi_I1_S9": 16,
    "oIhi_I1_prune": 34,
    "oIhi_I1_rpr": 2,
    "offset": 12,
    "orientG": 12,
    "orientI_I1": 12,
    "orientI_bnd": 12,
    "prune": 14,
    "prune0": 3,
    "S9_aux1": 624,
    "S9_aux2": 624,
    "S9_core": 416,
    "strongF": 14,
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def r(coeffs: dict, const=0, strict: bool = False, src: str = "test") -> dict:
    return {"coeffs": coeffs, "const": const, "strict": strict, "src": src}


def eq_rows(coeffs: dict, const=0, src: str = "eq") -> list[dict]:
    neg = {k: -v for k, v in coeffs.items()}
    return [r(coeffs, const, False, f"{src}_ge"), r(neg, -const, False, f"{src}_le")]


def cert_to_decide_system(cert: dict) -> tuple[list[dict], list[str]]:
    """Convert a CERTS_V1 anchor cert (implicitly x_j >= 0, R_i . [1; x] <= 0 / < 0) to decide() format."""
    vnames = cert["cols"][1:]
    rows = []
    for i, row in enumerate(cert["rows"]):
        coeffs = {vnames[j]: -row[j + 1] for j in range(len(vnames)) if row[j + 1] != 0}
        rows.append(r(coeffs, -row[0], bool(cert["strict"][i]), f"cert_row_{i}"))
    for v in vnames:
        rows.append(r({v: 1}, 0, False, f"nonneg_{v}"))
    return rows, vnames


def build_witness_162_193_system(add_joint_row: bool = False) -> tuple[list[dict], list[str]]:
    """Exact 14-variable Section-9 sharpness system at alpha = 162/193 (verify_115_137.cpp NC09)."""
    K, T = Fraction(193), Fraction(162)
    f = K - T
    H0 = 2 * K - T
    Q = 2 * T - K
    P = 3 * T - 2 * K
    L = 4 * T - 3 * K
    c7 = 6 * T - 5 * K
    Jmax = 11 * K - 13 * T

    vnames = ["X", "Y", "w", "C", "Cp", "D", "Dp", "R", "Sv", "i_v", "j_v", "o_v", "p_v", "q_v"]

    # Represent each affine form as (coeffs_dict, const)
    def var(name: str):
        return ({name: Fraction(1)}, Fraction(0))

    def const_f(val):
        return ({}, Fraction(val))

    def add(e1, e2, s2=Fraction(1)):
        out = dict(e1[0])
        for k, v in e2[0].items():
            nv = out.get(k, Fraction(0)) + s2 * v
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return (out, e1[1] + s2 * e2[1])

    def sub(e1, e2):
        return add(e1, e2, Fraction(-1))

    def scale(e, s):
        s = Fraction(s)
        if s == 0:
            return ({}, Fraction(0))
        return ({k: v * s for k, v in e[0].items()}, e[1] * s)

    def sum_all(*exprs):
        acc = ({}, Fraction(0))
        for e in exprs:
            acc = add(acc, e)
        return acc

    X, Y, w = var("X"), var("Y"), var("w")
    C, Cp, D, Dp = var("C"), var("Cp"), var("D"), var("Dp")
    R, Sv = var("R"), var("Sv")
    i_v, j_v, o_v, p_v, q_v = var("i_v"), var("j_v"), var("o_v"), var("p_v"), var("q_v")

    x = add(const_f(L), X)
    y = add(const_f(L), Y)
    z = sum_all(const_f(2 * L - P), X, Y, scale(w, -1))
    g = sub(Y, w)
    gp = sub(X, w)
    J = sum_all(const_f(Jmax), scale(X, -2), scale(Y, -1))
    Jp = sum_all(const_f(Jmax), scale(X, -1), scale(Y, -2))
    h = sum_all(const_f(K - 2 * L), scale(X, -1), scale(D, -1))
    c = add(x, C)
    a = sum_all(const_f(L), D, scale(R, -1))
    hp = sum_all(const_f(K - 2 * L), scale(Y, -1), scale(Dp, -1))
    cp = add(y, Cp)
    ap = sum_all(const_f(L), Dp, scale(Sv, -1))
    u = sum_all(const_f(K), scale(y, -1), scale(z, -1))
    v = sum_all(const_f(K), scale(x, -1), scale(z, -1))
    bG = sum_all(y, a, scale(g, 2), h, scale(x, -1), const_f(-L))
    bI = sum_all(x, ap, scale(gp, 2), hp, scale(y, -1), const_f(-L))
    ell = sub(Y, D)
    eps1 = sub(bG, sum_all(const_f(Q), scale(y, -1), scale(Sv, -1)))
    eps2 = sub(bI, sum_all(const_f(Q), scale(x, -1), scale(R, -1)))

    rows: list[dict] = []

    def ge(expr, src: str):
        rows.append(r(expr[0], expr[1], False, src))

    def gt(expr, src: str):
        rows.append(r(expr[0], expr[1], True, src))

    ge(sub(X, Y), "Y<=X")
    gt(w, "w>0")
    gt(sub(Y, w), "w<Y")
    ge(J, "2X+Y<=Jmax")

    ge(C, "C>=0")
    ge(sub(J, C), "C<=J")
    ge(D, "D>=0")
    ge(sub(add(D, C), J), "D+C>=J")
    ge(sub(R, C), "R>=C")
    ge(sub(sum_all(J, w, R), D), "D<=J+w+R")

    ge(Cp, "Cp>=0")
    ge(sub(Jp, Cp), "Cp<=Jp")
    ge(Dp, "Dp>=0")
    ge(sub(add(Dp, Cp), Jp), "Dp+Cp>=Jp")
    ge(sub(Sv, Cp), "Sv>=Cp")
    ge(sub(sum_all(Jp, w, Sv), Dp), "Dp<=Jp+w+Sv")

    ge(h, "h>=0")
    ge(a, "a>=0")
    ge(hp, "hp>=0")
    ge(ap, "ap>=0")

    ge(sub(p_v, x), "p>=x")
    gt(sub(sum_all(y, p_v, const_f(-P)), q_v), "q<y+p-P")
    ge(i_v, "i>=0")
    ge(sub(q_v, i_v), "i<=q")
    ge(o_v, "o>=0")
    ge(sub(v, o_v), "o<=v")
    ge(sum_all(const_f(K), scale(p_v, -1), scale(q_v, -1), scale(o_v, -1)), "q+o<=K-p")

    gt(sub(sum_all(y, z, h), const_f(T - c7)), "y+z+h>T-c7")
    ge(sub(const_f(Q), sum_all(cp, x, z, const_f(-L))), "cp+x+z-L<=Q")
    gt(sub(sum_all(x, z, hp), sub(const_f(T), X)), "x+z+hp>T-X")
    gt(sub(sub(x, const_f(f)), sub(cp, hp)), "cp-hp<x-f")

    gt(sub(Y, D), "D<Y")
    ge(sub(sum_all(const_f(H0), scale(x, -1), scale(y, -1), ell), p_v), "p<=H0-x-y+ell")
    ge(j_v, "j>=0")
    ge(sub(add(g, ell), j_v), "j<=g+ell")

    gt(sub(sum_all(x, y, u, scale(g, 2), j_v, q_v, scale(i_v, -1), a), const_f(2 * T)), "s9_a")
    gt(sub(sum_all(x, y, u, scale(g, 2), j_v, q_v, scale(i_v, -1), o_v), const_f(2 * T)), "s9_o")
    gt(sub(sum_all(y, i_v, j_v, o_v), const_f(T)), "y+i+j+o>T")
    gt(sub(sum_all(x, q_v, j_v), const_f(Q)), "x+q+j>Q")

    ge(sub(D, sum_all(Y, scale(X, -1), w)), "D>=Y-X+w")
    ge(sub(sum_all(X, scale(Y, -1), w), Dp), "Dp<=X-Y+w")
    ge(sub(add(c, bI), const_f(Q)), "G2")
    ge(sub(add(cp, bG), const_f(Q)), "I2")
    gt(eps1, "eps1>0")
    gt(eps2, "eps2>0")
    gt(sub(scale(eps1, 3), sub(x, const_f(2 * f))), "3eps1>x-2f")
    gt(sub(scale(eps2, 3), sub(y, const_f(2 * f))), "3eps2>y-2f")

    if add_joint_row:
        gt(sub(sum_all(h, hp, scale(a, Fraction(1, 2)), scale(ap, Fraction(1, 2))), const_f(T)), "joint_row")

    return rows, vnames


def build_solver_tests(anchor_certs: list[dict]) -> list[tuple[str, list[dict], list[str], str, bool]]:
    """Return 48 solver test cases: (name, rows, vars, expected_status, require_den_gt_1)."""
    by_group: dict[str, list[dict]] = {}
    for c in anchor_certs:
        by_group.setdefault(c["group"], []).append(c)

    tests: list[tuple[str, list[dict], list[str], str, bool]] = []

    # --- Group 1: Empty & constant-only edge cases (6) ---
    tests.append(("T01_empty_rows_empty_vars", [], [], "FEASIBLE", False))
    tests.append(("T02_empty_rows_two_vars", [], ["x", "y"], "FEASIBLE", False))
    tests.append(("T03_const_only_feasible", [r({}, 0, False), r({}, Fraction(3, 5), True)], [], "FEASIBLE", False))
    tests.append(("T04_const_only_infeas_nonstrict", [r({}, Fraction(-1, 7), False)], [], "INFEASIBLE", False))
    tests.append(("T05_const_only_infeas_strict_zero", [r({}, 0, True)], [], "INFEASIBLE", False))
    tests.append(("T06_zero_coeff_row_and_eq", [r({}, 2, False), *eq_rows({"x": 1}, -1)], ["x"], "FEASIBLE", False))

    # --- Group 2: Strict-only & mixed strict/non-strict (8) ---
    tests.append(("T07_strict_only_x_and_neg_x", [r({"x": 1}, 0, True), r({"x": -1}, 0, True)], ["x"], "INFEASIBLE", False))
    tests.append(("T08_mixed_x_ge_0_neg_x_gt_0", [r({"x": 1}, 0, False), r({"x": -1}, 0, True)], ["x"], "INFEASIBLE", False))
    tests.append(("T09_mixed_rational_boundary", [r({"x": 1}, Fraction(-3, 7), False), r({"x": -1}, Fraction(3, 7), True)], ["x"], "INFEASIBLE", False))
    tests.append(("T10_2d_strict_vs_nonstrict", [r({"x": 1, "y": 1}, -1, True), r({"x": -1, "y": -1}, 1, False)], ["x", "y"], "INFEASIBLE", False))
    tests.append(("T11_nonneg_sum_strict_infeas", [r({"x": 1}, 0, False), r({"y": 1}, 0, False), r({"x": 1, "y": 1}, 0, True), r({"x": -1, "y": -1}, 0, False)], ["x", "y"], "INFEASIBLE", False))
    tests.append(("T12_3var_strict_cycle", [r({"x": 1, "y": -1}, 0, True), r({"y": 1, "z": -1}, 0, True), r({"z": 1, "x": -1}, 0, False)], ["x", "y", "z"], "INFEASIBLE", False))
    tests.append(("T13_strict_open_strip", [r({"x": 2}, -1, True), r({"x": -2}, 3, True)], ["x"], "FEASIBLE", False))
    tests.append(("T14_narrow_slope_open_interval", [r({"x": 1}, Fraction(-115, 137), True), r({"x": -1}, Fraction(157, 187), True)], ["x"], "FEASIBLE", True))

    # --- Group 3: Rational-only witnesses with denominator > 1 (8) ---
    tests.append(("T15_unique_2d_rational", [*eq_rows({"x": 2, "y": 3}, -1), *eq_rows({"x": 5, "y": -7}, -2)], ["x", "y"], "FEASIBLE", True))
    tests.append(("T16_unique_2d_neg_rational", [*eq_rows({"x": 3, "y": 2}, 1), *eq_rows({"x": 1, "y": -4}, -3)], ["x", "y"], "FEASIBLE", True))
    tests.append(("T17_unique_3d_rational", [*eq_rows({"x": 1, "y": 2, "z": 3}, -1), *eq_rows({"x": 2, "y": -1, "z": 1}, 0), *eq_rows({"x": 3, "y": 1, "z": -2}, -2)], ["x", "y", "z"], "FEASIBLE", True))
    tests.append(("T18_strict_open_no_integer", [r({"x": 7}, -3, True), r({"x": -7}, 4, True)], ["x"], "FEASIBLE", True))
    tests.append(("T19_fractional_input_unique", [*eq_rows({"x": Fraction(1, 3), "y": Fraction(2, 5)}, Fraction(-7, 11)), *eq_rows({"x": Fraction(4, 7), "y": Fraction(-1, 2)}, Fraction(3, 13))], ["x", "y"], "FEASIBLE", True))
    tests.append(("T20_negative_only_interval", [r({"x": -1}, Fraction(-5, 3), False), r({"x": 1}, Fraction(7, 4), False)], ["x"], "FEASIBLE", True))
    tests.append(("T21_high_precision_open_gap", [r({"x": 1}, Fraction(-1000000, 1000001), True), r({"x": -1}, 1, True)], ["x"], "FEASIBLE", True))
    tests.append(("T22_4d_hilbert_unique", [
        *eq_rows({"x0": Fraction(1, 1), "x1": Fraction(1, 2), "x2": Fraction(1, 3), "x3": Fraction(1, 4)}, Fraction(-1, 17)),
        *eq_rows({"x0": Fraction(1, 2), "x1": Fraction(1, 3), "x2": Fraction(1, 4), "x3": Fraction(1, 5)}, 0),
        *eq_rows({"x0": Fraction(1, 3), "x1": Fraction(1, 4), "x2": Fraction(1, 5), "x3": Fraction(1, 6)}, 0),
        *eq_rows({"x0": Fraction(1, 4), "x1": Fraction(1, 5), "x2": Fraction(1, 6), "x3": Fraction(1, 7)}, 0),
    ], ["x0", "x1", "x2", "x3"], "FEASIBLE", True))

    # --- Group 4: Unbounded feasible regions (4) ---
    tests.append(("T23_unbounded_halfspace", [r({"x": 1}, -10, False)], ["x"], "FEASIBLE", False))
    tests.append(("T24_unbounded_strict_cone", [r({"x": 1}, 0, True), r({"y": 1, "x": -2}, -1, True)], ["x", "y"], "FEASIBLE", False))
    tests.append(("T25_unbounded_negative_ray", [r({"x": -1}, -100, False), r({"x": 1, "y": -1}, -5, False)], ["x", "y"], "FEASIBLE", False))
    tests.append(("T26_unused_free_var", [r({"x": 1, "y": 1}, -1, False)], ["x", "y", "z"], "FEASIBLE", False))

    # --- Group 5: Degenerate & cycling-prone LPs (8) ---
    beale_base = [
        r({"x1": Fraction(-1, 4), "x2": 8, "x3": 1, "x4": -9}, 0, False, "beale1"),
        r({"x1": Fraction(-1, 2), "x2": 12, "x3": Fraction(1, 2), "x4": -3}, 0, False, "beale2"),
        r({"x3": -1}, 1, False, "beale3"),
        r({"x1": 1}, 0, False), r({"x2": 1}, 0, False), r({"x3": 1}, 0, False), r({"x4": 1}, 0, False),
    ]
    beale_obj = {"x1": Fraction(3, 4), "x2": -20, "x3": Fraction(1, 2), "x4": -6}
    tests.append(("T27_beale_1955_cycling_feasible", [*beale_base, r(beale_obj, Fraction(-5, 4), False)], ["x1", "x2", "x3", "x4"], "FEASIBLE", False))
    tests.append(("T28_beale_1955_cycling_infeasible", [*beale_base, r(beale_obj, Fraction(-5, 4), True)], ["x1", "x2", "x3", "x4"], "INFEASIBLE", False))

    degen_origin = [
        r({"x": 1}, 0, False), r({"y": 1}, 0, False), r({"z": 1}, 0, False),
        r({"x": 1, "y": 1}, 0, False), r({"y": 1, "z": 1}, 0, False), r({"x": 1, "z": 1}, 0, False),
        r({"x": 2, "y": -1, "z": 1}, 0, False), r({"x": -1, "y": 2, "z": 1}, 0, False),
        r({"x": -1, "y": -1, "z": -1}, 0, False),
        r({"x": 1, "y": 1, "z": 1}, 0, True),
    ]
    tests.append(("T29_degenerate_10_planes_origin_infeas", degen_origin, ["x", "y", "z"], "INFEASIBLE", False))

    # 10 planes intersecting at (1/3, 2/5, -1/7)
    px, py, pz = Fraction(1, 3), Fraction(2, 5), Fraction(-1, 7)
    degen_pt_rows = []
    for a, b, c in [
        (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
        (1, 1, 1), (-1, -1, -1), (2, -3, 5), (-2, 3, -5),
    ]:
        val = a * px + b * py + c * pz
        degen_pt_rows.append(r({"x": a, "y": b, "z": c}, -val, False))
    tests.append(("T30_degenerate_10_planes_rational_pt", degen_pt_rows, ["x", "y", "z"], "FEASIBLE", True))

    tests.append(("T31_duplicate_scaled_rows_feasible", [
        r({"x": 1, "y": 1}, -3, False), r({"x": 2, "y": 2}, -6, False), r({"x": 3, "y": 3}, -9, False),
        r({"x": -1, "y": -1}, 3, False), r({"x": 1}, -1, False), r({"x": -1}, 1, False),
    ], ["x", "y"], "FEASIBLE", False))
    tests.append(("T32_duplicate_scaled_rows_infeasible", [
        r({"x": 1}, -2, False), r({"x": 3}, -6, False), r({"x": -1}, 1, False), r({"x": -5}, 5, False),
    ], ["x"], "INFEASIBLE", False))

    km_base = [
        r({"x1": 1}, 0, False), r({"x1": -1}, 1, False),
        r({"x2": 1, "x1": Fraction(-1, 4)}, 0, False), r({"x2": -1, "x1": Fraction(-1, 4)}, 1, False),
        r({"x3": 1, "x2": Fraction(-1, 4)}, 0, False), r({"x3": -1, "x2": Fraction(-1, 4)}, 1, False),
    ]
    tests.append(("T33_klee_minty_3d_feasible_tight", [*km_base, r({"x3": 1}, -1, False)], ["x1", "x2", "x3"], "FEASIBLE", False))
    tests.append(("T34_klee_minty_3d_infeasible_strict", [*km_base, r({"x3": 1}, -1, True)], ["x1", "x2", "x3"], "INFEASIBLE", False))

    # --- Group 6: Non-strict infeasibility with H_sum > 0 (6) ---
    tests.append(("T35_simple_interval_contradiction", [r({"x": 1}, -2, False), r({"x": -1}, 1, False)], ["x"], "INFEASIBLE", False))
    tests.append(("T36_triangle_infeasible", [r({"x": 1}, 0, False), r({"y": 1}, 0, False), r({"x": -1, "y": -1}, Fraction(-1, 3), False)], ["x", "y"], "INFEASIBLE", False))
    tests.append(("T37_3d_simplex_4facets_infeasible", [
        r({"x": 1}, 0, False), r({"y": 1}, 0, False), r({"z": 1}, 0, False),
        r({"x": -1, "y": -1, "z": -1}, -1, False),
    ], ["x", "y", "z"], "INFEASIBLE", False))
    tests.append(("T38_fractional_coeffs_infeasible", [
        r({"x": Fraction(2, 3), "y": Fraction(3, 5)}, -2, False),
        r({"x": -1}, 1, False),
        r({"y": -1}, 1, False),
    ], ["x", "y"], "INFEASIBLE", False))
    tests.append(("T39_parallel_slabs_free_vars_infeas", [
        r({"x": 1, "y": 2, "z": -3}, -5, False),
        r({"x": -2, "y": -4, "z": 6}, 9, False),
    ], ["x", "y", "z"], "INFEASIBLE", False))
    tests.append(("T40_5var_multistep_phase1_infeas", [
        r({"a": 1, "b": -1}, -1, False),
        r({"b": 1, "c": -1}, -1, False),
        r({"c": 1, "d": -1}, -1, False),
        r({"d": 1, "e": -1}, -1, False),
        r({"e": 1, "a": -1}, -1, False),
        r({"a": 1}, 10, False),
        r({"e": -1}, 10, False),
    ], ["a", "b", "c", "d", "e"], "INFEASIBLE", False))

    # --- Group 7: Domain-authentic Erdős #644 systems + determinism (8) ---
    c_mid_rows, c_mid_vars = cert_to_decide_system(by_group["middle"][0])
    tests.append(("T41_anchor_middle_0_resolve", c_mid_rows, c_mid_vars, "INFEASIBLE", False))

    c_s9_rows, c_s9_vars = cert_to_decide_system(by_group["S9_core"][0])
    tests.append(("T42_anchor_S9_core_0_resolve", c_s9_rows, c_s9_vars, "INFEASIBLE", False))

    c_cp_rows, c_cp_vars = cert_to_decide_system(by_group["cross_pre"][0])
    tests.append(("T43_anchor_cross_pre_0_resolve", c_cp_rows, c_cp_vars, "INFEASIBLE", False))

    c_sf_rows, c_sf_vars = cert_to_decide_system(by_group["strongF"][0])
    tests.append(("T44_anchor_strongF_0_resolve", c_sf_rows, c_sf_vars, "INFEASIBLE", False))

    plain_rows, plain_vars = build_witness_162_193_system(add_joint_row=False)
    tests.append(("T45_162_193_14var_feasible", plain_rows, plain_vars, "FEASIBLE", False))

    joint_rows, joint_vars = build_witness_162_193_system(add_joint_row=True)
    tests.append(("T46_162_193_plus_joint_row_feasible", joint_rows, joint_vars, "FEASIBLE", False))

    c_aux_rows, c_aux_vars = cert_to_decide_system(by_group["S9_aux1"][0])
    tests.append(("T47_anchor_S9_aux1_0_resolve", c_aux_rows, c_aux_vars, "INFEASIBLE", False))

    c_ng_rows, c_ng_vars = cert_to_decide_system(by_group["noG4I4"][0])
    tests.append(("T48_anchor_noG4I4_0_resolve", c_ng_rows, c_ng_vars, "INFEASIBLE", False))

    return tests


def run_negative_controls(anchor_certs: list[dict], nc_dir: Path) -> list[dict]:
    """Run 14 genuine fail-closed negative controls and write file fixtures for C++ cross-check."""
    nc_dir.mkdir(parents=True, exist_ok=True)
    results: list[dict] = []

    def record(nc_id: str, rejected: bool, detail: str):
        if not rejected:
            raise RuntimeError(f"NEGATIVE CONTROL NOT REJECTED: {nc_id} ({detail})")
        results.append({"id": nc_id, "status": "rejected", "detail": detail})

    # Write malformed CERTS_V1 fixtures for BOTH Python load_certs_v1 and C++ load_certs_strict
    sample_path = nc_dir / "_valid_one.dat"
    emit_certs_v1([anchor_certs[0]], sample_path)
    valid_lines = sample_path.read_text(encoding="utf-8").splitlines()

    # Truncated R line fixture
    trunc_lines = list(valid_lines)
    for idx, ln in enumerate(trunc_lines):
        if ln.startswith("R "):
            trunc_lines[idx] = " ".join(ln.split(" ")[:-1])
            break
    p_trunc_row = nc_dir / "nc_truncated_row.dat"
    p_trunc_row.write_text("\n".join(trunc_lines) + "\n", encoding="utf-8")

    # Duplicate column name fixture
    p_dup_col = nc_dir / "nc_duplicate_col.dat"
    p_dup_col.write_text(
        "CERTS_V1 1\n"
        "CERT nc dup_col 3 2 1\n"
        "COLS H x x\n"
        "W 1 1\n"
        "R 1 0 -1 0\n"
        "R 1 0 1 0\n",
        encoding="utf-8",
    )

    # Truncated cert count fixture (header claims 2, only 1 present)
    trunc_cnt = list(valid_lines)
    trunc_cnt[0] = "CERTS_V1 2"
    p_trunc_cnt = nc_dir / "nc_truncated_count.dat"
    p_trunc_cnt.write_text("\n".join(trunc_cnt) + "\n", encoding="utf-8")

    # Bad header fixture
    bad_hdr = list(valid_lines)
    bad_hdr[0] = "CERTS_V2 1"
    p_bad_hdr = nc_dir / "nc_bad_header.dat"
    p_bad_hdr.write_text("\n".join(bad_hdr) + "\n", encoding="utf-8")

    # Bad row_den <= 0 fixture
    bad_den = list(valid_lines)
    parts = bad_den[1].split(" ")
    parts[5] = "0"
    bad_den[1] = " ".join(parts)
    p_bad_den = nc_dir / "nc_bad_row_den.dat"
    p_bad_den.write_text("\n".join(bad_den) + "\n", encoding="utf-8")

    # Remove the valid sample so nc_dir only holds negative fixtures
    sample_path.unlink()

    # NC01: Flip one active weight sign
    c01 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c01["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    for i in range(len(c01["w"])):
        if c01["w"][i] > 0:
            c01["w"][i] = -c01["w"][i]
            break
    ok, err = verify_farkas_cert(c01)
    record("NC01_flip_weight_sign", not ok, err)

    # NC02: Zero one needed active row weight
    c02 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c02["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    for i in range(len(c02["w"])):
        if c02["w"][i] > 0:
            c02["w"][i] = 0
            break
    ok, err = verify_farkas_cert(c02)
    record("NC02_zero_needed_row", not ok, err)

    # NC03: Clear strict flag on pure-strict anchor cert (H_sum == 0, Z_sum becomes 0)
    c03 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c03["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    c03["strict"] = [0] * len(c03["strict"])
    ok, err = verify_farkas_cert(c03)
    record("NC03_clear_strict_flag", not ok, err)

    # NC04: Invalid strict flag (strict = 2)
    c04 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[1].items()}
    c04["rows"] = [list(row) for row in anchor_certs[1]["rows"]]
    c04["strict"][0] = 2
    ok, err = verify_farkas_cert(c04)
    record("NC04_invalid_strict_flag", not ok, err)

    # NC05: Claim INFEASIBLE for a genuinely feasible system (solver says FEASIBLE; forged cert rejected)
    feas_rows = [
        r({"x": 2, "y": 3}, -5, False),
        r({"x": -1, "y": 4}, -1, True),
        r({"x": -1, "y": -1}, 4, False),
    ]
    res_feas = decide(feas_rows, ["x", "y"])
    forged_cert = {
        "group": "nc",
        "name": "forged_feasible",
        "row_den": 1,
        "cols": ["H", "x", "y"],
        "w": [1, 1, 1],
        "strict": [0, 1, 0],
        "rows": [[5, -2, -3], [1, 1, -4], [-4, 1, 1]],
    }
    ok_forged, err_forged = verify_farkas_cert(forged_cert)
    record(
        "NC05_claim_infeasible_on_feasible_system",
        (res_feas["status"] == "FEASIBLE") and (not ok_forged),
        f"solver={res_feas['status']}, forged_cert_err={err_forged}",
    )

    # NC06: Corrupt one active row coefficient
    c06 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c06["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    for i in range(len(c06["w"])):
        if c06["w"][i] > 0:
            c06["rows"][i][0] -= 1
            break
    ok, err = verify_farkas_cert(c06)
    record("NC06_corrupt_one_coefficient", not ok, err)

    # NC07: Truncate a row (both in-memory and CERTS_V1 file)
    c07 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c07["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    c07["rows"][0].pop()
    ok_mem, err_mem = verify_farkas_cert(c07)
    file_rej = False
    err_file = ""
    try:
        load_certs_v1(p_trunc_row)
    except ValueError as exc:
        file_rej = True
        err_file = str(exc)
    record("NC07_truncate_row", (not ok_mem) and file_rej, f"mem={err_mem}; file={err_file}")

    # NC08: Duplicate column name (both in-memory and CERTS_V1 file)
    c08 = {
        "group": "nc", "name": "dup_col", "row_den": 1,
        "cols": ["H", "x", "x"], "w": [1, 1], "strict": [1, 1],
        "rows": [[0, -1, 0], [0, 1, 0]],
    }
    ok_mem, err_mem = verify_farkas_cert(c08)
    file_rej = False
    err_file = ""
    try:
        load_certs_v1(p_dup_col)
    except ValueError as exc:
        file_rej = True
        err_file = str(exc)
    record("NC08_duplicate_column_name", (not ok_mem) and file_rej, f"mem={err_mem}; file={err_file}")

    # NC09: Wrong column 0 (not 'H')
    c09 = {k: (list(v) if isinstance(v, list) else v) for k, v in anchor_certs[0].items()}
    c09["rows"] = [list(row) for row in anchor_certs[0]["rows"]]
    c09["cols"][0] = "C"
    ok, err = verify_farkas_cert(c09)
    record("NC09_col0_not_H", not ok, err)

    # NC10: Tight non-strict equality boundary (x >= 7 and x <= 7) cert rejected; solver says FEASIBLE
    c10 = {
        "group": "nc", "name": "eq_boundary", "row_den": 1,
        "cols": ["H", "x"], "w": [1, 1], "strict": [0, 0],
        "rows": [[7, -1], [-7, 1]],
    }
    ok_c10, err_c10 = verify_farkas_cert(c10)
    res_eq = decide([r({"x": 1}, -7, False), r({"x": -1}, 7, False)], ["x"])
    record(
        "NC10_nonstrict_equality_boundary",
        (not ok_c10) and res_eq["status"] == "FEASIBLE" and res_eq["witness"] == {"x": "7/1"},
        f"cert_err={err_c10}; solver={res_eq['status']} {res_eq['witness']}",
    )

    # NC11: Forged witness on strict boundary (3x - 1 > 0 tested at x = 1/3)
    strict_rows = [r({"x": 3}, -1, True)]
    ok_w, err_w = verify_witness(strict_rows, ["x"], {"x": "1/3"})
    record("NC11_boundary_witness_violates_strict", not ok_w, err_w)

    # NC12: Float input rejected fail-closed (zero floats)
    float_rej_coeff = False
    float_rej_const = False
    try:
        decide([r({"x": 0.5}, 0, False)], ["x"])
    except TypeError:
        float_rej_coeff = True
    try:
        decide([r({"x": 1}, 0.25, False)], ["x"])
    except TypeError:
        float_rej_const = True
    record("NC12_float_input_rejected", float_rej_coeff and float_rej_const, "TypeError on float coeff & const")

    # NC13: Undeclared variable, reserved 'H' variable, duplicate variable in decide()
    rej_undec = rej_H = rej_dup = False
    try:
        decide([r({"y": 1}, 0, False)], ["x"])
    except ValueError:
        rej_undec = True
    try:
        decide([r({"H": 1}, 0, False)], ["H"])
    except ValueError:
        rej_H = True
    try:
        decide([r({"x": 1}, 0, False)], ["x", "x"])
    except ValueError:
        rej_dup = True
    record("NC13_invalid_vars_rejected", rej_undec and rej_H and rej_dup, "ValueError on undeclared, H, duplicate")

    # NC14: Truncated cert count, bad CERTS_V1 header, bad row_den <= 0
    rej_cnt = rej_hdr = rej_den = False
    try:
        load_certs_v1(p_trunc_cnt)
    except ValueError:
        rej_cnt = True
    try:
        load_certs_v1(p_bad_hdr)
    except ValueError:
        rej_hdr = True
    try:
        load_certs_v1(p_bad_den)
    except ValueError:
        rej_den = True
    record("NC14_malformed_certs_v1_files", rej_cnt and rej_hdr and rej_den, "ValueError on count/header/row_den")

    return results


def main() -> int:
    if len(sys.argv) != 6:
        print("Usage: test_exact_lp.py <anchor_dat> <roundtrip_dat> <solver_certs_dat> <nc_dir> <out_json>", file=sys.stderr)
        return 2

    anchor_path = Path(sys.argv[1])
    rt_path = Path(sys.argv[2])
    solver_certs_path = Path(sys.argv[3])
    nc_dir = Path(sys.argv[4])
    out_json = Path(sys.argv[5])

    # 1. Anchor check: all 2,846 certs in Python
    anchor_certs = load_certs_v1(anchor_path)
    grp_counts: dict[str, int] = {}
    for idx, cert in enumerate(anchor_certs):
        ok, err = verify_farkas_cert(cert)
        if not ok:
            print(f"FAIL anchor cert #{idx} ({cert['group']}/{cert['name']}): {err}", file=sys.stderr)
            return 10
        grp_counts[cert["group"]] = grp_counts.get(cert["group"], 0) + 1
    if len(anchor_certs) != 2846 or grp_counts != EXPECTED_GROUPS:
        print(f"FAIL anchor group count mismatch: total={len(anchor_certs)}", file=sys.stderr)
        return 11

    # 2. Round-trip check
    emit_certs_v1(anchor_certs, rt_path)
    anchor_sha = sha256_file(anchor_path)
    rt_sha = sha256_file(rt_path)
    rt_byte_identical = (anchor_sha == rt_sha)
    if not rt_byte_identical:
        print(f"FAIL round-trip SHA mismatch: anchor={anchor_sha} rt={rt_sha}", file=sys.stderr)
        return 12

    # 3. 48 Solver self-tests + determinism permutation check
    tests = build_solver_tests(anchor_certs)
    solver_certs_out: list[dict] = []
    test_records: list[dict] = []
    feasible_passed = 0
    infeasible_passed = 0
    rational_den_gt1_passed = 0

    for name, rows, vnames, expected_status, require_den_gt_1 in tests:
        res = decide(rows, vnames)
        if res["status"] != expected_status:
            print(f"FAIL {name}: expected {expected_status}, got {res['status']}", file=sys.stderr)
            return 13
        if expected_status == "FEASIBLE":
            if res["cert"] is not None or res["cert_verified"] is not False:
                print(f"FAIL {name}: unexpected cert fields on FEASIBLE", file=sys.stderr)
                return 14
            ok_w, err_w = verify_witness(rows, vnames, res["witness"])
            if not ok_w:
                print(f"FAIL {name}: witness verification failed: {err_w}", file=sys.stderr)
                return 15
            max_den = 1
            for val_s in res["witness"].values():
                den = int(val_s.split("/")[1])
                if den > max_den:
                    max_den = den
            if require_den_gt_1 and max_den <= 1:
                print(f"FAIL {name}: expected rational witness with den > 1, got {res['witness']}", file=sys.stderr)
                return 16
            if max_den > 1:
                rational_den_gt1_passed += 1
            feasible_passed += 1
            test_records.append({
                "name": name,
                "status": "FEASIBLE",
                "witness": res["witness"],
            })
        else:
            if res["witness"] is not None or res["cert_verified"] is not True or res["cert"] is None:
                print(f"FAIL {name}: invalid cert return on INFEASIBLE", file=sys.stderr)
                return 17
            ok_c, err_c = verify_farkas_cert(res["cert"])
            if not ok_c:
                print(f"FAIL {name}: Farkas cert verification failed: {err_c}", file=sys.stderr)
                return 18
            cert_named = dict(res["cert"])
            cert_named["group"] = "exact_lp_selftest"
            cert_named["name"] = name
            solver_certs_out.append(cert_named)
            infeasible_passed += 1
            cert_digest = hashlib.sha256(
                json.dumps(cert_named, sort_keys=True, separators=(",", ":")).encode()
            ).hexdigest()
            test_records.append({
                "name": name,
                "status": "INFEASIBLE",
                "cert_sha256": cert_digest,
            })

    # Determinism check: reverse variable list and dict key insertion order on a nontrivial system
    det_rows_fwd = [
        r({"c": 2, "a": 3, "b": -1, "d": Fraction(1, 2)}, -1, False),
        r({"d": -1, "b": 4, "a": -1, "c": 1}, Fraction(-3, 5), True),
        r({"a": -2, "b": -3, "c": -1, "d": -1}, 5, False),
        r({"a": 1}, 0, False), r({"b": 1}, 0, False), r({"c": 1}, 0, False), r({"d": 1}, 0, False),
    ]
    det_rows_rev = [
        {"coeffs": dict(reversed(list(row["coeffs"].items()))), "const": row["const"], "strict": row["strict"], "src": row["src"]}
        for row in det_rows_fwd
    ]
    res_fwd = decide(det_rows_fwd, ["a", "b", "c", "d"])
    res_rev = decide(det_rows_rev, ["d", "c", "b", "a"])
    determinism_ok = (res_fwd == res_rev and res_fwd["status"] == "FEASIBLE")
    if not determinism_ok:
        print("FAIL determinism check under variable/dict order reversal", file=sys.stderr)
        return 19

    emit_certs_v1(solver_certs_out, solver_certs_path)
    solver_certs_sha = sha256_file(solver_certs_path)

    # 4. 14 Genuine fail-closed negative controls
    nc_results = run_negative_controls(anchor_certs, nc_dir)

    summary = {
        "anchor_certs_verified": len(anchor_certs),
        "anchor_groups": len(grp_counts),
        "anchor_sha256": anchor_sha,
        "roundtrip_sha256": rt_sha,
        "roundtrip_byte_identical": rt_byte_identical,
        "solver_tests_total": len(tests),
        "solver_tests_feasible": feasible_passed,
        "solver_tests_infeasible": infeasible_passed,
        "solver_tests_rational_den_gt1": rational_den_gt1_passed,
        "solver_certs_emitted": len(solver_certs_out),
        "solver_certs_sha256": solver_certs_sha,
        "determinism_var_order_ok": determinism_ok,
        "negative_controls_total": len(nc_results),
        "negative_controls_rejected": sum(1 for x in nc_results if x["status"] == "rejected"),
        "negative_controls": nc_results,
        "test_records_sha256": hashlib.sha256(
            json.dumps(test_records, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest(),
        "verdict": "PASS",
    }
    out_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
