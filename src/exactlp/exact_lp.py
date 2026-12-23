# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact rational linear-arithmetic decision engine with CERTS_V1 Farkas certificates.

Pure Python standard library only (zero floats, zero external dependencies).
Solves exact rational feasibility of systems of linear inequalities:
    sum_j coeffs[j] * x_j + const >= 0   (strict=False)
    sum_j coeffs[j] * x_j + const >  0   (strict=True)
over unconstrained rational variables x in Q^n, using exact rational Phase-I / Phase-II
simplex with Bland's anti-cycling rule and epsilon-free strict homogenization.

Public API (locked):
    decide(rows, vars) -> {
        "status": "FEASIBLE" | "INFEASIBLE",
        "witness": {var: "num/den"} | None,
        "cert": {"cols": [...], "w": [...], "strict": [...], "rows": [[...]], ...} | None,
        "cert_verified": bool,
    }
    emit_certs_v1(certs, path)
    load_certs_v1(path) -> list[dict]

Additional verification helpers:
    verify_farkas_cert(cert) -> (bool, str)
    verify_witness(rows, vars, witness) -> (bool, str)
"""

from fractions import Fraction
import math
from pathlib import Path

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
NEG_ONE = Fraction(-1, 1)


def _require_strict_int(val, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{label}: expected int, got {type(val).__name__}")
    return val


def _to_fraction(val, label: str) -> Fraction:
    if isinstance(val, bool):
        raise TypeError(f"{label}: bool is not allowed; expected int or Fraction")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    raise TypeError(f"{label}: expected int or Fraction, got {type(val).__name__}")


def _parse_int_token(tok: str, label: str) -> int:
    if not tok:
        raise ValueError(f"{label}: empty integer token")
    body = tok[1:] if tok[0] == "-" else tok
    if not body or not body.isascii() or not body.isdigit():
        raise ValueError(f"{label}: invalid integer token {tok!r}")
    return int(tok)


def _parse_rational_str(val, label: str) -> Fraction:
    if isinstance(val, bool):
        raise TypeError(f"{label}: bool is not a valid rational")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if not isinstance(val, str):
        raise TypeError(f"{label}: expected 'num/den' str, int, or Fraction")
    if "/" not in val:
        raise ValueError(f"{label}: expected 'num/den' format, got {val!r}")
    parts = val.split("/")
    if len(parts) != 2:
        raise ValueError(f"{label}: malformed rational string {val!r}")
    num = _parse_int_token(parts[0], f"{label}.num")
    den = _parse_int_token(parts[1], f"{label}.den")
    if den <= 0:
        raise ValueError(f"{label}: denominator must be positive, got {den}")
    return Fraction(num, den)


def _format_rational(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def _validate_vars(vars_in) -> list[str]:
    raw = list(vars_in)
    seen = set()
    for idx, v in enumerate(raw):
        if not isinstance(v, str) or not v:
            raise ValueError(f"vars[{idx}]: variable name must be a non-empty string")
        if any(ch.isspace() for ch in v):
            raise ValueError(f"vars[{idx}]: variable name {v!r} must not contain whitespace")
        if v == "H":
            raise ValueError("vars: 'H' is reserved for the homogenizing constant column")
        if v in seen:
            raise ValueError(f"vars: duplicate variable name {v!r}")
        seen.add(v)
    return sorted(raw)


def _validate_rows(rows_in, var_list: list[str]) -> tuple[list[list[Fraction]], list[Fraction], list[int]]:
    var_index = {v: j for j, v in enumerate(var_list)}
    n = len(var_list)
    a_mat: list[list[Fraction]] = []
    b_vec: list[Fraction] = []
    s_vec: list[int] = []
    for i, row in enumerate(rows_in):
        if not isinstance(row, dict):
            raise TypeError(f"rows[{i}]: expected dict, got {type(row).__name__}")
        if "coeffs" not in row or "const" not in row or "strict" not in row:
            raise ValueError(f"rows[{i}]: missing required keys ('coeffs', 'const', 'strict')")
        coeffs = row["coeffs"]
        if not isinstance(coeffs, dict):
            raise TypeError(f"rows[{i}].coeffs: expected dict")
        strict = row["strict"]
        if not isinstance(strict, bool):
            raise TypeError(f"rows[{i}].strict: expected bool, got {type(strict).__name__}")
        const_val = _to_fraction(row["const"], f"rows[{i}].const")
        a_row = [ZERO] * n
        for k in sorted(coeffs.keys()):
            if k not in var_index:
                raise ValueError(f"rows[{i}].coeffs: undeclared variable {k!r}")
            a_row[var_index[k]] = _to_fraction(coeffs[k], f"rows[{i}].coeffs[{k!r}]")
        a_mat.append(a_row)
        b_vec.append(const_val)
        s_vec.append(1 if strict else 0)
    return a_mat, b_vec, s_vec


def verify_farkas_cert(cert: dict) -> tuple[bool, str]:
    """Verify an integer Farkas certificate under exact CERTS_V1 semantics.

    Semantics (identical to verify_115_137.cpp plus duplicate-column guard):
      - Column 0 is the homogenizing constant column named "H".
      - Column names are unique non-empty whitespace-free strings.
      - Every weight w[i] >= 0 (exact int).
      - Every strict[i] in {0, 1} (exact int).
      - Every combined column sum col_sum[j] = sum_i w[i] * rows[i][j] >= 0.
      - Strict contradiction: col_sum[0] > 0 OR sum_i w[i] * strict[i] > 0.
    """
    if not isinstance(cert, dict):
        return False, "cert must be a dict"
    for req in ("cols", "w", "strict", "rows"):
        if req not in cert:
            return False, f"missing key {req!r}"

    cols = cert["cols"]
    w = cert["w"]
    strict = cert["strict"]
    rows = cert["rows"]

    if not isinstance(cols, list) or not isinstance(w, list) or not isinstance(strict, list) or not isinstance(rows, list):
        return False, "cols, w, strict, rows must be lists"

    ncols = len(cols)
    nrows = len(rows)
    if ncols < 1 or nrows < 1 or len(w) != nrows or len(strict) != nrows:
        return False, "malformed dimensions"

    if "row_den" in cert:
        try:
            rd = _require_strict_int(cert["row_den"], "row_den")
        except TypeError as exc:
            return False, str(exc)
        if rd < 1:
            return False, "row_den must be >= 1"

    seen_cols = set()
    for j, col in enumerate(cols):
        if not isinstance(col, str) or not col or any(ch.isspace() for ch in col):
            return False, f"invalid column name at index {j}"
        if col in seen_cols:
            return False, f"duplicate column name {col!r}"
        seen_cols.add(col)
    if cols[0] != "H":
        return False, "column 0 must be H"

    col_sum = [0] * ncols
    z_sum = 0
    for i in range(nrows):
        wi = w[i]
        if isinstance(wi, bool) or not isinstance(wi, int):
            return False, f"non-integer weight w[{i}]"
        if wi < 0:
            return False, f"negative weight w[{i}]"
        si = strict[i]
        if isinstance(si, bool) or not isinstance(si, int) or si not in (0, 1):
            return False, f"invalid strict flag at row {i}"
        row = rows[i]
        if not isinstance(row, list) or len(row) != ncols:
            return False, f"row width mismatch at row {i}"
        for j in range(ncols):
            rij = row[j]
            if isinstance(rij, bool) or not isinstance(rij, int):
                return False, f"non-integer entry rows[{i}][{j}]"
            if wi != 0:
                col_sum[j] += wi * rij
        if wi != 0:
            z_sum += wi * si

    for j in range(ncols):
        if col_sum[j] < 0:
            return False, f"negative combined column {cols[j]}"

    if not (col_sum[0] > 0 or z_sum > 0):
        return False, "no strict contradiction (H_sum == 0 and Z_sum == 0)"

    return True, "ok"


def verify_witness(rows, vars, witness: dict) -> tuple[bool, str]:
    """Verify an exact rational witness against all input rows."""
    try:
        var_list = _validate_vars(vars)
        a_mat, b_vec, s_vec = _validate_rows(rows, var_list)
    except (TypeError, ValueError) as exc:
        return False, f"invalid problem specification: {exc}"

    if not isinstance(witness, dict):
        return False, "witness must be a dict"
    if set(witness.keys()) != set(var_list):
        return False, "witness variable keys do not match vars"

    x_vec: list[Fraction] = []
    for v in var_list:
        try:
            x_vec.append(_parse_rational_str(witness[v], f"witness[{v!r}]"))
        except (TypeError, ValueError) as exc:
            return False, str(exc)

    for i in range(len(a_mat)):
        lhs = b_vec[i]
        a_row = a_mat[i]
        for j in range(len(var_list)):
            aj = a_row[j]
            if aj:
                lhs += aj * x_vec[j]
        if s_vec[i]:
            if not (lhs > ZERO):
                return False, f"strict row {i} violated: value={lhs}"
        else:
            if not (lhs >= ZERO):
                return False, f"non-strict row {i} violated: value={lhs}"

    return True, "ok"


def _pivot(
    tableau: list[list[Fraction]],
    rhs: list[Fraction],
    c: list[Fraction] | None,
    z_val: Fraction,
    basis: list[int],
    row_r: int,
    col_e: int,
) -> Fraction:
    row = tableau[row_r]
    piv = row[col_e]
    ncols = len(row)
    if piv != ONE:
        inv_piv = ONE / piv
        for k in range(ncols):
            v = row[k]
            if v:
                row[k] = v * inv_piv
        row[col_e] = ONE
        if rhs[row_r]:
            rhs[row_r] = rhs[row_r] * inv_piv

    nz_cols = [k for k in range(ncols) if row[k]]
    rhs_r = rhs[row_r]

    for i in range(len(tableau)):
        if i == row_r:
            continue
        ti = tableau[i]
        factor = ti[col_e]
        if not factor:
            continue
        for k in nz_cols:
            ti[k] -= factor * row[k]
        ti[col_e] = ZERO
        if rhs_r:
            rhs[i] -= factor * rhs_r

    if c is not None:
        fc = c[col_e]
        if fc:
            for k in nz_cols:
                c[k] -= fc * row[k]
            c[col_e] = ZERO
            if rhs_r:
                z_val = z_val + fc * rhs_r

    basis[row_r] = col_e
    return z_val


def _run_simplex(
    tableau: list[list[Fraction]],
    rhs: list[Fraction],
    c: list[Fraction],
    z_val: Fraction,
    basis: list[int],
    stop_when_z_neg: bool = False,
) -> tuple[Fraction, str]:
    nrows = len(tableau)
    ncols = len(c)
    while True:
        if stop_when_z_neg and z_val < ZERO:
            return z_val, "EARLY_NEG"

        col_e = -1
        for k in range(ncols):
            if c[k] < ZERO:
                col_e = k
                break
        if col_e < 0:
            return z_val, "OPTIMAL"

        row_r = -1
        best_ratio = ZERO
        best_bvar = -1
        for i in range(nrows):
            a_ie = tableau[i][col_e]
            if a_ie > ZERO:
                ratio = rhs[i] / a_ie
                bvar = basis[i]
                if (
                    row_r < 0
                    or ratio < best_ratio
                    or (ratio == best_ratio and bvar < best_bvar)
                ):
                    row_r = i
                    best_ratio = ratio
                    best_bvar = bvar
        if row_r < 0:
            return z_val, "UNBOUNDED"

        z_val = _pivot(tableau, rhs, c, z_val, basis, row_r, col_e)


def _extract_x_from_basis(basis: list[int], rhs: list[Fraction], n: int) -> list[Fraction]:
    x_pos = [ZERO] * n
    x_neg = [ZERO] * n
    for i, bvar in enumerate(basis):
        if 0 <= bvar < n:
            x_pos[bvar] = rhs[i]
        elif n <= bvar < 2 * n:
            x_neg[bvar - n] = rhs[i]
    return [x_pos[j] - x_neg[j] for j in range(n)]


def _build_and_verify_cert(
    var_list: list[str],
    a_mat: list[list[Fraction]],
    b_vec: list[Fraction],
    s_vec: list[int],
    w_frac: list[Fraction],
) -> dict:
    m = len(a_mat)
    n = len(var_list)

    # Clear row denominators to a single positive integer row_den.
    row_den = 1
    for i in range(m):
        row_den = math.lcm(row_den, b_vec[i].denominator)
        for j in range(n):
            val = a_mat[i][j]
            if val:
                row_den = math.lcm(row_den, val.denominator)

    # CERTS_V1 stores rows in <= 0 (< 0) form: R_i = row_den * [-const_i, -a_{i,0}, ..., -a_{i,n-1}]
    int_rows: list[list[int]] = []
    for i in range(m):
        r0 = (-b_vec[i]) * row_den
        if r0.denominator != 1:
            raise RuntimeError("internal error: non-integer scaled constant")
        row_ints = [int(r0.numerator)]
        for j in range(n):
            rj = (-a_mat[i][j]) * row_den
            if rj.denominator != 1:
                raise RuntimeError("internal error: non-integer scaled coefficient")
            row_ints.append(int(rj.numerator))
        int_rows.append(row_ints)

    # Clear dual weight denominators and reduce by gcd.
    w_den = 1
    for wi in w_frac:
        if wi < ZERO:
            raise RuntimeError(f"internal error: negative dual weight {wi}")
        w_den = math.lcm(w_den, wi.denominator)
    w_int = [int((wi * w_den).numerator) for wi in w_frac]
    g = 0
    for wi in w_int:
        g = math.gcd(g, wi)
    if g <= 0:
        raise RuntimeError("internal error: zero Farkas weight vector")
    if g > 1:
        w_int = [wi // g for wi in w_int]

    cert = {
        "group": "exact_lp",
        "name": "farkas",
        "row_den": row_den,
        "cols": ["H", *var_list],
        "w": w_int,
        "strict": list(s_vec),
        "rows": int_rows,
    }

    ok, err = verify_farkas_cert(cert)
    if not ok:
        raise RuntimeError(f"internal error: generated Farkas cert failed self-check: {err}")

    # Stronger free-variable soundness check: variable column sums must be identically 0.
    for j in range(1, n + 1):
        csum = 0
        for i in range(m):
            if w_int[i]:
                csum += w_int[i] * int_rows[i][j]
        if csum != 0:
            raise RuntimeError(
                f"internal error: free-variable column {cert['cols'][j]} sum is {csum} != 0"
            )

    return cert


def decide(rows, vars) -> dict:
    """Decide exact rational feasibility of linear inequalities with verified witness or Farkas cert.

    rows: list of dicts {"coeffs": {var: Fraction|int, ...}, "const": Fraction|int, "strict": bool, "src": str}
          meaning: sum coeffs*vars + const >= 0  (strict=True: > 0)
    vars: iterable of variable names (unconstrained rational variables; 'H' reserved).
    """
    var_list = _validate_vars(vars)
    a_mat, b_vec, s_vec = _validate_rows(rows, var_list)
    m = len(a_mat)
    n = len(var_list)

    def _finish_feasible(x_vec: list[Fraction]) -> dict:
        witness = {var_list[j]: _format_rational(x_vec[j]) for j in range(n)}
        ok, err = verify_witness(rows, var_list, witness)
        if not ok:
            raise RuntimeError(f"internal error: witness failed self-verification: {err}")
        return {
            "status": "FEASIBLE",
            "witness": witness,
            "cert": None,
            "cert_verified": False,
        }

    def _finish_infeasible(w_frac: list[Fraction]) -> dict:
        cert = _build_and_verify_cert(var_list, a_mat, b_vec, s_vec, w_frac)
        return {
            "status": "INFEASIBLE",
            "witness": None,
            "cert": cert,
            "cert_verified": True,
        }

    # Edge case 1: empty constraints
    if m == 0:
        return _finish_feasible([ZERO] * n)

    # Edge case 2: zero variables (constant-only inequalities)
    if n == 0:
        for i in range(m):
            if b_vec[i] < ZERO or (s_vec[i] and b_vec[i] == ZERO):
                w_frac = [ONE if idx == i else ZERO for idx in range(m)]
                return _finish_infeasible(w_frac)
        return _finish_feasible([])

    has_strict = any(s_vec)

    # Fast check: origin x = 0 already satisfies every row
    origin_ok = True
    for i in range(m):
        if s_vec[i]:
            if not (b_vec[i] > ZERO):
                origin_ok = False
                break
        else:
            if not (b_vec[i] >= ZERO):
                origin_ok = False
                break
    if origin_ok:
        return _finish_feasible([ZERO] * n)

    # Build exact rational simplex tableau with x = x^+ - x^-, optional t in [0, 1]
    if has_strict:
        col_t = 2 * n
        slack_base = 2 * n + 1
        col_slack_t = slack_base + m
        num_real_cols = 2 * n + 1 + m + 1
        num_rows = m + 1
    else:
        col_t = -1
        slack_base = 2 * n
        col_slack_t = -1
        num_real_cols = 2 * n + m
        num_rows = m

    neg_rows = [i for i in range(m) if b_vec[i] < ZERO]
    num_art = len(neg_rows)
    art_base = num_real_cols
    total_cols = num_real_cols + num_art
    art_map = {i: art_base + k for k, i in enumerate(neg_rows)}

    tableau = [[ZERO] * total_cols for _ in range(num_rows)]
    rhs = [ZERO] * num_rows
    basis = [0] * num_rows

    for i in range(m):
        ti = tableau[i]
        ai = a_mat[i]
        bi = b_vec[i]
        if bi >= ZERO:
            for j in range(n):
                aj = ai[j]
                if aj:
                    ti[j] = -aj
                    ti[n + j] = aj
            if has_strict and s_vec[i]:
                ti[col_t] = ONE
            ti[slack_base + i] = ONE
            rhs[i] = bi
            basis[i] = slack_base + i
        else:
            for j in range(n):
                aj = ai[j]
                if aj:
                    ti[j] = aj
                    ti[n + j] = -aj
            if has_strict and s_vec[i]:
                ti[col_t] = NEG_ONE
            ti[slack_base + i] = NEG_ONE
            ti[art_map[i]] = ONE
            rhs[i] = -bi
            basis[i] = art_map[i]

    if has_strict:
        tableau[m][col_t] = ONE
        tableau[m][col_slack_t] = ONE
        rhs[m] = ONE
        basis[m] = col_slack_t

    # Phase I: eliminate artificial variables (if any)
    if num_art > 0:
        c_p1 = [ZERO] * total_cols
        z_p1 = ZERO
        for i in neg_rows:
            z_p1 += rhs[i]
            ti = tableau[i]
            for k in range(num_real_cols):
                if ti[k]:
                    c_p1[k] -= ti[k]
        z_p1, st_p1 = _run_simplex(tableau, rhs, c_p1, z_p1, basis, stop_when_z_neg=False)
        if st_p1 != "OPTIMAL":
            raise RuntimeError(f"internal error: Phase I ended with status {st_p1}")
        if z_p1 > ZERO:
            w_frac = [c_p1[slack_base + i] for i in range(m)]
            return _finish_infeasible(w_frac)

        if not has_strict:
            x_vec = _extract_x_from_basis(basis, rhs, n)
            return _finish_feasible(x_vec)

        # Pivot any degenerate artificial basic variables (rhs == 0) out of the basis.
        for i in range(num_rows):
            if basis[i] >= num_real_cols:
                if rhs[i] != ZERO:
                    raise RuntimeError("internal error: nonzero artificial basic var after z_p1 == 0")
                piv_col = -1
                ti = tableau[i]
                for k in range(num_real_cols):
                    if ti[k] != ZERO:
                        piv_col = k
                        break
                if piv_col < 0:
                    raise RuntimeError("internal error: degenerate artificial row with zero real entries")
                _pivot(tableau, rhs, None, ZERO, basis, i, piv_col)

        tableau = [row[:num_real_cols] for row in tableau]
    else:
        if not has_strict:
            # All b_vec >= 0 and no strict rows already handled by origin_ok, kept as defensive path
            x_vec = _extract_x_from_basis(basis, rhs, n)
            return _finish_feasible(x_vec)

    # Phase II: minimize -t (maximize t <= 1) to achieve strict satisfaction t > 0
    c_p2 = [ZERO] * num_real_cols
    c_p2[col_t] = NEG_ONE
    z_p2 = ZERO
    for i in range(num_rows):
        if basis[i] == col_t:
            row_t = tableau[i]
            for k in range(num_real_cols):
                if row_t[k]:
                    c_p2[k] += row_t[k]
            c_p2[col_t] = ZERO
            z_p2 = -rhs[i]
            break

    z_p2, st_p2 = _run_simplex(tableau, rhs, c_p2, z_p2, basis, stop_when_z_neg=True)
    if z_p2 < ZERO:
        x_vec = _extract_x_from_basis(basis, rhs, n)
        return _finish_feasible(x_vec)
    if st_p2 != "OPTIMAL" or z_p2 != ZERO:
        raise RuntimeError(f"internal error: Phase II unexpected state status={st_p2}, z={z_p2}")

    w_frac = [c_p2[slack_base + i] for i in range(m)]
    return _finish_infeasible(w_frac)


def load_certs_v1(path) -> list[dict]:
    """Load and structurally validate a CERTS_V1 file (byte-compatible with verify_115_137.cpp)."""
    p = Path(path)
    raw = p.read_text(encoding="utf-8")
    lines = raw.splitlines()
    if not lines:
        raise ValueError("empty CERTS_V1 file")
    hdr = lines[0].split(" ")
    if len(hdr) != 2 or hdr[0] != "CERTS_V1":
        raise ValueError(f"bad CERTS_V1 header: {lines[0]!r}")
    total = _parse_int_token(hdr[1], "CERTS_V1 count")
    if total <= 0:
        raise ValueError(f"CERTS_V1 count must be positive, got {total}")

    idx = 1
    nlines = len(lines)
    certs: list[dict] = []
    for k in range(total):
        if idx >= nlines:
            raise ValueError(f"unexpected EOF before CERT {k}")
        parts = lines[idx].split(" ")
        if len(parts) != 6 or parts[0] != "CERT":
            raise ValueError(f"bad CERT header at index {k} line {idx + 1}")
        group, name = parts[1], parts[2]
        if not group or not name:
            raise ValueError(f"empty group/name at CERT {k}")
        ncols = _parse_int_token(parts[3], f"CERT {k} ncols")
        nrows = _parse_int_token(parts[4], f"CERT {k} nrows")
        row_den = _parse_int_token(parts[5], f"CERT {k} row_den")
        if ncols < 1 or nrows < 1 or row_den < 1:
            raise ValueError(f"invalid dimensions or row_den at CERT {k}")
        idx += 1

        if idx >= nlines:
            raise ValueError(f"unexpected EOF before COLS at CERT {k}")
        cparts = lines[idx].split(" ")
        if len(cparts) != 1 + ncols or cparts[0] != "COLS":
            raise ValueError(f"bad COLS line at CERT {k} line {idx + 1}")
        cols = cparts[1:]
        if cols[0] != "H":
            raise ValueError(f"column 0 must be H at CERT {k}, got {cols[0]!r}")
        if any(not c for c in cols) or len(set(cols)) != ncols:
            raise ValueError(f"duplicate or empty column name at CERT {k}")
        idx += 1

        if idx >= nlines:
            raise ValueError(f"unexpected EOF before W at CERT {k}")
        wparts = lines[idx].split(" ")
        if len(wparts) != 1 + nrows or wparts[0] != "W":
            raise ValueError(f"bad W line at CERT {k} line {idx + 1}")
        w = [_parse_int_token(tok, f"CERT {k} W[{i}]") for i, tok in enumerate(wparts[1:])]
        idx += 1

        strict: list[int] = []
        rows: list[list[int]] = []
        for i in range(nrows):
            if idx >= nlines:
                raise ValueError(f"unexpected EOF at CERT {k} row {i}")
            rparts = lines[idx].split(" ")
            if len(rparts) != 2 + ncols or rparts[0] != "R":
                raise ValueError(f"bad R line at CERT {k} row {i} line {idx + 1}")
            st = _parse_int_token(rparts[1], f"CERT {k} row {i} strict")
            if st not in (0, 1):
                raise ValueError(f"invalid strict flag {st} at CERT {k} row {i}")
            row_vals = [
                _parse_int_token(tok, f"CERT {k} row {i} col {j}")
                for j, tok in enumerate(rparts[2:])
            ]
            strict.append(st)
            rows.append(row_vals)
            idx += 1

        certs.append({
            "group": group,
            "name": name,
            "row_den": row_den,
            "cols": cols,
            "w": w,
            "strict": strict,
            "rows": rows,
        })

    if idx != nlines:
        raise ValueError(f"trailing unexpected lines after {total} certs at line {idx + 1}")
    return certs


def emit_certs_v1(certs, path) -> None:
    """Write a canonical CERTS_V1 file byte-compatible with load_certs() in verify_115_137.cpp."""
    cert_list = list(certs)
    if not cert_list:
        raise ValueError("certs must be non-empty")

    out_lines: list[str] = [f"CERTS_V1 {len(cert_list)}"]
    for k, cert in enumerate(cert_list):
        if not isinstance(cert, dict):
            raise TypeError(f"certs[{k}]: expected dict")
        group = str(cert.get("group", "exact_lp"))
        name = str(cert.get("name", f"cert_{k}"))
        row_den = _require_strict_int(cert.get("row_den", 1), f"certs[{k}].row_den")
        if not group or any(ch.isspace() for ch in group):
            raise ValueError(f"certs[{k}].group must be non-empty without whitespace")
        if not name or any(ch.isspace() for ch in name):
            raise ValueError(f"certs[{k}].name must be non-empty without whitespace")
        if row_den < 1:
            raise ValueError(f"certs[{k}].row_den must be >= 1")

        cols = cert["cols"]
        w = cert["w"]
        strict = cert["strict"]
        rows = cert["rows"]
        ncols = len(cols)
        nrows = len(rows)
        if ncols < 1 or nrows < 1 or len(w) != nrows or len(strict) != nrows:
            raise ValueError(f"certs[{k}]: malformed dimensions")
        if cols[0] != "H":
            raise ValueError(f"certs[{k}]: column 0 must be H")
        if any(not isinstance(c, str) or not c or any(ch.isspace() for ch in c) for c in cols):
            raise ValueError(f"certs[{k}]: invalid column name")
        if len(set(cols)) != ncols:
            raise ValueError(f"certs[{k}]: duplicate column name")

        w_strs = [str(_require_strict_int(wi, f"certs[{k}].w[{i}]")) for i, wi in enumerate(w)]
        out_lines.append(f"CERT {group} {name} {ncols} {nrows} {row_den}")
        out_lines.append("COLS " + " ".join(cols))
        out_lines.append("W " + " ".join(w_strs))
        for i in range(nrows):
            st = _require_strict_int(strict[i], f"certs[{k}].strict[{i}]")
            if st not in (0, 1):
                raise ValueError(f"certs[{k}].strict[{i}] must be 0 or 1")
            row = rows[i]
            if len(row) != ncols:
                raise ValueError(f"certs[{k}].rows[{i}] width mismatch")
            r_strs = [
                str(_require_strict_int(val, f"certs[{k}].rows[{i}][{j}]"))
                for j, val in enumerate(row)
            ]
            out_lines.append(f"R {st} " + " ".join(r_strs))

    Path(path).write_text("\n".join(out_lines) + "\n", encoding="utf-8")
