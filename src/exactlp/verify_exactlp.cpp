// Copyright (c) 2026 Keven Crick
// SPDX-License-Identifier: Apache-2.0
//
// Freestanding C++20 exact __int128 CERTS_V1 cross-checker for exact_lp.py.
// Zero external dependencies, zero floats, overflow-guarded __int128 arithmetic.
//
// Usage:
//   verify_exactlp <anchor_dat> <roundtrip_dat> <solver_certs_dat> <nc_dir>
//
// Verifies:
//   1. All 2,846 anchor CERTS_V1 certificates + exact 20-group completeness.
//   2. All 2,846 round-trip certificates + exact byte-for-byte identity with anchor.
//   3. All solver-generated Farkas certificates (both standard CERTS_V1 check and
//      free-variable col_sum[j] == 0 for j >= 1).
//   4. Fail-closed rejection of all C++ in-memory & CERTS_V1 file negative controls.

#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <vector>

using i64 = int64_t;
using i128 = __int128;

struct FarkasCert {
    std::string group;
    std::string name;
    int ncols = 0;
    int nrows = 0;
    i64 row_den = 1;
    std::vector<std::string> cols;
    std::vector<i64> w;
    std::vector<int> strict;
    std::vector<std::vector<i64>> rows;
};

static bool parse_i64_strict(const std::string& tok, i64& out) {
    if (tok.empty()) return false;
    size_t pos = 0;
    bool neg = false;
    if (tok[0] == '-') {
        neg = true;
        pos = 1;
    }
    if (pos >= tok.size()) return false;
    i128 acc = 0;
    const i128 max_pos = std::numeric_limits<i64>::max();
    const i128 max_neg = -(i128)std::numeric_limits<i64>::min();
    for (; pos < tok.size(); ++pos) {
        char ch = tok[pos];
        if (ch < '0' || ch > '9') return false;
        acc = acc * 10 + (ch - '0');
        if (!neg && acc > max_pos) return false;
        if (neg && acc > max_neg) return false;
    }
    out = neg ? (i64)(-acc) : (i64)acc;
    return true;
}

static std::vector<std::string> split_single_space(const std::string& line) {
    std::vector<std::string> out;
    size_t start = 0;
    while (true) {
        size_t p = line.find(' ', start);
        if (p == std::string::npos) {
            out.push_back(line.substr(start));
            break;
        }
        out.push_back(line.substr(start, p - start));
        start = p + 1;
    }
    return out;
}

static bool verify_farkas_cert(const FarkasCert& c, bool require_free_zero, std::string& err) {
    if (c.ncols < 1 || c.nrows < 1 || c.row_den < 1 ||
        (int)c.cols.size() != c.ncols ||
        (int)c.w.size() != c.nrows ||
        (int)c.rows.size() != c.nrows ||
        (int)c.strict.size() != c.nrows) {
        err = "malformed dimensions";
        return false;
    }
    if (c.cols.empty() || c.cols[0] != "H") {
        err = "column 0 must be H";
        return false;
    }
    std::set<std::string> seen_cols;
    for (int j = 0; j < c.ncols; ++j) {
        if (c.cols[j].empty()) {
            err = "empty column name";
            return false;
        }
        if (!seen_cols.insert(c.cols[j]).second) {
            err = "duplicate column name " + c.cols[j];
            return false;
        }
    }

    std::vector<i128> col_sum(c.ncols, 0);
    i128 z_sum = 0;
    const i128 LIMIT = (i128)1 << 110;
    for (int i = 0; i < c.nrows; ++i) {
        if (c.w[i] < 0) {
            err = "negative weight w[" + std::to_string(i) + "]";
            return false;
        }
        if (c.strict[i] != 0 && c.strict[i] != 1) {
            err = "invalid strict flag";
            return false;
        }
        if ((int)c.rows[i].size() != c.ncols) {
            err = "row width mismatch";
            return false;
        }
        if (c.w[i] == 0) continue;
        i128 wi = (i128)c.w[i];
        z_sum += wi * (i128)c.strict[i];
        if (z_sum > LIMIT || z_sum < -LIMIT) {
            err = "i128 overflow guard triggered on z_sum";
            return false;
        }
        for (int j = 0; j < c.ncols; ++j) {
            i128 prod = wi * (i128)c.rows[i][j];
            col_sum[j] += prod;
            if (col_sum[j] > LIMIT || col_sum[j] < -LIMIT) {
                err = "i128 overflow guard triggered";
                return false;
            }
        }
    }

    for (int j = 0; j < c.ncols; ++j) {
        if (col_sum[j] < 0) {
            err = "negative combined column " + c.cols[j];
            return false;
        }
        if (require_free_zero && j >= 1 && col_sum[j] != 0) {
            err = "nonzero free-variable combined column " + c.cols[j];
            return false;
        }
    }
    if (!(col_sum[0] > 0 || z_sum > 0)) {
        err = "no strict contradiction (H_sum == 0 and Z_sum == 0)";
        return false;
    }
    return true;
}

static bool load_certs_strict(const std::string& path, std::vector<FarkasCert>& out, std::string& err) {
    std::ifstream in(path);
    if (!in) {
        err = "cannot open " + path;
        return false;
    }
    std::vector<std::string> lines;
    std::string line;
    while (std::getline(in, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        lines.push_back(std::move(line));
    }
    if (lines.empty()) {
        err = "empty CERTS_V1 file";
        return false;
    }

    auto hdr = split_single_space(lines[0]);
    i64 total_i64 = 0;
    if (hdr.size() != 2 || hdr[0] != "CERTS_V1" || !parse_i64_strict(hdr[1], total_i64) ||
        total_i64 <= 0 || total_i64 > 10000000) {
        err = "bad header";
        return false;
    }
    int total = (int)total_i64;
    out.clear();
    out.reserve(total);

    size_t idx = 1;
    for (int k = 0; k < total; ++k) {
        if (idx >= lines.size()) {
            err = "unexpected EOF before CERT " + std::to_string(k);
            return false;
        }
        auto parts = split_single_space(lines[idx++]);
        i64 ncols64 = 0, nrows64 = 0, rden64 = 0;
        if (parts.size() != 6 || parts[0] != "CERT" || parts[1].empty() || parts[2].empty() ||
            !parse_i64_strict(parts[3], ncols64) || !parse_i64_strict(parts[4], nrows64) ||
            !parse_i64_strict(parts[5], rden64) ||
            ncols64 < 1 || ncols64 > 100000 || nrows64 < 1 || nrows64 > 100000 || rden64 < 1) {
            err = "bad CERT header at " + std::to_string(k);
            return false;
        }
        FarkasCert c;
        c.group = parts[1];
        c.name = parts[2];
        c.ncols = (int)ncols64;
        c.nrows = (int)nrows64;
        c.row_den = rden64;

        if (idx >= lines.size()) { err = "unexpected EOF before COLS"; return false; }
        auto cparts = split_single_space(lines[idx++]);
        if ((int)cparts.size() != 1 + c.ncols || cparts[0] != "COLS") {
            err = "bad COLS line at " + std::to_string(k);
            return false;
        }
        c.cols.resize(c.ncols);
        std::set<std::string> seen;
        for (int j = 0; j < c.ncols; ++j) {
            if (cparts[1 + j].empty() || !seen.insert(cparts[1 + j]).second) {
                err = "duplicate or empty column name at " + std::to_string(k);
                return false;
            }
            c.cols[j] = cparts[1 + j];
        }
        if (c.cols[0] != "H") {
            err = "column 0 must be H";
            return false;
        }

        if (idx >= lines.size()) { err = "unexpected EOF before W"; return false; }
        auto wparts = split_single_space(lines[idx++]);
        if ((int)wparts.size() != 1 + c.nrows || wparts[0] != "W") {
            err = "bad W line at " + std::to_string(k);
            return false;
        }
        c.w.resize(c.nrows);
        for (int i = 0; i < c.nrows; ++i) {
            if (!parse_i64_strict(wparts[1 + i], c.w[i])) {
                err = "bad W integer at " + std::to_string(k);
                return false;
            }
        }

        c.strict.resize(c.nrows);
        c.rows.resize(c.nrows, std::vector<i64>(c.ncols));
        for (int i = 0; i < c.nrows; ++i) {
            if (idx >= lines.size()) { err = "unexpected EOF at R"; return false; }
            auto rparts = split_single_space(lines[idx++]);
            i64 st64 = -1;
            if ((int)rparts.size() != 2 + c.ncols || rparts[0] != "R" ||
                !parse_i64_strict(rparts[1], st64) || (st64 != 0 && st64 != 1)) {
                err = "bad R line at " + std::to_string(k) + " row " + std::to_string(i);
                return false;
            }
            c.strict[i] = (int)st64;
            for (int j = 0; j < c.ncols; ++j) {
                if (!parse_i64_strict(rparts[2 + j], c.rows[i][j])) {
                    err = "bad R integer at " + std::to_string(k);
                    return false;
                }
            }
        }
        out.push_back(std::move(c));
    }

    if (idx != lines.size()) {
        err = "trailing unexpected lines";
        return false;
    }
    return (int)out.size() == total;
}

static bool files_byte_equal(const std::string& p1, const std::string& p2) {
    std::ifstream f1(p1, std::ios::binary);
    std::ifstream f2(p2, std::ios::binary);
    if (!f1 || !f2) return false;
    std::istreambuf_iterator<char> i1(f1), i2(f2), end;
    while (i1 != end && i2 != end) {
        if (*i1 != *i2) return false;
        ++i1;
        ++i2;
    }
    return i1 == end && i2 == end;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Usage: verify_exactlp <anchor_dat> <roundtrip_dat> <solver_certs_dat> <nc_dir>\n";
        return 2;
    }
    const std::string anchor_path = argv[1];
    const std::string rt_path = argv[2];
    const std::string solver_path = argv[3];
    const std::string nc_dir = argv[4];

    // 1. Anchor check: all 2,846 certificates + 20-group completeness
    std::vector<FarkasCert> anchor_certs;
    std::string err;
    if (!load_certs_strict(anchor_path, anchor_certs, err)) {
        std::cerr << "FAIL load anchor_dat: " << err << "\n";
        return 10;
    }
    std::map<std::string, int> grp_counts;
    for (const auto& c : anchor_certs) {
        if (!verify_farkas_cert(c, false, err)) {
            std::cerr << "FAIL anchor cert " << c.group << "/" << c.name << ": " << err << "\n";
            return 11;
        }
        grp_counts[c.group]++;
    }
    const std::map<std::string, int> expected_groups = {
        {"cross_pre", 520}, {"gpos", 6}, {"middle", 31}, {"min", 14},
        {"no14", 72}, {"noG4I4", 390}, {"oIhi_I1_G4", 18}, {"oIhi_I1_S9", 16},
        {"oIhi_I1_prune", 34}, {"oIhi_I1_rpr", 2}, {"offset", 12}, {"orientG", 12},
        {"orientI_I1", 12}, {"orientI_bnd", 12}, {"prune", 14}, {"prune0", 3},
        {"S9_aux1", 624}, {"S9_aux2", 624}, {"S9_core", 416}, {"strongF", 14}
    };
    if (grp_counts != expected_groups || (int)anchor_certs.size() != 2846) {
        std::cerr << "FAIL anchor group completeness mismatch: got " << anchor_certs.size() << "\n";
        return 12;
    }

    // 2. Round-trip check: load, verify, and confirm byte-for-byte identity
    std::vector<FarkasCert> rt_certs;
    if (!load_certs_strict(rt_path, rt_certs, err)) {
        std::cerr << "FAIL load roundtrip_dat: " << err << "\n";
        return 13;
    }
    if (rt_certs.size() != anchor_certs.size()) {
        std::cerr << "FAIL roundtrip cert count mismatch\n";
        return 14;
    }
    for (const auto& c : rt_certs) {
        if (!verify_farkas_cert(c, false, err)) {
            std::cerr << "FAIL roundtrip cert " << c.group << "/" << c.name << ": " << err << "\n";
            return 15;
        }
    }
    bool rt_byte_equal = files_byte_equal(anchor_path, rt_path);
    if (!rt_byte_equal) {
        std::cerr << "FAIL roundtrip file not byte-identical to anchor\n";
        return 16;
    }

    // 3. Solver-generated Farkas certificates check (free-variable col_sum[j] == 0 for j >= 1)
    std::vector<FarkasCert> solver_certs;
    if (!load_certs_strict(solver_path, solver_certs, err)) {
        std::cerr << "FAIL load solver_certs_dat: " << err << "\n";
        return 17;
    }
    if (solver_certs.empty()) {
        std::cerr << "FAIL solver_certs_dat is empty\n";
        return 18;
    }
    for (const auto& c : solver_certs) {
        if (!verify_farkas_cert(c, true, err)) {
            std::cerr << "FAIL solver cert " << c.group << "/" << c.name << ": " << err << "\n";
            return 19;
        }
    }

    // 4. Genuine fail-closed negative controls in C++ (in-memory + file parser)
    int nc_rejected = 0;
    auto expect_rejected = [&](const char* id, bool rejected) {
        if (!rejected) {
            std::cerr << "FAIL C++ negative control NOT rejected: " << id << "\n";
            std::exit(20);
        }
        nc_rejected++;
    };

    // C_NC01: Flip one active weight sign
    {
        FarkasCert bad = anchor_certs[0];
        for (int i = 0; i < bad.nrows; ++i) {
            if (bad.w[i] > 0) { bad.w[i] = -bad.w[i]; break; }
        }
        std::string e;
        expect_rejected("C_NC01_flip_weight_sign", !verify_farkas_cert(bad, false, e));
    }
    // C_NC02: Zero one needed active row weight
    {
        FarkasCert bad = anchor_certs[0];
        for (int i = 0; i < bad.nrows; ++i) {
            if (bad.w[i] > 0) { bad.w[i] = 0; break; }
        }
        std::string e;
        expect_rejected("C_NC02_zero_needed_row", !verify_farkas_cert(bad, false, e));
    }
    // C_NC03: Clear strict flag on pure-strict anchor cert (H_sum == 0, Z_sum becomes 0)
    {
        FarkasCert bad = anchor_certs[0];
        for (int i = 0; i < bad.nrows; ++i) bad.strict[i] = 0;
        std::string e;
        expect_rejected("C_NC03_clear_strict_flag", !verify_farkas_cert(bad, false, e));
    }
    // C_NC04: Invalid strict flag (strict = 2)
    {
        FarkasCert bad = anchor_certs[1];
        bad.strict[0] = 2;
        std::string e;
        expect_rejected("C_NC04_invalid_strict_flag", !verify_farkas_cert(bad, false, e));
    }
    // C_NC05: Forged cert claiming INFEASIBLE on a feasible system (2x + 3y >= 5, -x + 4y > 1, -x - y >= -4)
    {
        FarkasCert bad;
        bad.group = "nc"; bad.name = "forged_feasible"; bad.ncols = 3; bad.nrows = 3; bad.row_den = 1;
        bad.cols = {"H", "x", "y"};
        bad.w = {1, 1, 1};
        bad.strict = {0, 1, 0};
        bad.rows = {{5, -2, -3}, {1, 1, -4}, {-4, 1, 1}};
        std::string e;
        expect_rejected("C_NC05_forged_feasible_cert", !verify_farkas_cert(bad, false, e));
    }
    // C_NC06: Corrupt one active row coefficient so col_sum < 0
    {
        FarkasCert bad = anchor_certs[0];
        for (int i = 0; i < bad.nrows; ++i) {
            if (bad.w[i] > 0) { bad.rows[i][0] -= 1; break; }
        }
        std::string e;
        expect_rejected("C_NC06_corrupt_coeff", !verify_farkas_cert(bad, false, e));
    }
    // C_NC07: Truncated row in-memory AND in file
    {
        FarkasCert bad = anchor_certs[0];
        bad.rows[0].pop_back();
        std::string e1, e2;
        std::vector<FarkasCert> tmp;
        bool mem_rej = !verify_farkas_cert(bad, false, e1);
        bool file_rej = !load_certs_strict(nc_dir + "/nc_truncated_row.dat", tmp, e2);
        expect_rejected("C_NC07_truncated_row", mem_rej && file_rej);
    }
    // C_NC08: Duplicate column name in-memory AND in file
    {
        FarkasCert bad;
        bad.group = "nc"; bad.name = "dup_col"; bad.ncols = 3; bad.nrows = 2; bad.row_den = 1;
        bad.cols = {"H", "x", "x"};
        bad.w = {1, 1};
        bad.strict = {1, 1};
        bad.rows = {{0, -1, 0}, {0, 1, 0}};
        std::string e1, e2;
        std::vector<FarkasCert> tmp;
        bool mem_rej = !verify_farkas_cert(bad, false, e1);
        bool file_rej = !load_certs_strict(nc_dir + "/nc_duplicate_col.dat", tmp, e2);
        expect_rejected("C_NC08_duplicate_col", mem_rej && file_rej);
    }
    // C_NC09: Wrong column 0 (not H)
    {
        FarkasCert bad = anchor_certs[0];
        bad.cols[0] = "C";
        std::string e;
        expect_rejected("C_NC09_col0_not_H", !verify_farkas_cert(bad, false, e));
    }
    // C_NC10: Tight non-strict equality boundary (x >= 7, x <= 7 -> H_sum == 0, Z_sum == 0)
    {
        FarkasCert bad;
        bad.group = "nc"; bad.name = "eq_boundary"; bad.ncols = 2; bad.nrows = 2; bad.row_den = 1;
        bad.cols = {"H", "x"};
        bad.w = {1, 1};
        bad.strict = {0, 0};
        bad.rows = {{7, -1}, {-7, 1}};
        std::string e;
        expect_rejected("C_NC10_nonstrict_eq_boundary", !verify_farkas_cert(bad, false, e));
    }
    // C_NC11: Truncated cert count file (claims 2 certs, has 1)
    {
        std::vector<FarkasCert> tmp;
        std::string e;
        expect_rejected("C_NC11_truncated_cert_count", !load_certs_strict(nc_dir + "/nc_truncated_count.dat", tmp, e));
    }
    // C_NC12: Bad header / bad row_den <= 0 files
    {
        std::vector<FarkasCert> tmp1, tmp2;
        std::string e1, e2;
        bool r1 = !load_certs_strict(nc_dir + "/nc_bad_header.dat", tmp1, e1);
        bool r2 = !load_certs_strict(nc_dir + "/nc_bad_row_den.dat", tmp2, e2);
        expect_rejected("C_NC12_bad_header_and_row_den", r1 && r2);
    }

    std::cout << "{\n"
              << "  \"anchor_certs_verified\": " << anchor_certs.size() << ",\n"
              << "  \"anchor_groups\": " << grp_counts.size() << ",\n"
              << "  \"roundtrip_certs_verified\": " << rt_certs.size() << ",\n"
              << "  \"roundtrip_byte_equal\": " << (rt_byte_equal ? "true" : "false") << ",\n"
              << "  \"solver_certs_verified\": " << solver_certs.size() << ",\n"
              << "  \"cpp_negative_controls_rejected\": " << nc_rejected << ",\n"
              << "  \"verdict\": \"PASS\"\n"
              << "}\n";
    return 0;
}
