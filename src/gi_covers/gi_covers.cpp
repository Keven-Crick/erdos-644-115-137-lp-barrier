// Copyright (c) 2026 Keven Crick
// SPDX-License-Identifier: Apache-2.0
//
// Freestanding C++20 exhaustive cover enumerator, forcing-law verifier, and A-B
// segment barrier filter (Erdős #644, r = 7):
//   - Region-partition & trace identities + forcing rows (F1)-(F2) + Reply-Coincidence Law
//   - T5/2 (B,C,E,G,I; 2 blocks): exhaustive death proof + structural cut-cost agreement
//   - T6/1 (B,C,E,G,I,F; 1 block): exhaustive emptiness-branch & F-subregion analysis
//   - T4/3 ({B,C,G,I}, {B,E,G,I}, {C,E,G,I}; 3 blocks): exhaustive Galois-closed enumeration
//   - Forced good triple (B,G,I; 4 blocks): exhaustive 166-antichain S_4 enumeration + margin vs Q & 2Q/3
//   - A-B exact rational segment filter at A (5/6), B (115/137), and reduced mixes
//     (1115/1337, 215/257, 47/56, 5755/6856) across EVERY enumerated cover & emptiness branch
//   - Positive controls: Strengthened Charge (B,C,E,G,W), Pivot (B,E,A,W), Lemma Star (C01/C02)
//   - 18 genuine fail-closed negative controls
// Zero external dependencies; exact integer / __int128 rational arithmetic (zero floats).

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using i64 = std::int64_t;
using u8 = std::uint8_t;
using u16 = std::uint16_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i128 = __int128_t;

static constexpr int MAX_LIVE = 16;
using CoverVec = std::array<u8, MAX_LIVE>;

// ============================================================================
// Section 1: Exact __int128 Rational Arithmetic (zero floats, overflow-checked)
// ============================================================================

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static i128 i128_lcm(i128 a, i128 b) {
    if (a == 0 || b == 0) return 1;
    return (i128_abs(a) / i128_gcd(a, b)) * i128_abs(b);
}

static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static void check_i128_bound(i128 x, const char* where) {
    constexpr i128 LIM = (static_cast<i128>(1) << 110);
    if (x > LIM || x < -LIM) {
        std::cerr << "FATAL: i128 overflow guard triggered at " << where << "\n";
        std::exit(90);
    }
}

struct Rat {
    i128 num = 0;
    i128 den = 1;

    Rat() = default;
    Rat(i64 n) : num(n), den(1) {}
    Rat(i128 n, i128 d) : num(n), den(d) { norm(); }

    void norm() {
        if (den == 0) {
            std::cerr << "FATAL: Rat zero denominator\n";
            std::exit(91);
        }
        if (den < 0) {
            num = -num;
            den = -den;
        }
        if (num == 0) {
            den = 1;
            return;
        }
        i128 g = i128_gcd(num, den);
        num /= g;
        den /= g;
        check_i128_bound(num, "Rat::num");
        check_i128_bound(den, "Rat::den");
    }

    Rat operator-() const { return Rat(-num, den); }
    Rat operator+(const Rat& o) const {
        i128 g = i128_gcd(den, o.den);
        i128 d1 = den / g, d2 = o.den / g;
        return Rat(num * d2 + o.num * d1, d1 * o.den);
    }
    Rat operator-(const Rat& o) const { return *this + (-o); }
    Rat operator*(const Rat& o) const {
        i128 g1 = i128_gcd(num, o.den);
        i128 g2 = i128_gcd(o.num, den);
        return Rat((num / g1) * (o.num / g2), (den / g2) * (o.den / g1));
    }
    Rat operator/(const Rat& o) const {
        if (o.num == 0) {
            std::cerr << "FATAL: Rat divide by zero\n";
            std::exit(92);
        }
        return (*this) * Rat(o.den, o.num);
    }
    bool operator==(const Rat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Rat& o) const { return !(*this == o); }
    bool operator<(const Rat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const Rat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const Rat& o) const { return num * o.den > o.num * den; }
    bool operator>=(const Rat& o) const { return num * o.den >= o.num * den; }

    std::string str() const {
        if (den == 1) return i128_to_str(num);
        return i128_to_str(num) + "/" + i128_to_str(den);
    }
};

// ============================================================================
// Section 2: Exact Cover Verifier (semantics identical to verify_115_137.cpp)
// ============================================================================

static inline bool bit(u32 x, int i) { return ((x >> i) & 1u) != 0u; }

struct CoverSpec {
    std::string name;
    int n_edges = 0;
    int n_blocks = 0;
    std::vector<u32> valid_types;
    std::map<u32, std::vector<u32>> options;
};

struct CoverResult {
    std::string name;
    u64 pairs_checked = 0;
    u64 assignments_checked = 0;
    u64 uncovered = 0;
    u32 first_bad_t1 = 0;
    u32 first_bad_t2 = 0;
};

static CoverResult check_cover(const CoverSpec& spec) {
    CoverResult r;
    r.name = spec.name;
    const u32 full = (1u << spec.n_edges) - 1u;
    for (size_t i = 0; i < spec.valid_types.size(); ++i) {
        u32 t1 = spec.valid_types[i];
        const auto& opt1 = spec.options.at(t1);
        for (size_t j = i; j < spec.valid_types.size(); ++j) {
            u32 t2 = spec.valid_types[j];
            if ((t1 | t2) != full) continue;
            r.pairs_checked++;
            const auto& opt2 = spec.options.at(t2);
            for (u32 m1 : opt1) {
                for (u32 m2 : opt2) {
                    r.assignments_checked++;
                    if ((m1 & m2) == 0u) {
                        if (r.uncovered == 0) {
                            r.first_bad_t1 = t1;
                            r.first_bad_t2 = t2;
                        }
                        r.uncovered++;
                    }
                }
            }
        }
    }
    return r;
}

static u32 bmask(std::initializer_list<int> bs) {
    u32 m = 0;
    for (int b : bs) m |= (1u << (b - 1));
    return m;
}
// ============================================================================
// Section 3: Antichain Algebra (b = 1, 2, 3, and 4) with Zero-Alloc Lookup Tables
// ============================================================================

struct AntichainTable {
    int n_blocks = 0;
    int n_ac = 0;
    std::vector<u16> ac_mask;
    std::vector<int> mask_to_id;
    std::vector<int> tr_table;
    std::vector<std::array<u64, 3>> compat_bits;
    std::vector<std::vector<int>> perm_ac;
    std::vector<int> orbit_reps;

    // Precomputed flat tables for zero-alloc fast verification & lower bounds
    std::vector<u8> fixed_mask_tab;
    std::vector<u8> min_pop_tab;
    std::vector<u8> opt_count_tab;
    std::vector<std::array<u8, 8>> opts_tab; // max antichain size on b<=4 is C(4,2)=6 <= 8

    bool is_compat(int i, int j) const {
        return ((compat_bits[i][j >> 6] >> (j & 63)) & 1ULL) != 0ULL;
    }

    int tr_of_mask(u16 fam) const {
        if (n_blocks <= 3) return tr_table[fam];
        const int full_m = (1 << n_blocks) - 1;
        u16 hs = 0;
        for (int t = 1; t <= full_m; ++t) {
            bool hits_all = true;
            for (int m = 1; m <= full_m; ++m) {
                if (((fam >> m) & 1u) && ((t & m) == 0)) {
                    hits_all = false;
                    break;
                }
            }
            if (hits_all) hs = static_cast<u16>(hs | (1u << t));
        }
        u16 min_hs = 0;
        for (int t = 1; t <= full_m; ++t) {
            if (!((hs >> t) & 1u)) continue;
            bool has_sub = false;
            for (int s = 1; s < t; ++s) {
                if (((hs >> s) & 1u) && ((s & t) == s)) { has_sub = true; break; }
            }
            if (!has_sub) min_hs = static_cast<u16>(min_hs | (1u << t));
        }
        return mask_to_id[min_hs];
    }

    void init(int b) {
        n_blocks = b;
        const int full_m = (1 << b) - 1;
        const int max_fam = 1 << (full_m + 1);
        mask_to_id.assign(max_fam, -1);
        ac_mask.clear();

        for (int fam = 2; fam < max_fam; fam += 2) {
            bool is_ac = true;
            for (int m1 = 1; m1 <= full_m && is_ac; ++m1) {
                if (!((fam >> m1) & 1)) continue;
                for (int m2 = 1; m2 <= full_m; ++m2) {
                    if (m1 == m2 || !((fam >> m2) & 1)) continue;
                    if ((m1 & m2) == m1) { is_ac = false; break; }
                }
            }
            if (is_ac) {
                int id = static_cast<int>(ac_mask.size());
                ac_mask.push_back(static_cast<u16>(fam));
                mask_to_id[fam] = id;
            }
        }
        n_ac = static_cast<int>(ac_mask.size());
        if (n_ac > 192) {
            std::cerr << "FATAL: n_ac exceeds 192 bitset width: " << n_ac << "\n";
            std::exit(93);
        }

        fixed_mask_tab.resize(n_ac);
        min_pop_tab.resize(n_ac);
        opt_count_tab.resize(n_ac);
        opts_tab.resize(n_ac);
        for (int i = 0; i < n_ac; ++i) {
            int inter = full_m;
            int mpop = b;
            u8 cnt = 0;
            std::array<u8, 8> arr{};
            for (int m = 1; m <= full_m; ++m) {
                if ((ac_mask[i] >> m) & 1u) {
                    inter &= m;
                    int pc = __builtin_popcount(static_cast<unsigned>(m));
                    if (pc < mpop) mpop = pc;
                    if (cnt >= 8) { std::cerr << "FATAL: antichain size > 8\n"; std::exit(93); }
                    arr[cnt++] = static_cast<u8>(m);
                }
            }
            fixed_mask_tab[i] = static_cast<u8>(inter);
            min_pop_tab[i] = static_cast<u8>(mpop);
            opt_count_tab[i] = cnt;
            opts_tab[i] = arr;
        }

        if (b <= 3) {
            tr_table.assign(max_fam, -1);
            for (int fam = 2; fam < max_fam; fam += 2) {
                u16 hs = 0;
                for (int t = 1; t <= full_m; ++t) {
                    bool hits_all = true;
                    for (int m = 1; m <= full_m; ++m) {
                        if (((fam >> m) & 1) && ((t & m) == 0)) {
                            hits_all = false;
                            break;
                        }
                    }
                    if (hits_all) hs = static_cast<u16>(hs | (1u << t));
                }
                u16 min_hs = 0;
                for (int t = 1; t <= full_m; ++t) {
                    if (!((hs >> t) & 1u)) continue;
                    bool has_sub = false;
                    for (int s = 1; s < t; ++s) {
                        if (((hs >> s) & 1u) && ((s & t) == s)) { has_sub = true; break; }
                    }
                    if (!has_sub) min_hs = static_cast<u16>(min_hs | (1u << t));
                }
                tr_table[fam] = mask_to_id[min_hs];
                if (tr_table[fam] < 0) { std::cerr << "FATAL: Tr failed\n"; std::exit(93); }
            }
        } else {
            tr_table.assign(n_ac, -1);
            for (int i = 0; i < n_ac; ++i) {
                tr_table[i] = tr_of_mask(ac_mask[i]);
                if (tr_table[i] < 0) { std::cerr << "FATAL: Tr(b=4) failed\n"; std::exit(93); }
            }
        }

        compat_bits.assign(n_ac, {0ULL, 0ULL, 0ULL});
        for (int i = 0; i < n_ac; ++i) {
            for (int j = 0; j < n_ac; ++j) {
                bool ok = true;
                for (u8 a = 0; a < opt_count_tab[i] && ok; ++a) {
                    for (u8 c = 0; c < opt_count_tab[j]; ++c) {
                        if ((opts_tab[i][a] & opts_tab[j][c]) == 0) { ok = false; break; }
                    }
                }
                if (ok) compat_bits[i][j >> 6] |= (1ULL << (j & 63));
            }
        }

        std::vector<int> p(b);
        std::iota(p.begin(), p.end(), 0);
        perm_ac.clear();
        do {
            std::vector<int> map_ac(n_ac, -1);
            for (int i = 0; i < n_ac; ++i) {
                u16 nm = 0;
                for (u8 a = 0; a < opt_count_tab[i]; ++a) {
                    int m = opts_tab[i][a];
                    int pm = 0;
                    for (int k = 0; k < b; ++k) {
                        if ((m >> k) & 1) pm |= (1 << p[k]);
                    }
                    nm = static_cast<u16>(nm | (1u << pm));
                }
                map_ac[i] = mask_to_id[nm];
            }
            perm_ac.push_back(std::move(map_ac));
        } while (std::next_permutation(p.begin(), p.end()));

        orbit_reps.clear();
        for (int i = 0; i < n_ac; ++i) {
            int mn = i;
            for (const auto& pa : perm_ac) mn = std::min(mn, pa[i]);
            if (mn == i) orbit_reps.push_back(i);
        }
    }

    bool dominates(int a, int b) const {
        for (u8 j = 0; j < opt_count_tab[b]; ++j) {
            u8 t = opts_tab[b][j];
            bool found = false;
            for (u8 i = 0; i < opt_count_tab[a]; ++i) {
                u8 s = opts_tab[a][i];
                if ((s & t) == s) { found = true; break; }
            }
            if (!found) return false;
        }
        return true;
    }

    std::vector<u32> options_of(int id) const {
        std::vector<u32> res;
        res.reserve(opt_count_tab[id]);
        for (u8 i = 0; i < opt_count_tab[id]; ++i) res.push_back(opts_tab[id][i]);
        return res;
    }

    int fixed_blocks_mask(int id) const { return fixed_mask_tab[id]; }
    bool is_split(int id) const { return opt_count_tab[id] > 1; }
};

// ============================================================================
// Section 4: Exact Self-Certifying Simplex Min-Max-Load Evaluator
// ============================================================================

static Rat solve_minmax_load_simplex(int n_blocks,
                                     const std::vector<Rat>& fixed_load,
                                     const std::vector<std::pair<std::vector<u32>, Rat>>& split_pools) {
    if (split_pools.empty()) {
        Rat best = fixed_load[0];
        for (int b = 1; b < n_blocks; ++b)
            if (fixed_load[b] > best) best = fixed_load[b];
        return best;
    }
    if (n_blocks == 2) {
        Rat sum_s(0);
        bool all_binary = true;
        for (const auto& [opts, sz] : split_pools) {
            if (opts.size() == 2 && opts[0] == 1u && opts[1] == 2u) {
                sum_s = sum_s + sz;
            } else {
                all_binary = false;
            }
        }
        if (all_binary) {
            Rat half_sum = (fixed_load[0] + fixed_load[1] + sum_s) / Rat(2);
            Rat ans = fixed_load[0];
            if (fixed_load[1] > ans) ans = fixed_load[1];
            if (half_sum > ans) ans = half_sum;
            return ans;
        }
    }

    const int K = static_cast<int>(split_pools.size());
    std::vector<Rat> L0 = fixed_load;
    int nv = 1;
    std::vector<int> pool_var_start(K), pool_var_cnt(K);
    for (int k = 0; k < K; ++k) {
        u32 o0 = split_pools[k].first[0];
        for (int b = 0; b < n_blocks; ++b) {
            if ((o0 >> b) & 1u) L0[b] = L0[b] + split_pools[k].second;
        }
        pool_var_start[k] = nv;
        pool_var_cnt[k] = static_cast<int>(split_pools[k].first.size()) - 1;
        nv += pool_var_cnt[k];
    }
    Rat T0 = L0[0];
    for (int b = 1; b < n_blocks; ++b)
        if (L0[b] > T0) T0 = L0[b];

    const int nc = n_blocks + K;
    const int tot_cols = nv + nc;
    const int RHS = tot_cols;

    std::vector<std::vector<Rat>> A_orig(nc, std::vector<Rat>(nv, Rat(0)));
    std::vector<Rat> b_orig(nc, Rat(0));

    for (int b = 0; b < n_blocks; ++b) {
        A_orig[b][0] = Rat(1);
        for (int k = 0; k < K; ++k) {
            u32 o0 = split_pools[k].first[0];
            int in0 = static_cast<int>((o0 >> b) & 1u);
            for (int j = 0; j < pool_var_cnt[k]; ++j) {
                u32 oj = split_pools[k].first[j + 1];
                int inj = static_cast<int>((oj >> b) & 1u);
                A_orig[b][pool_var_start[k] + j] = Rat(inj - in0);
            }
        }
        b_orig[b] = T0 - L0[b];
    }
    for (int k = 0; k < K; ++k) {
        int r = n_blocks + k;
        for (int j = 0; j < pool_var_cnt[k]; ++j) {
            A_orig[r][pool_var_start[k] + j] = Rat(1);
        }
        b_orig[r] = split_pools[k].second;
    }

    std::vector<std::vector<Rat>> tab(nc + 1, std::vector<Rat>(tot_cols + 1, Rat(0)));
    std::vector<int> basis(nc);
    for (int r = 0; r < nc; ++r) {
        for (int c = 0; c < nv; ++c) tab[r][c] = A_orig[r][c];
        tab[r][nv + r] = Rat(1);
        tab[r][RHS] = b_orig[r];
        basis[r] = nv + r;
    }
    tab[nc][0] = Rat(-1);

    bool converged = false;
    for (int iter = 0; iter < 2000; ++iter) {
        int enter = -1;
        for (int c = 0; c < tot_cols; ++c) {
            if (tab[nc][c] < Rat(0)) { enter = c; break; }
        }
        if (enter < 0) { converged = true; break; }
        int leave = -1;
        Rat best_ratio;
        for (int r = 0; r < nc; ++r) {
            if (tab[r][enter] > Rat(0)) {
                Rat ratio = tab[r][RHS] / tab[r][enter];
                if (leave < 0 || ratio < best_ratio ||
                    (ratio == best_ratio && basis[r] < basis[leave])) {
                    leave = r;
                    best_ratio = ratio;
                }
            }
        }
        if (leave < 0) { std::cerr << "FATAL: Simplex unbounded\n"; std::exit(94); }
        Rat piv = tab[leave][enter];
        for (int c = 0; c <= RHS; ++c) tab[leave][c] = tab[leave][c] / piv;
        for (int r = 0; r <= nc; ++r) {
            if (r == leave) continue;
            Rat f = tab[r][enter];
            if (f == Rat(0)) continue;
            for (int c = 0; c <= RHS; ++c) {
                tab[r][c] = tab[r][c] - f * tab[leave][c];
            }
        }
        basis[leave] = enter;
    }
    if (!converged) { std::cerr << "FATAL: Simplex did not converge\n"; std::exit(94); }

    std::vector<Rat> x_val(nv, Rat(0));
    for (int r = 0; r < nc; ++r) {
        if (basis[r] < nv) x_val[basis[r]] = tab[r][RHS];
    }
    Rat d_star = tab[nc][RHS];
    if (x_val[0] != d_star) { std::cerr << "FATAL: Simplex primal mismatch\n"; std::exit(95); }
    for (int c = 0; c < nv; ++c) {
        if (x_val[c] < Rat(0)) { std::cerr << "FATAL: Simplex x < 0\n"; std::exit(95); }
    }
    for (int r = 0; r < nc; ++r) {
        Rat lhs(0);
        for (int c = 0; c < nv; ++c) lhs = lhs + A_orig[r][c] * x_val[c];
        if (lhs > b_orig[r]) { std::cerr << "FATAL: Simplex primal infeasible\n"; std::exit(95); }
    }
    Rat dual_obj(0);
    for (int r = 0; r < nc; ++r) {
        Rat yr = tab[nc][nv + r];
        if (yr < Rat(0)) { std::cerr << "FATAL: Simplex dual y < 0\n"; std::exit(95); }
        dual_obj = dual_obj + yr * b_orig[r];
    }
    for (int c = 0; c < nv; ++c) {
        Rat lhs(0);
        for (int r = 0; r < nc; ++r) lhs = lhs + A_orig[r][c] * tab[nc][nv + r];
        Rat cc = (c == 0) ? Rat(1) : Rat(0);
        if (lhs < cc) { std::cerr << "FATAL: Simplex dual infeasible\n"; std::exit(95); }
    }
    if (dual_obj != d_star) { std::cerr << "FATAL: Simplex duality gap nonzero\n"; std::exit(95); }
    return T0 - d_star;
}
// ============================================================================
// Section 5: Zero-Alloc Exhaustive Galois-Closed Cover Enumerators (b=1,2,3,4)
// ============================================================================

struct HittingGraph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    std::vector<std::pair<int, int>> edges; // u < v
    bool has_self_loop = false;
};

static CoverVec canonicalize_cover(const AntichainTable& ac, int n, const CoverVec& val) {
    CoverVec best{};
    bool has_best = false;
    for (const auto& pa : ac.perm_ac) {
        CoverVec cand{};
        for (int i = 0; i < n; ++i) cand[i] = static_cast<u8>(pa[val[i]]);
        if (!has_best || cand < best) {
            best = cand;
            has_best = true;
        }
    }
    return best;
}

static bool is_galois_closed(const AntichainTable& ac, const HittingGraph& g, const CoverVec& val) {
    for (int v = 0; v < g.n; ++v) {
        u16 fam = 0;
        for (int u : g.adj[v]) fam = static_cast<u16>(fam | ac.ac_mask[val[u]]);
        if (fam == 0) return false;
        if (ac.tr_of_mask(fam) != static_cast<int>(val[v])) return false;
    }
    return true;
}

// Zero-alloc exact pair/option verifier (bit-identical semantics to check_cover on CoverSpec)
static CoverResult check_cover_fast(const HittingGraph& g, const AntichainTable& ac, const CoverVec& val) {
    CoverResult r;
    if (g.has_self_loop) {
        r.pairs_checked = 1;
        r.assignments_checked = 1;
        r.uncovered = 1;
        return r;
    }
    for (const auto& [u, v] : g.edges) {
        r.pairs_checked++;
        int a = val[u], b = val[v];
        u8 ca = ac.opt_count_tab[a], cb = ac.opt_count_tab[b];
        const auto& oa = ac.opts_tab[a];
        const auto& ob = ac.opts_tab[b];
        for (u8 i = 0; i < ca; ++i) {
            u8 m1 = oa[i];
            for (u8 j = 0; j < cb; ++j) {
                r.assignments_checked++;
                if ((m1 & ob[j]) == 0u) {
                    if (r.uncovered == 0) {
                        r.first_bad_t1 = static_cast<u32>(u);
                        r.first_bad_t2 = static_cast<u32>(v);
                    }
                    r.uncovered++;
                }
            }
        }
    }
    return r;
}

// Exhaustive b=2 enumerator via doubled-set C + connected components of G\C
static std::vector<CoverVec> enumerate_b2(const AntichainTable& ac, const HittingGraph& g) {
    if (g.has_self_loop) return {};
    if (g.n == 0) return {CoverVec{}};
    if (g.n > MAX_LIVE) {
        std::cerr << "FATAL: b=2 live graph exceeds MAX_LIVE: " << g.n << "\n";
        std::exit(96);
    }
    const u8 id_D  = static_cast<u8>(ac.mask_to_id[1u << 3]);
    const u8 id_B1 = static_cast<u8>(ac.mask_to_id[1u << 1]);
    const u8 id_B2 = static_cast<u8>(ac.mask_to_id[1u << 2]);
    const u8 id_Sp = static_cast<u8>(ac.mask_to_id[(1u << 1) | (1u << 2)]);

    std::vector<CoverVec> out;
    const u32 max_c = 1u << g.n;
    std::array<int, MAX_LIVE> comp_id{};
    std::array<int, MAX_LIVE> q{};
    CoverVec val{};

    for (u32 cmask = 0; cmask < max_c; ++cmask) {
        comp_id.fill(-1);
        int big_cnt = 0;
        std::array<std::array<int, MAX_LIVE>, MAX_LIVE> big_comps{};
        std::array<int, MAX_LIVE> big_sz{};
        int iso_cnt = 0;
        std::array<int, MAX_LIVE> iso{};

        for (int v = 0; v < g.n; ++v) {
            if ((cmask >> v) & 1u) continue;
            if (comp_id[v] != -1) continue;
            int qh = 0, qt = 0;
            q[qt++] = v;
            comp_id[v] = 0;
            while (qh < qt) {
                int x = q[qh++];
                for (int y : g.adj[x]) {
                    if (!((cmask >> y) & 1u) && comp_id[y] == -1) {
                        comp_id[y] = 0;
                        q[qt++] = y;
                    }
                }
            }
            if (qt == 1) {
                iso[iso_cnt++] = q[0];
            } else {
                for (int k = 0; k < qt; ++k) big_comps[big_cnt][k] = q[k];
                big_sz[big_cnt++] = qt;
            }
        }

        const u32 assign_cnt = (big_cnt == 0) ? 1u : (1u << (big_cnt - 1));
        for (u32 am = 0; am < assign_cnt; ++am) {
            val.fill(0);
            for (int v = 0; v < g.n; ++v) {
                if ((cmask >> v) & 1u) val[v] = id_D;
            }
            for (int k = 0; k < iso_cnt; ++k) val[iso[k]] = id_Sp;
            for (int ci = 0; ci < big_cnt; ++ci) {
                u8 cid = (ci == 0 || !((am >> (ci - 1)) & 1u)) ? id_B1 : id_B2;
                for (int k = 0; k < big_sz[ci]; ++k) val[big_comps[ci][k]] = cid;
            }
            if (is_galois_closed(ac, g, val)) {
                out.push_back(canonicalize_cover(ac, g.n, val));
            }
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Exhaustive b=3 enumerator: stack-only arrays, lossless S_3 + Stab(core[0]) symmetry breaking,
// forced-vertex closure shortcut, and degree-1 leaf completion.
static std::vector<CoverVec> enumerate_b3(const AntichainTable& ac, const HittingGraph& g) {
    if (g.has_self_loop) return {};
    if (g.n == 0) return {CoverVec{}};
    if (g.n > MAX_LIVE) {
        std::cerr << "FATAL: b=3 live graph exceeds MAX_LIVE: " << g.n << "\n";
        std::exit(96);
    }

    std::array<bool, MAX_LIVE> is_leaf{};
    std::array<int, MAX_LIVE> leaf_parent{};
    std::array<bool, MAX_LIVE> has_leaf{};
    leaf_parent.fill(-1);
    for (int v = 0; v < g.n; ++v) {
        if (g.adj[v].size() == 1) {
            int p = g.adj[v][0];
            if (g.adj[p].size() > 1 || v > p) {
                is_leaf[v] = true;
                leaf_parent[v] = p;
                has_leaf[p] = true;
            }
        }
    }

    std::vector<int> rem;
    for (int v = 0; v < g.n; ++v) if (!is_leaf[v]) rem.push_back(v);

    std::array<int, MAX_LIVE> core{};
    int nc = 0;
    std::array<bool, MAX_LIVE> placed{};
    while (!rem.empty()) {
        int best_i = 0;
        int best_placed_nb = -1;
        size_t best_deg = 0;
        for (size_t i = 0; i < rem.size(); ++i) {
            int v = rem[i];
            int pnb = 0;
            for (int u : g.adj[v]) if (placed[u]) pnb++;
            size_t deg = g.adj[v].size();
            if (pnb > best_placed_nb ||
                (pnb == best_placed_nb && deg > best_deg) ||
                (pnb == best_placed_nb && deg == best_deg && v < rem[best_i])) {
                best_i = static_cast<int>(i);
                best_placed_nb = pnb;
                best_deg = deg;
            }
        }
        int pick = rem[best_i];
        core[nc++] = pick;
        placed[pick] = true;
        rem.erase(rem.begin() + best_i);
    }

    std::array<int, MAX_LIVE> pos_in_core{};
    pos_in_core.fill(-1);
    for (int i = 0; i < nc; ++i) pos_in_core[core[i]] = i;

    std::array<std::array<int, MAX_LIVE>, MAX_LIVE> cadj{};
    std::array<int, MAX_LIVE> cdeg{};
    std::array<bool, MAX_LIVE> all_nb_earlier{};
    for (int i = 0; i < nc; ++i) {
        bool all_early = !has_leaf[core[i]];
        int cnt = 0;
        for (int u : g.adj[core[i]]) {
            if (!is_leaf[u]) {
                int pu = pos_in_core[u];
                cadj[i][cnt++] = pu;
                if (pu > i) all_early = false;
            }
        }
        cdeg[i] = cnt;
        all_nb_earlier[i] = all_early && (cnt > 0);
    }

    // Precompute Stab(a) minimal orbit-rep mask for each a in ac.orbit_reps (lossless break on core[1])
    std::array<u32, 32> stab_min_mask{};
    for (int a : ac.orbit_reps) {
        u32 mask = 0;
        for (int b = 0; b < ac.n_ac; ++b) {
            bool is_min = true;
            for (const auto& pa : ac.perm_ac) {
                if (pa[a] == a && pa[b] < b) { is_min = false; break; }
            }
            if (is_min) mask |= (1u << b);
        }
        stab_min_mask[a] = mask;
    }

    const u32 all_ac_bits = (1u << ac.n_ac) - 1u;
    std::array<int, MAX_LIVE> cval{};
    cval.fill(-1);
    CoverVec full_val{};
    std::array<u32, MAX_LIVE> dom_init{};
    for (int i = 0; i < nc; ++i) dom_init[i] = all_ac_bits;
    u32 rep_bits = 0;
    for (int r : ac.orbit_reps) rep_bits |= (1u << r);
    dom_init[0] = rep_bits;

    std::vector<CoverVec> out;

    auto check_closed_core_vertex = [&](int ci) -> bool {
        if (has_leaf[core[ci]]) return true;
        u16 fam = 0;
        for (int k = 0; k < cdeg[ci]; ++k) {
            int nb = cadj[ci][k];
            if (cval[nb] < 0) return true;
            fam = static_cast<u16>(fam | ac.ac_mask[cval[nb]]);
        }
        return (fam != 0 && ac.tr_table[fam] == cval[ci]);
    };

    auto dfs = [&](auto&& self, int idx, const std::array<u32, MAX_LIVE>& dom) -> void {
        if (idx == nc) {
            full_val.fill(0);
            for (int i = 0; i < nc; ++i) full_val[core[i]] = static_cast<u8>(cval[i]);
            for (int v = 0; v < g.n; ++v) {
                if (is_leaf[v]) {
                    int p = leaf_parent[v];
                    full_val[v] = static_cast<u8>(ac.tr_table[ac.ac_mask[full_val[p]]]);
                }
            }
            if (is_galois_closed(ac, g, full_val)) {
                out.push_back(canonicalize_cover(ac, g.n, full_val));
            }
            return;
        }
        u32 choices = dom[idx];
        if (idx == 1) choices &= stab_min_mask[cval[0]];
        if (all_nb_earlier[idx]) {
            u16 fam = 0;
            for (int k = 0; k < cdeg[idx]; ++k) {
                fam = static_cast<u16>(fam | ac.ac_mask[cval[cadj[idx][k]]]);
            }
            int forced = ac.tr_table[fam];
            choices &= (1u << forced);
        }
        while (choices) {
            int a = __builtin_ctz(choices);
            choices &= (choices - 1u);
            cval[idx] = a;

            bool ok = check_closed_core_vertex(idx);
            std::array<u32, MAX_LIVE> ndom = dom;
            if (ok) {
                u32 cb = static_cast<u32>(ac.compat_bits[a][0]);
                for (int k = 0; k < cdeg[idx]; ++k) {
                    int nb = cadj[idx][k];
                    if (nb > idx) {
                        ndom[nb] &= cb;
                        if (ndom[nb] == 0u) { ok = false; break; }
                    } else {
                        if (!check_closed_core_vertex(nb)) { ok = false; break; }
                    }
                }
            }
            if (ok) self(self, idx + 1, ndom);
            cval[idx] = -1;
        }
    };

    dfs(dfs, 0, dom_init);
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Exhaustive b=4 enumerator for the 6-vertex good-triple sun graph (K_3 + 3 pendant leaves).
// Lossless canonical S_4 + Stab(a) + Stab(a,b) orbit-rep enumeration: every emitted triple is
// already provably unique mod S_4 and automatically Galois-closed (since Tr(B u C u Tr(A)) = A)!
static std::vector<CoverVec> enumerate_b4_sun(const AntichainTable& ac, const HittingGraph& g) {
    if (g.has_self_loop) return {};
    if (g.n != 6) {
        std::cerr << "FATAL: enumerate_b4_sun expects 6 live vertices, got " << g.n << "\n";
        std::exit(97);
    }
    std::array<int, 3> core{}, leaf{};
    int cc = 0;
    for (int v = 0; v < 6; ++v) {
        if (g.adj[v].size() == 3) {
            if (cc >= 3) { std::cerr << "FATAL: >3 core vertices\n"; std::exit(97); }
            core[cc++] = v;
        }
    }
    if (cc != 3) { std::cerr << "FATAL: expected 3 degree-3 core vertices\n"; std::exit(97); }
    for (int k = 0; k < 3; ++k) {
        leaf[k] = -1;
        for (int u : g.adj[core[k]]) {
            if (g.adj[u].size() == 1) leaf[k] = u;
        }
        if (leaf[k] < 0) { std::cerr << "FATAL: missing pendant leaf\n"; std::exit(97); }
    }

    std::vector<CoverVec> out;
    out.reserve(65536);

    for (int a : ac.orbit_reps) {
        std::array<int, 24> stab_a{};
        int n_sa = 0;
        for (size_t pi = 0; pi < ac.perm_ac.size(); ++pi) {
            if (ac.perm_ac[pi][a] == a) stab_a[n_sa++] = static_cast<int>(pi);
        }
        const u8 la = static_cast<u8>(ac.tr_table[a]);
        for (int b = 0; b < ac.n_ac; ++b) {
            if (!ac.is_compat(a, b)) continue;
            bool b_min = true;
            for (int si = 0; si < n_sa; ++si) {
                if (ac.perm_ac[stab_a[si]][b] < b) { b_min = false; break; }
            }
            if (!b_min) continue;

            std::array<int, 24> stab_ab{};
            int n_sab = 0;
            for (int si = 0; si < n_sa; ++si) {
                int pi = stab_a[si];
                if (ac.perm_ac[pi][b] == b) stab_ab[n_sab++] = pi;
            }
            const u8 lb = static_cast<u8>(ac.tr_table[b]);

            for (int w = 0; w < 3; ++w) {
                u64 bits = ac.compat_bits[a][w] & ac.compat_bits[b][w];
                while (bits) {
                    int bitpos = __builtin_ctzll(bits);
                    bits &= (bits - 1ULL);
                    int c = (w << 6) + bitpos;
                    if (c >= ac.n_ac) continue;
                    bool c_min = true;
                    for (int si = 0; si < n_sab; ++si) {
                        if (ac.perm_ac[stab_ab[si]][c] < c) { c_min = false; break; }
                    }
                    if (!c_min) continue;

                    CoverVec fv{};
                    fv[core[0]] = static_cast<u8>(a);
                    fv[core[1]] = static_cast<u8>(b);
                    fv[core[2]] = static_cast<u8>(c);
                    fv[leaf[0]] = la;
                    fv[leaf[1]] = lb;
                    fv[leaf[2]] = static_cast<u8>(ac.tr_table[c]);
                    out.push_back(fv);
                }
            }
        }
    }
    return out;
}

static std::vector<CoverVec> enumerate_galois_covers(const AntichainTable& ac, const HittingGraph& g) {
    if (ac.n_blocks == 1) {
        if (g.has_self_loop) return {};
        return {CoverVec{}};
    }
    if (ac.n_blocks == 2) return enumerate_b2(ac, g);
    if (ac.n_blocks == 3) return enumerate_b3(ac, g);
    if (ac.n_blocks == 4) return enumerate_b4_sun(ac, g);
    std::cerr << "FATAL: unsupported n_blocks=" << ac.n_blocks << "\n";
    std::exit(97);
}
// ============================================================================
// Section 6: Region Lattices, Forcing-Law Verifier & A-B Builder
// ============================================================================

struct AtomicRegion {
    u32 raw_mask = 0;
    std::string name;
    std::string coarse_sym;
    int zero_bit = -1;
};

static const std::array<std::string, 10> ZERO_SUBSET = {
    "X0", "Y0", "D0", "U0", "V0", "Z0", "UGI", "VGI", "ZG", "ZI"
};

static int zero_subset_index(const std::string& sym) {
    for (int i = 0; i < 10; ++i) {
        if (ZERO_SUBSET[i] == sym) return i;
    }
    return -1;
}

static std::vector<AtomicRegion> build_bcegi_regions(bool zgi_empty) {
    std::vector<AtomicRegion> out;
    for (u32 t = 0; t < 32; ++t) {
        bool b = bit(t, 0), c = bit(t, 1), e = bit(t, 2), g = bit(t, 3), i = bit(t, 4);
        if (b && c && e) continue;
        if (g && ((b && c) || (b && !c && !e))) continue;
        if (i && ((b && e) || (b && !c && !e))) continue;
        if (zgi_empty && !b && c && e && g && i) continue;

        std::string base;
        if (b && e) base = "X";
        else if (b && c) base = "Y";
        else if (c && e) base = "Z";
        else if (b) base = "D";
        else if (c) base = "U";
        else if (e) base = "V";
        else base = "E";

        std::string suf;
        if (g && i) suf = "GI";
        else if (g) suf = "G";
        else if (i) suf = "I";
        else suf = "0";

        std::string nm = base + suf;
        out.push_back({t, nm, nm, zero_subset_index(nm)});
    }
    return out;
}

static std::vector<AtomicRegion> build_bcegif_regions(bool zgi_empty) {
    std::vector<AtomicRegion> out;
    for (u32 t = 0; t < 64; ++t) {
        bool b = bit(t, 0), c = bit(t, 1), e = bit(t, 2), g = bit(t, 3), i = bit(t, 4), f = bit(t, 5);
        if (b && c && e) continue;
        if (g && ((b && c) || (b && !c && !e))) continue;
        if (i && ((b && e) || (b && !c && !e))) continue;
        if (f && ((b && c) || (b && e && g) || (c && e && g))) continue;
        if (zgi_empty && !b && c && e && g && i) continue;

        std::string base;
        if (b && e) base = "X";
        else if (b && c) base = "Y";
        else if (c && e) base = "Z";
        else if (b) base = "D";
        else if (c) base = "U";
        else if (e) base = "V";
        else base = "E";

        std::string gi_suf;
        if (g && i) gi_suf = "GI";
        else if (g) gi_suf = "G";
        else if (i) gi_suf = "I";
        else gi_suf = "0";

        std::string gi_name = base + gi_suf;
        std::string nm;
        std::string coarse;
        if (!f) {
            bool f_forbidden = (b && c) || (b && e && g) || (c && e && g);
            nm = f_forbidden ? gi_name : (gi_name + "_noF");
            coarse = gi_name;
        } else {
            if (base == "X") { nm = "XF"; coarse = "XF"; }
            else if (base == "D") { nm = "DF"; coarse = "DF"; }
            else if (base == "Z") { nm = (i ? "ZIF" : "Z0F"); coarse = "ZF"; }
            else if (base == "U") { nm = (gi_suf == "0" ? "U0F" : ("U" + gi_suf + "F")); coarse = "UF"; }
            else if (base == "V") { nm = (gi_suf == "0" ? "V0F" : ("V" + gi_suf + "F")); coarse = "VF"; }
            else { nm = (gi_suf == "0" ? "E0F" : ("E" + gi_suf + "F")); coarse = gi_name; }
        }
        out.push_back({t, nm, coarse, zero_subset_index(gi_name)});
    }
    return out;
}

static std::vector<AtomicRegion> build_charge_regions() {
    std::vector<AtomicRegion> out;
    for (u32 t = 0; t < 32; ++t) {
        bool b = bit(t, 0), c = bit(t, 1), e = bit(t, 2), g = bit(t, 3), w = bit(t, 4);
        if (b && c && e) continue;
        if (g && ((b && c) || (b && !c && !e))) continue;
        if (w && ((b && e) || (c && !b && !e) || (c && e && g))) continue;
        std::string base;
        if (b && e) base = "X";
        else if (b && c) base = "Y";
        else if (c && e) base = "Z";
        else if (b) base = "D";
        else if (c) base = "U";
        else if (e) base = "V";
        else base = "E";
        std::string suf;
        if (g && w) suf = "GW";
        else if (g) suf = "G";
        else if (w) suf = "W";
        else suf = "0";
        std::string nm = base + suf;
        out.push_back({t, nm, nm, -1});
    }
    return out;
}

static std::vector<AtomicRegion> build_pivot_regions() {
    std::vector<AtomicRegion> out;
    for (u32 t = 0; t < 16; ++t) {
        bool b = bit(t, 0), e = bit(t, 1), a = bit(t, 2), w = bit(t, 3);
        if ((a || w) && (b && e)) continue;
        std::string nm;
        if (b) nm += "B";
        if (e) nm += "E";
        if (a) nm += "A";
        if (w) nm += "W";
        if (nm.empty()) nm = "0";
        out.push_back({t, nm, nm, -1});
    }
    return out;
}

struct ProjectedInstance {
    int n_anchors = 0;
    std::vector<int> anchor_bits;
    std::vector<AtomicRegion> surviving_atoms;
    std::vector<u32> live_pmasks;
    std::vector<std::vector<int>> pmask_to_atoms;
    HittingGraph graph;
    bool has_full_live = false;
};

static u32 project_mask(u32 raw, const std::vector<int>& anchor_bits) {
    u32 pm = 0;
    for (size_t k = 0; k < anchor_bits.size(); ++k) {
        if ((raw >> anchor_bits[k]) & 1u) pm |= (1u << k);
    }
    return pm;
}

static ProjectedInstance build_projected_instance(const std::vector<AtomicRegion>& all_atoms,
                                                  const std::vector<int>& anchor_bits,
                                                  u32 zero_mask) {
    ProjectedInstance inst;
    inst.n_anchors = static_cast<int>(anchor_bits.size());
    inst.anchor_bits = anchor_bits;
    const u32 full = (1u << inst.n_anchors) - 1u;

    for (const auto& ar : all_atoms) {
        if (ar.zero_bit >= 0 && ((zero_mask >> ar.zero_bit) & 1u)) continue;
        inst.surviving_atoms.push_back(ar);
    }

    std::map<u32, std::vector<int>> by_pm;
    for (size_t i = 0; i < inst.surviving_atoms.size(); ++i) {
        u32 pm = project_mask(inst.surviving_atoms[i].raw_mask, anchor_bits);
        by_pm[pm].push_back(static_cast<int>(i));
    }

    std::vector<u32> all_pms;
    for (const auto& [pm, _] : by_pm) all_pms.push_back(pm);

    for (u32 pm1 : all_pms) {
        if (pm1 == full) inst.has_full_live = true;
        bool has_partner = false;
        for (u32 pm2 : all_pms) {
            if ((pm1 | pm2) == full) { has_partner = true; break; }
        }
        if (has_partner) {
            inst.live_pmasks.push_back(pm1);
            inst.pmask_to_atoms.push_back(by_pm[pm1]);
        }
    }

    inst.graph.n = static_cast<int>(inst.live_pmasks.size());
    inst.graph.adj.assign(inst.graph.n, {});
    inst.graph.edges.clear();
    inst.graph.has_self_loop = inst.has_full_live;
    for (int i = 0; i < inst.graph.n; ++i) {
        for (int j = i; j < inst.graph.n; ++j) {
            if ((inst.live_pmasks[i] | inst.live_pmasks[j]) == full) {
                if (i == j) {
                    inst.graph.has_self_loop = true;
                } else {
                    inst.graph.adj[i].push_back(j);
                    inst.graph.adj[j].push_back(i);
                    inst.graph.edges.push_back({i, j});
                }
            }
        }
    }
    return inst;
}

static CoverSpec cover_to_spec(const std::string& name,
                               const ProjectedInstance& inst,
                               const AntichainTable& ac,
                               const CoverVec& val) {
    CoverSpec sp;
    sp.name = name;
    sp.n_edges = inst.n_anchors;
    sp.n_blocks = ac.n_blocks;

    std::map<u32, std::vector<u32>> pm_opts;
    for (int i = 0; i < inst.graph.n; ++i) {
        pm_opts[inst.live_pmasks[i]] = ac.options_of(val[i]);
    }
    std::set<u32> seen_pm;
    for (const auto& ar : inst.surviving_atoms) {
        u32 pm = project_mask(ar.raw_mask, inst.anchor_bits);
        if (seen_pm.insert(pm).second) {
            sp.valid_types.push_back(pm);
            auto it = pm_opts.find(pm);
            if (it != pm_opts.end()) sp.options[pm] = it->second;
            else sp.options[pm] = {0u};
        }
    }
    return sp;
}

// ============================================================================
// Exact Forcing-Row, Partition-Identity & Reply-Coincidence Verifier (§A-§C)
// ============================================================================

struct ForcingAudit {
    i64 K = 0, T = 0;
    Rat f, H0, Q, P, L, dl, JM, cap;
    Rat u_direct, u_formula, v0_direct, v0_formula;
    Rat J, Jp, h, hp, a, ap, g, gp, x, y, z, c, cp;
    Rat UGI_lb, VGI_lb, GI_lb, GI_ub_zgi0, GI_frac_K;
    Rat F1_slack, F2_slack;
    bool free_identity_ok = false;
    bool u_v0_identities_ok = false;
    bool zero_slack_corner = false;
    bool all_11_identities_ok = false;
    std::map<std::string, Rat> forced_sizes;
};

static bool check_forcing_rows_feasible(i64 K, i64 T,
                                        Rat X, Rat Y, Rat C, Rat Cp, Rat D, Rat Dp, Rat R, Rat Sv,
                                        Rat UGI_val, Rat VGI_val) {
    Rat L(4 * T - 3 * K);
    Rat JM(11 * K - 13 * T);
    Rat f1_rhs = L + Rat(2) * X + Y + C + Dp - JM - UGI_val;
    Rat f2_rhs = L + X + Rat(2) * Y + Cp + D - JM - VGI_val;
    return (Sv >= f1_rhs) && (R >= f2_rhs);
}

static ForcingAudit verify_forcing_corner(i64 K, i64 T,
                                          Rat X, Rat Y, Rat w,
                                          Rat C, Rat Cp, Rat D, Rat Dp, Rat R, Rat Sv) {
    ForcingAudit fa;
    fa.K = K; fa.T = T;
    fa.f = Rat(K - T);
    fa.H0 = Rat(2 * K - T);
    fa.Q = Rat(2 * T - K);
    fa.P = Rat(3 * T - 2 * K);
    fa.L = Rat(4 * T - 3 * K);
    fa.dl = Rat(6 * T - 5 * K);
    fa.JM = Rat(11 * K - 13 * T);
    fa.cap = Rat(7 * K - 8 * T);

    fa.free_identity_ok = (Rat(2) * fa.cap + fa.L - Rat(T) == fa.JM);
    fa.x = fa.L + X;
    fa.y = fa.L + Y;
    fa.z = Rat(2) * fa.L - fa.P + X + Y - w;
    fa.u_direct = Rat(K) - fa.y - fa.z;
    fa.u_formula = fa.L + fa.JM - X - Rat(2) * Y + w;
    fa.v0_direct = Rat(K) - fa.x - fa.z;
    fa.v0_formula = fa.L + fa.JM - Rat(2) * X - Y + w;
    fa.u_v0_identities_ok = (fa.u_direct == fa.u_formula) && (fa.v0_direct == fa.v0_formula);

    fa.J = fa.JM - Rat(2) * X - Y;
    fa.Jp = fa.JM - X - Rat(2) * Y;
    fa.h = fa.cap - X - D;
    fa.hp = fa.cap - Y - Dp;
    fa.a = fa.L + D - R;
    fa.ap = fa.L + Dp - Sv;
    fa.g = Y - w;
    fa.gp = X - w;
    fa.c = fa.x + C;
    fa.cp = fa.y + Cp;

    fa.UGI_lb = fa.L + Rat(2) * X + Y + C + Dp - fa.JM - Sv;
    fa.VGI_lb = fa.L + X + Rat(2) * Y + Cp + D - fa.JM - R;
    fa.F1_slack = fa.ap - fa.UGI_lb;
    fa.F2_slack = fa.a - fa.VGI_lb;
    fa.GI_lb = fa.UGI_lb + fa.VGI_lb;
    Rat ext_g = R - C;
    Rat ext_i = Sv - Cp;
    Rat egi_max = (ext_g < ext_i) ? ext_g : ext_i;
    fa.GI_ub_zgi0 = fa.GI_lb + egi_max;
    fa.GI_frac_K = fa.GI_lb / Rat(K);
    fa.zero_slack_corner = (fa.F1_slack == Rat(0)) && (fa.F2_slack == Rat(0)) &&
                           (fa.UGI_lb == fa.ap) && (fa.VGI_lb == fa.a);

    auto& sz = fa.forced_sizes;
    sz["XG"] = fa.h;
    sz["X0"] = fa.x - fa.h;
    sz["YI"] = fa.hp;
    sz["Y0"] = fa.y - fa.hp;
    sz["D0"] = Rat(K) - fa.x - fa.y;
    sz["ZGI"] = Rat(0);
    sz["ZG"] = fa.g;
    sz["ZI"] = fa.gp;
    sz["Z0"] = fa.z - fa.g - fa.gp;
    sz["UGI"] = fa.ap;
    sz["UI"] = Rat(0);
    sz["U0"] = Rat(0);
    sz["UG"] = fa.u_direct - fa.ap;
    sz["VGI"] = fa.a;
    sz["VG"] = Rat(0);
    sz["V0"] = Rat(0);
    sz["VI"] = fa.v0_direct - fa.a;
    sz["EGI"] = Rat(0);
    sz["EG"] = ext_g;
    sz["EI"] = ext_i;
    sz["E0"] = Rat(0);

    bool ok = true;
    ok &= (sz["UG"] + sz["UI"] + sz["UGI"] + sz["U0"] == fa.u_direct);
    ok &= (sz["VG"] + sz["VI"] + sz["VGI"] + sz["V0"] == fa.v0_direct);
    ok &= (sz["ZG"] + sz["ZI"] + sz["ZGI"] + sz["Z0"] == fa.z);
    ok &= (sz["XG"] + sz["X0"] == fa.x);
    ok &= (sz["YI"] + sz["Y0"] == fa.y);
    ok &= (sz["ZG"] + sz["ZGI"] + sz["UG"] + sz["UGI"] == fa.c);
    ok &= (sz["ZI"] + sz["ZGI"] + sz["VI"] + sz["VGI"] == fa.cp);
    ok &= (sz["VG"] + sz["VGI"] == fa.a);
    ok &= (sz["UI"] + sz["UGI"] == fa.ap);
    ok &= (sz["XG"] + sz["ZG"] + sz["ZGI"] + sz["UG"] + sz["UGI"] + sz["VG"] + sz["VGI"] + sz["EG"] + sz["EGI"] == Rat(K));
    ok &= (sz["YI"] + sz["ZI"] + sz["ZGI"] + sz["UI"] + sz["UGI"] + sz["VI"] + sz["VGI"] + sz["EI"] + sz["EGI"] == Rat(K));
    for (const auto& [k, v] : sz) ok &= (v >= Rat(0));
    ok &= check_forcing_rows_feasible(K, T, X, Y, C, Cp, D, Dp, R, Sv, sz["UGI"], sz["VGI"]);
    fa.all_11_identities_ok = ok;
    return fa;
}

static std::map<std::string, Rat> build_witness_sizes(i64 K, i64 T,
                                                      Rat X, Rat Y, Rat w,
                                                      Rat C, Rat Cp, Rat D, Rat Dp, Rat R, Rat Sv,
                                                      u32 zero_mask,
                                                      Rat egi_val = Rat(0)) {
    Rat cap(7 * K - 8 * T);
    Rat L(4 * T - 3 * K);
    Rat P(3 * T - 2 * K);
    Rat x = L + X;
    Rat y = L + Y;
    Rat z = Rat(2) * L - P + X + Y - w;
    Rat h = cap - X - D;
    Rat hp = cap - Y - Dp;
    Rat a = L + D - R;
    Rat ap = L + Dp - Sv;
    Rat g = Y - w;
    Rat gp = X - w;
    Rat U_tot = Rat(K) - y - z;
    Rat V_tot = Rat(K) - x - z;

    auto is_zero = [&](const char* nm) -> bool {
        int idx = zero_subset_index(nm);
        return idx >= 0 && (((zero_mask >> idx) & 1u) != 0u);
    };

    std::map<std::string, Rat> sz;
    sz["XG"] = h;
    sz["X0"] = is_zero("X0") ? Rat(0) : (x - h);
    sz["YI"] = hp;
    sz["Y0"] = is_zero("Y0") ? Rat(0) : (y - hp);
    sz["D0"] = is_zero("D0") ? Rat(0) : (Rat(K) - x - y);
    sz["ZGI"] = Rat(0);
    sz["ZG"] = is_zero("ZG") ? Rat(0) : g;
    sz["ZI"] = is_zero("ZI") ? Rat(0) : gp;
    sz["Z0"] = is_zero("Z0") ? Rat(0) : (z - sz["ZG"] - sz["ZI"]);

    if (is_zero("UGI")) {
        sz["UGI"] = Rat(0);
        sz["UI"] = ap;
        sz["UG"] = (U_tot > ap) ? (U_tot - ap) : Rat(0);
    } else {
        sz["UGI"] = ap;
        sz["UI"] = Rat(0);
        sz["UG"] = (U_tot > ap) ? (U_tot - ap) : Rat(0);
    }
    sz["U0"] = Rat(0);

    if (is_zero("VGI")) {
        sz["VGI"] = Rat(0);
        sz["VG"] = a;
        sz["VI"] = (V_tot > a) ? (V_tot - a) : Rat(0);
    } else {
        sz["VGI"] = a;
        sz["VG"] = Rat(0);
        sz["VI"] = (V_tot > a) ? (V_tot - a) : Rat(0);
    }
    sz["V0"] = Rat(0);

    Rat ext_g = R - C;
    Rat ext_i = Sv - Cp;
    Rat egi_cap = (ext_g < ext_i) ? ext_g : ext_i;
    if (egi_val > egi_cap) egi_val = egi_cap;
    if (egi_val < Rat(0)) egi_val = Rat(0);
    sz["EGI"] = egi_val;
    sz["EG"] = ext_g - egi_val;
    sz["EI"] = ext_i - egi_val;
    sz["E0"] = Rat(0);

    sz["XF"] = sz["X0"];
    sz["X0_noF"] = Rat(0);
    sz["ZIF"] = sz["ZI"];
    sz["Z0F"] = sz["Z0"];
    sz["UIF"] = sz["UI"];
    sz["UGIF"] = sz["UGI"];
    sz["UGI_noF"] = Rat(0);
    sz["VGF"] = sz["VG"];
    sz["VGIF"] = sz["VGI"];
    sz["DF"] = sz["D0"];

    for (auto& [k, v] : sz) {
        if (v < Rat(0)) v = Rat(0);
    }
    return sz;
}
// ============================================================================
// Section 10: A-B Segment Filter (A=5/6, B=115/137, mixes a*A + b*B)
// ============================================================================

struct ABPoint {
    std::string label;
    i64 mix_a = 0, mix_b = 0;
    Rat K, T; // reduced by gcd(K_raw, T_raw)
    std::string slope_str;
    // Exact reduced coordinates (matching points_ab.json)
    Rat X, Y, w, C, Cp, D, Dp, R, Sv;
    Rat p, q, o, i_f, j_f;
    Rat UG, UI, UGI, U0, VG, VI, VGI, V0, ZG, ZI, ZGI, Z0, XG, X0, YI, Y0, GI, OGI;
    // Derived exact maps for cover evaluation (min_F and max_F for T6/1)
    std::map<std::string, Rat> sizes_minF;
    std::map<std::string, Rat> sizes_maxF;
    u32 actual_zero_subset_mask = 0; // bit k set iff ZERO_SUBSET[k] == 0 at this point
    bool identities_ok = false;
    bool f_avoids_xg_ok = false;
    Rat f_avoids_xg_slack; // X0 - i (must be >= 0 since F avoids XG = BEG)
    Rat r1_slack; // (h + h' + (a + a')/2) - T in reduced units
};

static ABPoint make_ab_mix(const std::string& label, i64 ma, i64 mb) {
    // Raw Point A (K=120, T=100) and Point B (K=137, T=115) from points_ab.json
    auto lin = [&](i64 va, i64 vb, i64 g) -> Rat {
        return Rat(static_cast<i128>(ma) * va + static_cast<i128>(mb) * vb, static_cast<i128>(g));
    };
    i64 K_raw = ma * 120 + mb * 137;
    i64 T_raw = ma * 100 + mb * 115;
    i64 g = static_cast<i64>(i128_gcd(K_raw, T_raw));

    ABPoint pt;
    pt.label = label;
    pt.mix_a = ma;
    pt.mix_b = mb;
    pt.K = Rat(K_raw / g);
    pt.T = Rat(T_raw / g);
    pt.slope_str = std::to_string(T_raw / g) + "/" + std::to_string(K_raw / g);

    pt.X   = lin(5, 4, g);   pt.Y   = lin(5, 4, g);   pt.w   = lin(1, 0, g);
    pt.C   = lin(5, 0, g);   pt.Cp  = lin(0, 0, g);
    pt.D   = lin(0, 0, g);   pt.Dp  = lin(5, 0, g);
    pt.R   = lin(5, 3, g);   pt.Sv  = lin(5, 3, g);
    pt.p   = lin(50, 57, g); pt.q   = lin(30, 35, g); pt.o   = lin(40, 45, g);
    pt.i_f = lin(16, 12, g); pt.j_f = lin(8, 8, g);

    pt.UG  = lin(6, 3, g);   pt.UI  = lin(0, 0, g);   pt.UGI = lin(40, 46, g); pt.U0  = lin(0, 0, g);
    pt.VG  = lin(0, 0, g);   pt.VI  = lin(6, 3, g);   pt.VGI = lin(35, 46, g); pt.V0  = lin(5, 0, g);
    pt.ZG  = lin(4, 4, g);   pt.ZI  = lin(4, 4, g);   pt.ZGI = lin(0, 0, g);   pt.Z0  = lin(21, 27, g);
    pt.XG  = lin(35, 35, g); pt.X0  = lin(10, 18, g);
    pt.YI  = lin(30, 35, g); pt.Y0  = lin(15, 18, g);
    pt.GI  = lin(75, 92, g); pt.OGI = lin(0, 0, g);

    Rat L = Rat(4) * pt.T - Rat(3) * pt.K;
    Rat P = Rat(3) * pt.T - Rat(2) * pt.K;
    Rat cap = Rat(7) * pt.K - Rat(8) * pt.T;
    Rat x = L + pt.X;
    Rat y = L + pt.Y;
    Rat z = Rat(2) * L - P + pt.X + pt.Y - pt.w;
    Rat u = pt.K - y - z;
    Rat v0 = pt.K - x - z;
    Rat d0 = pt.K - x - y;
    Rat h = cap - pt.X - pt.D;
    Rat hp = cap - pt.Y - pt.Dp;
    Rat c = x + pt.C;
    Rat cp = y + pt.Cp;
    Rat a = L + pt.D - pt.R;
    Rat ap = L + pt.Dp - pt.Sv;
    Rat eg = (pt.R - pt.C) - pt.OGI;
    Rat ei = (pt.Sv - pt.Cp) - pt.OGI;

    // Verify all 11 partition/trace identities + GI + forcing rows
    bool ok = true;
    ok &= (pt.UG + pt.UI + pt.UGI + pt.U0 == u);
    ok &= (pt.VG + pt.VI + pt.VGI + pt.V0 == v0);
    ok &= (pt.ZG + pt.ZI + pt.ZGI + pt.Z0 == z);
    ok &= (pt.XG + pt.X0 == x);
    ok &= (pt.YI + pt.Y0 == y);
    ok &= (pt.XG == h && pt.YI == hp);
    ok &= (pt.ZG + pt.ZGI + pt.UG + pt.UGI == c);
    ok &= (pt.ZI + pt.ZGI + pt.VI + pt.VGI == cp);
    ok &= (pt.VG + pt.VGI == a);
    ok &= (pt.UI + pt.UGI == ap);
    ok &= (pt.GI == pt.ZGI + pt.UGI + pt.VGI + pt.OGI);
    ok &= (pt.XG + pt.ZG + pt.ZGI + pt.UG + pt.UGI + pt.VG + pt.VGI + eg + pt.OGI == pt.K);
    ok &= (pt.YI + pt.ZI + pt.ZGI + pt.UI + pt.UGI + pt.VI + pt.VGI + ei + pt.OGI == pt.K);
    ok &= (eg >= Rat(0) && ei >= Rat(0) && d0 >= Rat(0));
    pt.identities_ok = ok;
    pt.r1_slack = h + hp + (a + ap) / Rat(2) - pt.T;

    // Build exact region-size maps (min_F and max_F for T6/1)
    auto base_sz = std::map<std::string, Rat>{
        {"XG", pt.XG}, {"X0", pt.X0}, {"YI", pt.YI}, {"Y0", pt.Y0}, {"D0", d0},
        {"ZG", pt.ZG}, {"ZI", pt.ZI}, {"ZGI", pt.ZGI}, {"Z0", pt.Z0},
        {"UG", pt.UG}, {"UI", pt.UI}, {"UGI", pt.UGI}, {"U0", pt.U0},
        {"VG", pt.VG}, {"VI", pt.VI}, {"VGI", pt.VGI}, {"V0", pt.V0},
        {"EG", eg}, {"EI", ei}, {"EGI", pt.OGI}, {"E0", Rat(0)},
    };
    // Exact F-atom bounds from p=|CF|=UF+ZF, q=|BF|=DF+XF, i=|BEF|=XF, j=|CEF|=ZF, o=|VF|=VF
    auto rmax0 = [](Rat v) { return v > Rat(0) ? v : Rat(0); };
    auto rmin  = [](Rat a1, Rat a2) { return a1 < a2 ? a1 : a2; };

    pt.f_avoids_xg_slack = pt.X0 - pt.i_f;
    pt.f_avoids_xg_ok = (pt.i_f <= pt.X0);
    Rat xf = rmin(pt.i_f, pt.X0);
    Rat x0_nof = pt.X0 - xf;
    Rat df = rmax0(pt.q - pt.i_f);
    Rat uf = rmax0(pt.p - pt.j_f);
    Rat vf = pt.o;
    Rat zf = pt.j_f;

    Rat ugif_lb = rmax0(uf - (pt.UG + pt.UI + pt.U0));
    Rat ugif_ub = rmin(uf, pt.UGI);
    Rat vgif_lb = rmax0(vf - (pt.VG + pt.VI + pt.V0));
    Rat vgif_ub = rmin(vf, pt.VGI);
    Rat zif_lb  = rmax0(zf - pt.Z0);
    Rat zif_ub  = rmin(zf, pt.ZI);

    pt.sizes_minF = base_sz;
    pt.sizes_minF["XF"] = xf;         pt.sizes_minF["X0_noF"] = x0_nof;
    pt.sizes_minF["DF"] = df;
    pt.sizes_minF["ZIF"] = zif_lb;    pt.sizes_minF["Z0F"] = zf - zif_lb;
    pt.sizes_minF["UIF"] = Rat(0);    pt.sizes_minF["UGIF"] = ugif_lb; pt.sizes_minF["UGI_noF"] = pt.UGI - ugif_lb;
    pt.sizes_minF["VGF"] = Rat(0);    pt.sizes_minF["VGIF"] = vgif_lb;

    pt.sizes_maxF = base_sz;
    pt.sizes_maxF["XF"] = xf;         pt.sizes_maxF["X0_noF"] = x0_nof;
    pt.sizes_maxF["DF"] = df;
    pt.sizes_maxF["ZIF"] = zif_ub;    pt.sizes_maxF["Z0F"] = zf - zif_ub;
    pt.sizes_maxF["UIF"] = rmin(uf, pt.UI);
    pt.sizes_maxF["UGIF"] = ugif_ub;  pt.sizes_maxF["UGI_noF"] = pt.UGI - ugif_ub;
    pt.sizes_maxF["VGF"] = rmin(vf, pt.VG);
    pt.sizes_maxF["VGIF"] = vgif_ub;

    for (int k = 0; k < 10; ++k) {
        if (base_sz.at(ZERO_SUBSET[k]) == Rat(0)) pt.actual_zero_subset_mask |= (1u << k);
    }
    return pt;
}

struct ABCoverEval {
    std::string test_name;
    int n_blocks = 0;
    u32 zero_mask = 0;
    bool realizable_at_A = false;
    bool realizable_at_B = false;
    bool realizable_on_AB = false; // zero_mask subset of A's and B's actual zeros (valid on whole segment!)
    int cover_idx = -1;
    std::vector<Rat> loads;        // M at each of the 6 AB points
    std::vector<Rat> slacks;       // M - T at each of the 6 AB points
    std::vector<Rat> norm_slacks;  // (M - T) / K at each of the 6 AB points
    bool violated_at_A = false;
    bool violated_at_B = false;
    bool violated_on_whole_AB = false;
    std::string cover_json;
};
// ============================================================================
// Section 7: Symbolic Load Extraction, Fast Exact Selector & JSON Formatting
// ============================================================================

static std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (char c : s) {
        if (c == '"' || c == '\\') { out.push_back('\\'); out.push_back(c); }
        else if (c == '\n') out += "\\n";
        else out.push_back(c);
    }
    return out;
}

static std::vector<int> mask_to_block_list(u32 m, int n_blocks) {
    std::vector<int> bs;
    for (int b = 0; b < n_blocks; ++b) {
        if ((m >> b) & 1u) bs.push_back(b + 1);
    }
    return bs;
}

// Precomputed vertex weights for a ProjectedInstance at a given exact rational size map
struct VertexWeights {
    int n = 0;
    std::array<Rat, MAX_LIVE> rat_w{};
    i128 common_den = 1;
    std::array<i128, MAX_LIVE> int_w{}; // rat_w[i] == int_w[i] / common_den exactly
};

static VertexWeights build_vertex_weights(const ProjectedInstance& inst,
                                          const std::map<std::string, Rat>& sym_sizes) {
    VertexWeights vw;
    vw.n = inst.graph.n;
    vw.common_den = 1;
    for (int i = 0; i < inst.graph.n; ++i) {
        Rat sz(0);
        for (int aidx : inst.pmask_to_atoms[i]) {
            const auto& ar = inst.surviving_atoms[aidx];
            auto it = sym_sizes.find(ar.name);
            if (it != sym_sizes.end()) sz = sz + it->second;
            else {
                auto it2 = sym_sizes.find(ar.coarse_sym);
                if (it2 != sym_sizes.end()) sz = sz + it2->second;
            }
        }
        vw.rat_w[i] = sz;
        vw.common_den = i128_lcm(vw.common_den, sz.den);
    }
    for (int i = 0; i < inst.graph.n; ++i) {
        vw.int_w[i] = vw.rat_w[i].num * (vw.common_den / vw.rat_w[i].den);
    }
    return vw;
}

// Zero-alloc exact integer lower bound on min_max_load in units of 1 / (n_blocks * common_den)
static inline i128 quick_lb_scaled(const VertexWeights& vw,
                                   const AntichainTable& ac,
                                   const CoverVec& val) {
    i128 fl[4] = {0, 0, 0, 0};
    i128 tot = 0;
    const int nb = ac.n_blocks;
    for (int i = 0; i < vw.n; ++i) {
        i128 sz = vw.int_w[i];
        if (sz == 0) continue;
        int id = val[i];
        u8 fm = ac.fixed_mask_tab[id];
        for (int b = 0; b < nb; ++b) {
            if ((fm >> b) & 1u) fl[b] += sz;
        }
        tot += static_cast<i128>(ac.min_pop_tab[id]) * sz;
    }
    i128 lb = tot;
    for (int b = 0; b < nb; ++b) {
        i128 s = fl[b] * nb;
        if (s > lb) lb = s;
    }
    return lb;
}

static Rat eval_cover_minmax_load_vw(const VertexWeights& vw,
                                     const AntichainTable& ac,
                                     const CoverVec& val) {
    const int nb = ac.n_blocks;
    std::vector<Rat> fixed_load(nb, Rat(0));
    // Group split pools by antichain id using tiny stack arrays (at most MAX_LIVE distinct ids)
    std::array<int, MAX_LIVE> pool_ids{};
    std::array<Rat, MAX_LIVE> pool_sz{};
    int n_pools = 0;

    for (int i = 0; i < vw.n; ++i) {
        if (vw.int_w[i] == 0) continue;
        int id = val[i];
        if (!ac.is_split(id)) {
            u8 fm = ac.fixed_mask_tab[id];
            for (int b = 0; b < nb; ++b) {
                if ((fm >> b) & 1u) fixed_load[b] = fixed_load[b] + vw.rat_w[i];
            }
        } else {
            int found = -1;
            for (int k = 0; k < n_pools; ++k) {
                if (pool_ids[k] == id) { found = k; break; }
            }
            if (found >= 0) {
                pool_sz[found] = pool_sz[found] + vw.rat_w[i];
            } else {
                pool_ids[n_pools] = id;
                pool_sz[n_pools] = vw.rat_w[i];
                n_pools++;
            }
        }
    }
    if (n_pools == 0) {
        Rat best = fixed_load[0];
        for (int b = 1; b < nb; ++b) if (fixed_load[b] > best) best = fixed_load[b];
        return best;
    }
    std::vector<std::pair<std::vector<u32>, Rat>> pools;
    pools.reserve(n_pools);
    for (int k = 0; k < n_pools; ++k) {
        pools.push_back({ac.options_of(pool_ids[k]), pool_sz[k]});
    }
    return solve_minmax_load_simplex(nb, fixed_load, pools);
}

static Rat eval_cover_minmax_load(const ProjectedInstance& inst,
                                  const AntichainTable& ac,
                                  const CoverVec& val,
                                  const std::map<std::string, Rat>& sym_sizes) {
    VertexWeights vw = build_vertex_weights(inst, sym_sizes);
    return eval_cover_minmax_load_vw(vw, ac, val);
}

struct BestCoverResult {
    int best_idx = -1;
    Rat best_load;
};

static BestCoverResult find_best_cover_vw(const VertexWeights& vw,
                                          const AntichainTable& ac,
                                          const std::vector<CoverVec>& covers,
                                          int seed_idx = -1) {
    BestCoverResult out;
    if (covers.empty()) return out;
    const i128 denom_scale = static_cast<i128>(ac.n_blocks) * vw.common_den;
    if (seed_idx >= 0 && seed_idx < static_cast<int>(covers.size())) {
        out.best_idx = seed_idx;
        out.best_load = eval_cover_minmax_load_vw(vw, ac, covers[seed_idx]);
    }
    for (size_t ci = 0; ci < covers.size(); ++ci) {
        if (out.best_idx >= 0) {
            i128 lb = quick_lb_scaled(vw, ac, covers[ci]);
            if (lb * out.best_load.den >= out.best_load.num * denom_scale) continue;
        }
        Rat cur = eval_cover_minmax_load_vw(vw, ac, covers[ci]);
        if (out.best_idx < 0 || cur < out.best_load) {
            out.best_idx = static_cast<int>(ci);
            out.best_load = cur;
        }
    }
    return out;
}

static BestCoverResult find_best_cover(const ProjectedInstance& inst,
                                       const AntichainTable& ac,
                                       const std::vector<CoverVec>& covers,
                                       const std::map<std::string, Rat>& sym_sizes,
                                       int seed_idx = -1) {
    VertexWeights vw = build_vertex_weights(inst, sym_sizes);
    return find_best_cover_vw(vw, ac, covers, seed_idx);
}

static std::vector<std::vector<std::pair<int, std::string>>>
compute_symbolic_loads(const ProjectedInstance& inst,
                       const AntichainTable& ac,
                       const CoverVec& val,
                       bool is_t6_f_lattice) {
    std::vector<std::vector<std::pair<int, std::string>>> loads(ac.n_blocks);
    for (int b = 0; b < ac.n_blocks; ++b) {
        std::map<std::string, int> sym_coeff;
        bool has_x0_nof = false, has_xf = false;
        for (int i = 0; i < inst.graph.n; ++i) {
            int fm = ac.fixed_blocks_mask(val[i]);
            if (!((fm >> b) & 1)) continue;
            for (int aidx : inst.pmask_to_atoms[i]) {
                const auto& ar = inst.surviving_atoms[aidx];
                if (is_t6_f_lattice) {
                    if (ar.name == "X0_noF") has_x0_nof = true;
                    if (ar.name == "XF") has_xf = true;
                    sym_coeff[ar.coarse_sym] = 1;
                } else {
                    sym_coeff[ar.coarse_sym] += 1;
                }
            }
        }
        if (is_t6_f_lattice && has_x0_nof && has_xf) {
            sym_coeff.erase("XF");
            sym_coeff["X0"] = 1;
        }
        for (const auto& [sym, c] : sym_coeff) {
            loads[b].push_back({c, sym});
        }
    }
    return loads;
}

static std::string format_cover_entry_json(const std::string& test_name,
                                           const std::vector<std::string>& anchors,
                                           int n_blocks,
                                           const std::vector<std::string>& zero_regions,
                                           const ProjectedInstance& inst,
                                           const AntichainTable& ac,
                                           const CoverVec& val,
                                           const CoverResult& cr,
                                           bool is_t6_f_lattice,
                                           const std::string& extra_kv = "") {
    std::ostringstream os;
    os << "{\"test\":\"" << json_escape(test_name) << "\",\"anchors\":[";
    for (size_t i = 0; i < anchors.size(); ++i) {
        if (i) os << ",";
        os << "\"" << anchors[i] << "\"";
    }
    os << "],\"n_blocks\":" << n_blocks << ",\"zero_regions\":[";
    for (size_t i = 0; i < zero_regions.size(); ++i) {
        if (i) os << ",";
        os << "\"" << zero_regions[i] << "\"";
    }
    os << "],\"doubled\":[";
    bool first = true;
    for (int i = 0; i < inst.graph.n; ++i) {
        int fm = ac.fixed_blocks_mask(val[i]);
        if (__builtin_popcount(static_cast<unsigned>(fm)) >= 2) {
            for (int aidx : inst.pmask_to_atoms[i]) {
                if (!first) os << ",";
                first = false;
                os << "\"" << inst.surviving_atoms[aidx].name << "\"";
            }
        }
    }
    os << "],\"assignment\":{";
    first = true;
    for (int i = 0; i < inst.graph.n; ++i) {
        auto opts = ac.options_of(val[i]);
        for (int aidx : inst.pmask_to_atoms[i]) {
            if (!first) os << ",";
            first = false;
            os << "\"" << inst.surviving_atoms[aidx].name << "\":";
            if (opts.size() == 1) {
                auto bs = mask_to_block_list(opts[0], n_blocks);
                os << "[";
                for (size_t k = 0; k < bs.size(); ++k) { if (k) os << ","; os << bs[k]; }
                os << "]";
            } else {
                os << "[";
                for (size_t oi = 0; oi < opts.size(); ++oi) {
                    if (oi) os << ",";
                    auto bs = mask_to_block_list(opts[oi], n_blocks);
                    os << "[";
                    for (size_t k = 0; k < bs.size(); ++k) { if (k) os << ","; os << bs[k]; }
                    os << "]";
                }
                os << "]";
            }
        }
    }
    os << "},\"split_menus\":{";
    first = true;
    for (int i = 0; i < inst.graph.n; ++i) {
        if (!ac.is_split(val[i])) continue;
        auto opts = ac.options_of(val[i]);
        for (int aidx : inst.pmask_to_atoms[i]) {
            if (!first) os << ",";
            first = false;
            os << "\"" << inst.surviving_atoms[aidx].name << "\":[";
            for (size_t oi = 0; oi < opts.size(); ++oi) {
                if (oi) os << ",";
                auto bs = mask_to_block_list(opts[oi], n_blocks);
                os << "[";
                for (size_t k = 0; k < bs.size(); ++k) { if (k) os << ","; os << bs[k]; }
                os << "]";
            }
            os << "]";
        }
    }
    auto loads = compute_symbolic_loads(inst, ac, val, is_t6_f_lattice);
    os << "},\"loads\":[";
    for (int b = 0; b < n_blocks; ++b) {
        if (b) os << ",";
        os << "[";
        for (size_t k = 0; k < loads[b].size(); ++k) {
            if (k) os << ",";
            os << "[" << loads[b][k].first << ",\"" << loads[b][k].second << "\"]";
        }
        os << "]";
    }
    os << "],\"validity\":{\"pairs_checked\":" << cr.pairs_checked
       << ",\"assignments_checked\":" << cr.assignments_checked
       << ",\"uncovered\":" << cr.uncovered << "}";
    if (!extra_kv.empty()) os << "," << extra_kv;
    os << "}";
    return os.str();
}

static bool covers_reproduce_reference(const ProjectedInstance& inst,
                                       const AntichainTable& ac,
                                       const std::vector<CoverVec>& covers,
                                       const CoverSpec& ref_spec,
                                       int& matched_idx) {
    const u32 max_m = (1u << ac.n_blocks);
    std::array<int, MAX_LIVE> ref_ac{};
    for (int i = 0; i < inst.graph.n; ++i) {
        u32 pm = inst.live_pmasks[i];
        auto it = ref_spec.options.find(pm);
        if (it == ref_spec.options.end()) return false;
        u16 fam = 0;
        for (u32 m : it->second) {
            if (m == 0u || m >= max_m) return false;
            fam = static_cast<u16>(fam | (1u << m));
        }
        int id = ac.mask_to_id[fam];
        if (id < 0) return false;
        ref_ac[i] = id;
    }
    for (size_t ci = 0; ci < covers.size(); ++ci) {
        for (const auto& pa : ac.perm_ac) {
            bool all_dom = true;
            for (int v = 0; v < inst.graph.n; ++v) {
                int pv = pa[covers[ci][v]];
                if (!ac.dominates(pv, ref_ac[v])) { all_dom = false; break; }
            }
            if (all_dom) {
                matched_idx = static_cast<int>(ci);
                return true;
            }
        }
    }
    return false;
}
// ============================================================================
// Section 10B: Exact Two-Phase __int128 LP Solver & T6/1 Positivity-Row Audit
//              (exact_lp.py row-dict format + 115/137 Obstruction Box)
// ============================================================================

// Solve max c^T x subject to A x <= b, x >= 0 using Chvatal single-artificial Phase I + Bland's rule.
// Self-certifies primal feasibility, dual feasibility, and zero duality gap (c^T x == b^T y).
static Rat solve_lp_max_exact(const std::vector<std::vector<Rat>>& A,
                              const std::vector<Rat>& b,
                              const std::vector<Rat>& c) {
    const int m = static_cast<int>(A.size());
    const int n = static_cast<int>(c.size());

    auto pivot_tab = [](std::vector<std::vector<Rat>>& tab, int rows, int cols, int pr, int pc) {
        Rat piv = tab[pr][pc];
        for (int j = 0; j < cols; ++j) tab[pr][j] = tab[pr][j] / piv;
        for (int i = 0; i < rows; ++i) {
            if (i == pr) continue;
            Rat f = tab[i][pc];
            if (f == Rat(0)) continue;
            for (int j = 0; j < cols; ++j) tab[i][j] = tab[i][j] - f * tab[pr][j];
        }
    };

    // Check if Phase I is needed (any b[i] < 0)
    int min_r = -1;
    Rat min_b(0);
    for (int i = 0; i < m; ++i) {
        if (b[i] < min_b) { min_b = b[i]; min_r = i; }
    }

    const int n_p2_cols = n + m; // x_0..x_{n-1}, s_0..s_{m-1}
    std::vector<std::vector<Rat>> tab;
    std::vector<int> basis(m);

    if (min_r >= 0) {
        // Phase I with single artificial variable z at col n+m, RHS at col n+m+1
        const int z_col = n + m;
        const int rhs_col = n + m + 1;
        const int tot_c = rhs_col + 1;
        tab.assign(m + 1, std::vector<Rat>(tot_c, Rat(0)));
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) tab[i][j] = A[i][j];
            tab[i][n + i] = Rat(1);
            tab[i][z_col] = Rat(-1);
            tab[i][rhs_col] = b[i];
            basis[i] = n + i;
        }
        // Maximize -z -> objective row has +1 at z_col (since obj_row represents -c^T)
        tab[m][z_col] = Rat(1);

        // Chvatal opening pivot: enter z_col, leave min_r
        pivot_tab(tab, m + 1, tot_c, min_r, z_col);
        basis[min_r] = z_col;

        // Phase I Bland's rule
        bool conv1 = false;
        for (int it = 0; it < 5000; ++it) {
            int enter = -1;
            for (int j = 0; j < rhs_col; ++j) {
                if (tab[m][j] < Rat(0)) { enter = j; break; }
            }
            if (enter < 0) { conv1 = true; break; }
            int leave = -1;
            Rat best_ratio;
            for (int i = 0; i < m; ++i) {
                if (tab[i][enter] > Rat(0)) {
                    Rat ratio = tab[i][rhs_col] / tab[i][enter];
                    if (leave < 0 || ratio < best_ratio ||
                        (ratio == best_ratio && basis[i] < basis[leave])) {
                        leave = i;
                        best_ratio = ratio;
                    }
                }
            }
            if (leave < 0) { std::cerr << "FATAL: Phase I unbounded\n"; std::exit(94); }
            pivot_tab(tab, m + 1, tot_c, leave, enter);
            basis[leave] = enter;
        }
        if (!conv1 || tab[m][rhs_col] < Rat(0)) {
            std::cerr << "FATAL: Obstruction-box LP Phase I infeasible\n";
            std::exit(94);
        }
        // If z_col is still basic (at value 0), pivot it out
        for (int i = 0; i < m; ++i) {
            if (basis[i] == z_col) {
                int enter = -1;
                for (int j = 0; j < z_col; ++j) {
                    if (tab[i][j] != Rat(0)) { enter = j; break; }
                }
                if (enter < 0) { std::cerr << "FATAL: z_col stuck in basis\n"; std::exit(94); }
                pivot_tab(tab, m + 1, tot_c, i, enter);
                basis[i] = enter;
            }
        }
        // Strip z_col to form Phase II tableau (cols 0..n+m-1, RHS at n+m)
        std::vector<std::vector<Rat>> tab2(m + 1, std::vector<Rat>(n_p2_cols + 1, Rat(0)));
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n_p2_cols; ++j) tab2[i][j] = tab[i][j];
            tab2[i][n_p2_cols] = tab[i][rhs_col];
        }
        tab = std::move(tab2);
    } else {
        tab.assign(m + 1, std::vector<Rat>(n_p2_cols + 1, Rat(0)));
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) tab[i][j] = A[i][j];
            tab[i][n + i] = Rat(1);
            tab[i][n_p2_cols] = b[i];
            basis[i] = n + i;
        }
    }

    // Set Phase II objective: maximize c^T x -> row m starts with -c_j, then eliminate basic columns
    const int rhs2 = n_p2_cols;
    for (int j = 0; j < n; ++j) tab[m][j] = -c[j];
    for (int j = n; j <= rhs2; ++j) tab[m][j] = Rat(0);
    for (int i = 0; i < m; ++i) {
        int bj = basis[i];
        Rat f = tab[m][bj];
        if (f != Rat(0)) {
            for (int j = 0; j <= rhs2; ++j) tab[m][j] = tab[m][j] - f * tab[i][j];
        }
    }

    // Phase II Bland's rule
    bool conv2 = false;
    for (int it = 0; it < 5000; ++it) {
        int enter = -1;
        for (int j = 0; j < n_p2_cols; ++j) {
            if (tab[m][j] < Rat(0)) { enter = j; break; }
        }
        if (enter < 0) { conv2 = true; break; }
        int leave = -1;
        Rat best_ratio;
        for (int i = 0; i < m; ++i) {
            if (tab[i][enter] > Rat(0)) {
                Rat ratio = tab[i][rhs2] / tab[i][enter];
                if (leave < 0 || ratio < best_ratio ||
                    (ratio == best_ratio && basis[i] < basis[leave])) {
                    leave = i;
                    best_ratio = ratio;
                }
            }
        }
        if (leave < 0) { std::cerr << "FATAL: Obstruction-box LP unbounded\n"; std::exit(94); }
        pivot_tab(tab, m + 1, rhs2 + 1, leave, enter);
        basis[leave] = enter;
    }
    if (!conv2) { std::cerr << "FATAL: Obstruction-box LP did not converge\n"; std::exit(94); }

    // Self-certify primal + dual optimality
    std::vector<Rat> x(n, Rat(0));
    for (int i = 0; i < m; ++i) {
        if (basis[i] < n) x[basis[i]] = tab[i][rhs2];
    }
    Rat p_obj(0);
    for (int j = 0; j < n; ++j) {
        if (x[j] < Rat(0)) { std::cerr << "FATAL: LP x < 0\n"; std::exit(95); }
        p_obj = p_obj + c[j] * x[j];
    }
    for (int i = 0; i < m; ++i) {
        Rat lhs(0);
        for (int j = 0; j < n; ++j) lhs = lhs + A[i][j] * x[j];
        if (lhs > b[i]) { std::cerr << "FATAL: LP primal infeasible\n"; std::exit(95); }
    }
    Rat d_obj(0);
    for (int i = 0; i < m; ++i) {
        Rat yi = tab[m][n + i];
        if (yi < Rat(0)) { std::cerr << "FATAL: LP dual y < 0\n"; std::exit(95); }
        d_obj = d_obj + yi * b[i];
    }
    for (int j = 0; j < n; ++j) {
        Rat lhs(0);
        for (int i = 0; i < m; ++i) lhs = lhs + A[i][j] * tab[m][n + i];
        if (lhs < c[j]) { std::cerr << "FATAL: LP dual infeasible\n"; std::exit(95); }
    }
    if (p_obj != d_obj || p_obj != tab[m][rhs2]) {
        std::cerr << "FATAL: LP strong duality mismatch\n";
        std::exit(95);
    }
    return p_obj;
}

// Compute exact [min, max] of sum_{v in f_subset} v over the 115/137 obstruction box:
//   K=137, T=115, X=Y=4, w=0, C=Cp=0, R,S in [0,3], D,Dp in [0,3], D<=R, Dp<=S,
//   h=35-D in [32,35], hp=35-Dp in [32,35], UI=U0=VG=V0=UIF=VGF=0, ZG=ZI=4, Z0=27,
//   UG=S-Dp, UGI=49-S+Dp, VI=R-D, VGI=49-R+D, X0=18+D, XF=i, plus MAIN+ELL+STRONGF+linking.
static std::pair<Rat, Rat> solve_obstruction_box_minmax(const std::vector<std::string>& f_subset,
                                                        bool enforce_F_avoids_XG) {
    // 12 nonnegative variables:
    // 0:D, 1:Dp, 2:R, 3:S, 4:p, 5:q, 6:o, 7:i(=XF), 8:j, 9:ZIF, 10:UGIF, 11:VGIF
    constexpr int NV = 12;
    std::vector<std::vector<Rat>> A;
    std::vector<Rat> b;
    auto add_le = [&](std::initializer_list<std::pair<int, i64>> terms, i64 rhs) {
        std::vector<Rat> row(NV, Rat(0));
        for (const auto& [idx, coeff] : terms) row[idx] = row[idx] + Rat(coeff);
        A.push_back(std::move(row));
        b.push_back(Rat(rhs));
    };

    // Obstruction-box bounds
    add_le({{0, 1}}, 3);                      // D <= 3
    add_le({{1, 1}}, 3);                      // Dp <= 3
    add_le({{2, 1}}, 3);                      // R <= 3
    add_le({{3, 1}}, 3);                      // S <= 3
    add_le({{0, 1}, {2, -1}}, 0);             // D - R <= 0  (a = 49+D-R <= v0 = 49)
    add_le({{1, 1}, {3, -1}}, 0);             // Dp - S <= 0 (ap = 49+Dp-S <= u = 49)

    // MAIN + ELL (e=1 since D<=3<4=Y, ell=4-D) + STRONGF
    add_le({{4, -1}}, -53);                   // p >= 53
    add_le({{4, 1}, {0, 1}}, 57);             // p + D <= 57
    add_le({{8, 1}, {0, 1}}, 8);              // j + D <= 8
    add_le({{5, 1}, {4, -1}}, -18);           // q - p <= -18  (closure of q < y+p-P)
    add_le({{7, 1}, {5, -1}}, 0);             // i - q <= 0
    if (enforce_F_avoids_XG) {
        add_le({{7, 1}, {0, -1}}, 18);        // i - D <= 18  (XF <= X0 = 18 + D)
    }
    add_le({{6, 1}}, 49);                     // o <= 49
    add_le({{4, 1}, {5, 1}, {6, 1}}, 137);    // p + q + o <= 137
    add_le({{4, 1}, {8, -1}}, 49);            // p - j <= 49  (UF <= u)
    add_le({{5, 1}, {7, -1}}, 31);            // q - i <= 31  (DF <= d0)
    // strongF.C11: 53 + i + j + o >= 115  => -i - j - o <= -62
    add_le({{7, -1}, {8, -1}, {6, -1}}, -62);
    // strongF.C10a: (106 + j) + (106 + D - R) + (q - i) >= 230 => -j - D + R - q + i <= -18
    add_le({{8, -1}, {0, -1}, {2, 1}, {5, -1}, {7, 1}}, -18);
    // strongF.C10o: (106 + j) + (57 + o) + (q - i) >= 230 => -j - o - q + i <= -67
    add_le({{8, -1}, {6, -1}, {5, -1}, {7, 1}}, -67);

    // F-atom linking constraints (with UI=U0=VG=V0=UIF=VGF=0, ZI=4, Z0=27, UG=S-Dp, UGI=49-S+Dp, VI=R-D, VGI=49-R+D)
    add_le({{9, 1}}, 4);                      // ZIF <= ZI = 4
    add_le({{9, 1}, {8, -1}}, 0);             // ZIF <= j
    add_le({{9, -1}, {8, 1}}, 27);            // j - ZIF <= Z0 = 27
    add_le({{10, 1}, {3, 1}, {1, -1}}, 49);   // UGIF + S - Dp <= 49 (UGIF <= UGI)
    add_le({{10, 1}, {4, -1}, {8, 1}}, 0);    // UGIF - p + j <= 0   (UGIF <= UF)
    add_le({{10, -1}, {4, 1}, {8, -1}, {3, -1}, {1, 1}}, 0); // p - j - UGIF - S + Dp <= 0 (UGIF >= UF - UG)
    add_le({{11, 1}, {2, 1}, {0, -1}}, 49);   // VGIF + R - D <= 49  (VGIF <= VGI)
    add_le({{11, 1}, {6, -1}}, 0);            // VGIF - o <= 0       (VGIF <= o)
    add_le({{11, -1}, {6, 1}, {2, -1}, {0, 1}}, 0); // o - VGIF - R + D <= 0 (VGIF >= o - VI)

    // Objective vector c for sum_{v in f_subset} v (UIF and VGF are identically 0 on the obstruction box)
    std::vector<Rat> c(NV, Rat(0));
    for (const auto& v : f_subset) {
        if (v == "XF")   c[7]  = c[7]  + Rat(1);
        else if (v == "ZIF")  c[9]  = c[9]  + Rat(1);
        else if (v == "UGIF") c[10] = c[10] + Rat(1);
        else if (v == "VGIF") c[11] = c[11] + Rat(1);
        // UIF, VGF == 0 everywhere on obstruction box -> coeff 0
    }
    std::vector<Rat> neg_c(NV, Rat(0));
    for (int k = 0; k < NV; ++k) neg_c[k] = -c[k];

    Rat max_v = solve_lp_max_exact(A, b, c);
    Rat min_v = -solve_lp_max_exact(A, b, neg_c);
    return {min_v, max_v};
}

struct T6PositivityRow {
    std::string family; // "forced_corner_16" or "unconditional_64"
    std::vector<std::string> zero_f_atoms;
    int live_vertices = 0;
    Rat max_load_193_162;
    Rat margin_193_162; // 162 - max_load_193_162
    bool excludes_193_162 = false;
    Rat max_load_B;
    Rat margin_B;       // 115 - max_load_B
    bool excludes_B = false;

    // Exact [min, max] slack (= value, since const=0, row is sum > 0) at all 6 A-B points
    std::vector<std::pair<Rat, Rat>> ab_minmax;
    // Exact [min, max] over the ENTIRE 115/137 obstruction box (both without & with F-avoids-XG)
    std::pair<Rat, Rat> box_system;
    std::pair<Rat, Rat> box_with_fx;
    bool violated_everywhere_box = false;
    bool violated_whole_AB = false;
    bool forced_pos_everywhere_box = false;
    std::string src;
    std::string one_line_verdict;
};

static std::pair<Rat, Rat> ab_point_sum_minmax(const ABPoint& pt, const std::vector<std::string>& atoms) {
    Rat lo(0), hi(0);
    for (const auto& v : atoms) {
        if (v == "XF") {
            lo = lo + pt.i_f;
            hi = hi + pt.i_f;
        } else {
            lo = lo + pt.sizes_minF.at(v);
            hi = hi + pt.sizes_maxF.at(v);
        }
    }
    return {lo, hi};
}

static std::vector<T6PositivityRow> build_t6_positivity_rows(
    const std::vector<AtomicRegion>& bcegif_zgi0,
    const AntichainTable& ac1,
    const ForcingAudit& fa193,
    const std::vector<ABPoint>& ab_pts) {

    std::vector<T6PositivityRow> rows;
    const auto& ptB = ab_pts.back();

    // Helper to evaluate a T6/1 sub-branch with dropped F-atoms
    auto eval_branch = [&](const std::string& family,
                           const std::vector<std::string>& zero_atoms,
                           const std::set<std::string>& extra_dropped) -> T6PositivityRow {
        T6PositivityRow r;
        r.family = family;
        r.zero_f_atoms = zero_atoms;

        std::set<std::string> dropped = extra_dropped;
        for (const auto& a : zero_atoms) dropped.insert(a);

        std::vector<AtomicRegion> sub_atoms;
        for (const auto& ar : bcegif_zgi0) {
            if (dropped.count(ar.name)) continue;
            sub_atoms.push_back(ar);
        }
        auto sub_inst = build_projected_instance(sub_atoms, {0,1,2,3,4,5}, 0u);
        auto sub_cov = enumerate_galois_covers(ac1, sub_inst.graph);
        auto sub_cr = check_cover(cover_to_spec("T6_pos_branch", sub_inst, ac1, sub_cov[0]));
        if (sub_cr.uncovered != 0) {
            std::cerr << "FATAL: T6 positivity branch cover invalid\n";
            std::exit(42);
        }
        r.live_vertices = sub_inst.graph.n;

        // Worst-case (maximum possible) 1-block load at (193,162) forced corner
        auto sz193 = fa193.forced_sizes;
        sz193["XF"] = dropped.count("XF") ? Rat(0) : fa193.forced_sizes.at("X0");
        sz193["X0_noF"] = fa193.forced_sizes.at("X0") - sz193["XF"];
        sz193["ZIF"] = dropped.count("ZIF") ? Rat(0) : fa193.forced_sizes.at("ZI");
        sz193["UGIF"] = dropped.count("UGIF") ? Rat(0) : fa193.forced_sizes.at("UGI");
        sz193["UGI_noF"] = fa193.forced_sizes.at("UGI") - sz193["UGIF"];
        sz193["VGIF"] = dropped.count("VGIF") ? Rat(0) : fa193.forced_sizes.at("VGI");
        sz193["UIF"] = Rat(0);
        sz193["VGF"] = Rat(0);
        r.max_load_193_162 = eval_cover_minmax_load(sub_inst, ac1, sub_cov[0], sz193);
        r.margin_193_162 = Rat(162) - r.max_load_193_162;
        r.excludes_193_162 = (r.max_load_193_162 <= Rat(162));

        // Worst-case 1-block load at Point B (137, 115)
        auto szB = ptB.sizes_maxF;
        for (const auto& a : dropped) szB[a] = Rat(0);
        szB["X0_noF"] = ptB.X0 - szB["XF"];
        szB["UGI_noF"] = ptB.UGI - szB["UGIF"];
        r.max_load_B = eval_cover_minmax_load(sub_inst, ac1, sub_cov[0], szB);
        r.margin_B = Rat(115) - r.max_load_B;
        r.excludes_B = (r.max_load_B <= Rat(115));

        // Exact [min, max] at all 6 A-B points
        r.ab_minmax.reserve(ab_pts.size());
        bool viol_all_ab = true;
        for (const auto& pt : ab_pts) {
            auto mm = ab_point_sum_minmax(pt, zero_atoms);
            r.ab_minmax.push_back(mm);
            if (mm.second > Rat(0)) viol_all_ab = false;
        }
        r.violated_whole_AB = (!zero_atoms.empty()) && viol_all_ab;

        // Exact self-certified LP [min, max] over the ENTIRE 115/137 obstruction box
        r.box_system = solve_obstruction_box_minmax(zero_atoms, false);
        r.box_with_fx = solve_obstruction_box_minmax(zero_atoms, true);
        r.violated_everywhere_box = (!zero_atoms.empty()) && (r.box_system.second <= Rat(0));
        r.forced_pos_everywhere_box = (r.box_system.first > Rat(0));

        std::string zjoin;
        for (size_t k = 0; k < zero_atoms.size(); ++k) { if (k) zjoin += "+"; zjoin += zero_atoms[k]; }
        if (zjoin.empty()) zjoin = "NONE";
        r.src = "T6_1." + family + "[zero=" + zjoin + "]";

        if (!(r.excludes_193_162 || r.excludes_B)) {
            r.one_line_verdict = "NO_IMPLICATION: sub-branch does not exclude (max_load > T); no positivity row implied.";
        } else if (r.violated_everywhere_box) {
            r.one_line_verdict = "CANDIDATE_BARRIER_BREAKER: violated everywhere on 115/137 obstruction box (max <= 0)!";
        } else if (r.forced_pos_everywhere_box) {
            r.one_line_verdict = "DEAD_FOR_BARRIER: implied row holds strictly everywhere on 115/137 obstruction box (min=" +
                                 r.box_system.first.str() + " > 0) and on all A-B mixes.";
        } else {
            r.one_line_verdict = "DEAD_FOR_BARRIER: satisfiable on 115/137 obstruction box (max=" +
                                 r.box_system.second.str() + " > 0).";
        }
        return r;
    };

    // (1) All 16 sub-branches over {XF, ZIF, UGIF, VGIF} at forced corner (UI = VG = 0 => UIF = VGF = 0)
    const std::array<std::string, 4> f4 = {"XF", "ZIF", "UGIF", "VGIF"};
    for (u32 m = 0; m < 16u; ++m) {
        std::vector<std::string> za;
        for (int k = 0; k < 4; ++k) if ((m >> k) & 1u) za.push_back(f4[k]);
        rows.push_back(eval_branch("forced_corner_16", za, {"UIF", "VGF"}));
    }

    // (2) Unconditional minimal excluding positivity rows over all 64 subsets of {XF, ZIF, UIF, UGIF, VGF, VGIF}
    //     (without pre-dropping UIF, VGF): collect every subset whose T6/1 cover excludes at (193,162) or B
    const std::array<std::string, 6> f6 = {"XF", "ZIF", "UIF", "UGIF", "VGF", "VGIF"};
    for (u32 m = 1; m < 64u; ++m) {
        std::vector<std::string> za;
        for (int k = 0; k < 6; ++k) if ((m >> k) & 1u) za.push_back(f6[k]);
        auto r = eval_branch("unconditional_64", za, {});
        if (r.excludes_193_162 || r.excludes_B) {
            rows.push_back(std::move(r));
        }
    }

    // Rank: violated_everywhere_box desc, violated_whole_AB desc, excludes_193_162 desc,
    //       box_system.first asc, margin_193_162 desc, zero_f_atoms.size() asc
    std::sort(rows.begin(), rows.end(), [](const T6PositivityRow& a, const T6PositivityRow& b) {
        if (a.violated_everywhere_box != b.violated_everywhere_box) return a.violated_everywhere_box > b.violated_everywhere_box;
        if (a.violated_whole_AB != b.violated_whole_AB) return a.violated_whole_AB > b.violated_whole_AB;
        bool ea = a.excludes_193_162 || a.excludes_B;
        bool eb = b.excludes_193_162 || b.excludes_B;
        if (ea != eb) return ea > eb;
        if (a.family != b.family) return a.family < b.family;
        if (a.box_system.first != b.box_system.first) return a.box_system.first < b.box_system.first;
        if (a.zero_f_atoms.size() != b.zero_f_atoms.size()) return a.zero_f_atoms.size() < b.zero_f_atoms.size();
        if (a.margin_193_162 != b.margin_193_162) return a.margin_193_162 > b.margin_193_162;
        return a.src < b.src;
    });
    return rows;
}

static void write_t6_positivity_rows_json(const std::string& path,
                                          const std::vector<T6PositivityRow>& rows,
                                          const std::vector<ABPoint>& ab_pts) {
    std::ofstream ofs(path);
    if (!ofs) {
        std::cerr << "FATAL: cannot open " << path << "\n";
        std::exit(52);
    }
    int n_excl_16 = 0, n_excl_64 = 0, n_cand_box = 0, n_cand_ab = 0;
    for (const auto& r : rows) {
        if (r.excludes_193_162 || r.excludes_B) {
            if (r.family == "forced_corner_16") n_excl_16++;
            else n_excl_64++;
            if (r.violated_everywhere_box) n_cand_box++;
            if (r.violated_whole_AB) n_cand_ab++;
        }
    }

    ofs << "{\n";
    ofs << "  \"schema\": \"t6-positivity-rows\",\n";
    ofs << "  \"row_convention\": \"sum(coeffs[v]*v) + const >= 0 (strict=true means > 0), matching src/exactlp/exact_lp.py\",\n";
    ofs << "  \"obstruction_box_115_137\": \"K=137, T=115, X=Y=4, w=0, C=Cp=0, R,S in [0,3], D,Dp in [0,3], D<=R, Dp<=S, h,hp in [32,35], s in [92,101], plus MAIN+ELL+STRONGF\",\n";
    ofs << "  \"summary\": {\n";
    ofs << "    \"forced_corner_16_branches_total\": 16,\n";
    ofs << "    \"forced_corner_16_excluding_rows\": " << n_excl_16 << ",\n";
    ofs << "    \"unconditional_64_excluding_rows\": " << n_excl_64 << ",\n";
    ofs << "    \"rows_violated_everywhere_on_obstruction_box\": " << n_cand_box << ",\n";
    ofs << "    \"rows_violated_on_whole_AB_segment\": " << n_cand_ab << ",\n";
    ofs << "    \"any_barrier_breaking_t6_row\": " << ((n_cand_box > 0 || n_cand_ab > 0) ? "true" : "false") << "\n";
    ofs << "  },\n";
    ofs << "  \"new_f_atom_variables\": {\n";
    ofs << "    \"XF\": \"|B cap E cap F| = |(X \\\\ G) cap F| (equals chain_system.py variable i; F avoids XG)\",\n";
    ofs << "    \"ZIF\": \"|(C cap E \\\\ B) cap I cap F| = |ZI cap F| (F avoids ZG and ZGI = empty)\",\n";
    ofs << "    \"UIF\": \"|(C \\\\ (B u E)) cap (I \\\\ G) cap F| = |UI cap F|\",\n";
    ofs << "    \"UGIF\": \"|(C \\\\ (B u E)) cap G cap I cap F| = |UGI cap F|\",\n";
    ofs << "    \"VGF\": \"|(E \\\\ (B u C)) cap (G \\\\ I) cap F| = |VG cap F|\",\n";
    ofs << "    \"VGIF\": \"|(E \\\\ (B u C)) cap G cap I cap F| = |VGI cap F|\"\n";
    ofs << "  },\n";

    // Exact exact_lp.py linking rows tying new F-atom variables to chain_system.py variables
    ofs << "  \"f_atom_linking_rows\": [\n";
    const std::vector<std::string> link_rows = {
        "{\"coeffs\":{\"XF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.XF>=0\"}",
        "{\"coeffs\":{\"X0\":1,\"XF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.XF<=X0\"}",
        "{\"coeffs\":{\"XF\":1,\"i\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.XF>=i\"}",
        "{\"coeffs\":{\"i\":1,\"XF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.XF<=i\"}",
        "{\"coeffs\":{\"ZIF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.ZIF>=0\"}",
        "{\"coeffs\":{\"ZI\":1,\"ZIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.ZIF<=ZI\"}",
        "{\"coeffs\":{\"j\":1,\"ZIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.ZIF<=j\"}",
        "{\"coeffs\":{\"ZIF\":1,\"Z0\":1,\"j\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.ZIF>=j-Z0\"}",
        "{\"coeffs\":{\"UIF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UIF>=0\"}",
        "{\"coeffs\":{\"UI\":1,\"UIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UIF<=UI\"}",
        "{\"coeffs\":{\"UGIF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UGIF>=0\"}",
        "{\"coeffs\":{\"UGI\":1,\"UGIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UGIF<=UGI\"}",
        "{\"coeffs\":{\"p\":1,\"j\":-1,\"UGIF\":-1,\"UIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UGIF+UIF<=p-j\"}",
        "{\"coeffs\":{\"UGIF\":1,\"UG\":1,\"UI\":1,\"U0\":1,\"p\":-1,\"j\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.UGIF>=p-j-UG-UI-U0\"}",
        "{\"coeffs\":{\"VGF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGF>=0\"}",
        "{\"coeffs\":{\"VG\":1,\"VGF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGF<=VG\"}",
        "{\"coeffs\":{\"VGIF\":1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGIF>=0\"}",
        "{\"coeffs\":{\"VGI\":1,\"VGIF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGIF<=VGI\"}",
        "{\"coeffs\":{\"o\":1,\"VGIF\":-1,\"VGF\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGIF+VGF<=o\"}",
        "{\"coeffs\":{\"VGIF\":1,\"VG\":1,\"VI\":1,\"V0\":1,\"o\":-1},\"const\":0,\"strict\":false,\"src\":\"F_atom.VGIF>=o-VG-VI-V0\"}"
    };
    for (size_t i = 0; i < link_rows.size(); ++i) {
        ofs << "    " << link_rows[i] << (i + 1 < link_rows.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";

    // Ranked T6/1 positivity rows (exactlp row dict + margins + A-B slacks + obstruction box [min,max])
    ofs << "  \"rows\": [\n";
    for (size_t i = 0; i < rows.size(); ++i) {
        const auto& r = rows[i];
        ofs << "    {\"rank\":" << (i + 1)
            << ",\"family\":\"" << r.family << "\""
            << ",\"excludes_193_162\":" << (r.excludes_193_162 ? "true" : "false")
            << ",\"excludes_B\":" << (r.excludes_B ? "true" : "false")
            << ",\"live_vertices\":" << r.live_vertices
            << ",\"max_load_193_162\":\"" << r.max_load_193_162.str() << "\""
            << ",\"margin_193_162\":\"" << r.margin_193_162.str() << "\""
            << ",\"max_load_B\":\"" << r.max_load_B.str() << "\""
            << ",\"margin_B\":\"" << r.margin_B.str() << "\""
            << ",\"row\":{\"coeffs\":{";
        for (size_t k = 0; k < r.zero_f_atoms.size(); ++k) {
            if (k) ofs << ",";
            ofs << "\"" << r.zero_f_atoms[k] << "\":1";
        }
        ofs << "},\"const\":0,\"strict\":true,\"src\":\"" << r.src << "\"}"
            << ",\"ab_slacks_minmax\":{";
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            if (pi) ofs << ",";
            ofs << "\"" << ab_pts[pi].label << "\":[\"" << r.ab_minmax[pi].first.str()
                << "\",\"" << r.ab_minmax[pi].second.str() << "\"]";
        }
        ofs << "},\"obstruction_box_system_minmax\":[\"" << r.box_system.first.str()
            << "\",\"" << r.box_system.second.str() << "\"]"
            << ",\"obstruction_box_with_F_avoids_XG_minmax\":[\"" << r.box_with_fx.first.str()
            << "\",\"" << r.box_with_fx.second.str() << "\"]"
            << ",\"violated_everywhere_on_obstruction_box\":" << (r.violated_everywhere_box ? "true" : "false")
            << ",\"violated_on_whole_AB\":" << (r.violated_whole_AB ? "true" : "false")
            << ",\"forced_positive_everywhere_on_obstruction_box\":" << (r.forced_pos_everywhere_box ? "true" : "false")
            << ",\"verdict\":\"" << json_escape(r.one_line_verdict) << "\"}"
            << (i + 1 < rows.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n";
    ofs << "}\n";
}
// ============================================================================
// Section 8: Positive Controls & 18 Genuine Fail-Closed Negative Controls
// ============================================================================

static CoverSpec build_ref_star_halfsplits() {
    CoverSpec s{"C01_Star_HalfSplits", 3, 4, {}, {}};
    for (u32 t = 0; t < 7; ++t) {
        s.valid_types.push_back(t);
        bool a = bit(t, 0), b = bit(t, 1), c = bit(t, 2);
        if ((a && b) || (b && !a && !c)) s.options[t] = {bmask({1, 2}), bmask({3, 4})};
        else if ((b && c) || (c && !a && !b)) s.options[t] = {bmask({1, 3}), bmask({2, 4})};
        else if ((a && c) || (a && !b && !c)) s.options[t] = {bmask({1, 4}), bmask({2, 3})};
        else s.options[t] = {0u};
    }
    return s;
}

static CoverSpec build_ref_star_centralarms() {
    CoverSpec s{"C02_Star_CentralArms", 3, 4, {}, {}};
    for (u32 t = 0; t < 7; ++t) {
        s.valid_types.push_back(t);
        bool a = bit(t, 0), b = bit(t, 1), c = bit(t, 2);
        if (a && b) s.options[t] = {bmask({1, 2, 3}), bmask({1, 4})};
        else if (b && c) s.options[t] = {bmask({1, 2, 3}), bmask({2, 4})};
        else if (a && c) s.options[t] = {bmask({1, 2, 3}), bmask({3, 4})};
        else if (c && !a && !b) s.options[t] = {bmask({1})};
        else if (a && !b && !c) s.options[t] = {bmask({2})};
        else if (b && !a && !c) s.options[t] = {bmask({3})};
        else s.options[t] = {0u};
    }
    return s;
}

static CoverSpec build_ref_charge_A() {
    CoverSpec s;
    s.name = "C13_StrengthenedCharge_CoverA";
    s.n_edges = 5;
    s.n_blocks = 2;
    auto atoms = build_charge_regions();
    for (const auto& ar : atoms) {
        u32 t = ar.raw_mask;
        s.valid_types.push_back(t);
        bool b = bit(t, 0), c = bit(t, 1), e = bit(t, 2), g = bit(t, 3), w = bit(t, 4);
        bool inY = b && c && !e;
        bool inVG = e && !b && !c && g;
        bool inZG = c && e && !b && g;
        bool inDW = b && !c && !e && w;
        bool inYW = inY && w;
        bool inXG = b && e && !c && g;
        bool inZW = c && e && !b && w;
        if (inDW) {
            s.options[t] = {bmask({1}), bmask({2})};
        } else {
            u32 m = 0;
            if (inY || inVG || inZG) m |= bmask({1});
            if (inYW || inXG || inZW || inZG) m |= bmask({2});
            s.options[t] = {m};
        }
    }
    return s;
}

static CoverSpec build_ref_charge_B(bool drop_ZG_from_B1 = false) {
    CoverSpec s;
    s.name = "C14_StrengthenedCharge_CoverB";
    s.n_edges = 5;
    s.n_blocks = 2;
    auto atoms = build_charge_regions();
    for (const auto& ar : atoms) {
        u32 t = ar.raw_mask;
        s.valid_types.push_back(t);
        bool b = bit(t, 0), c = bit(t, 1), e = bit(t, 2), g = bit(t, 3), w = bit(t, 4);
        bool inY = b && c && !e;
        bool inVG = e && !b && !c && g;
        bool inZG = c && e && !b && g;
        bool inDW = b && !c && !e && w;
        bool inYW = inY && w;
        bool inXG = b && e && !c && g;
        bool inZW = c && e && !b && w;
        u32 m = 0;
        if (inY || inVG || (!drop_ZG_from_B1 && inZG) || inDW) m |= bmask({1});
        if (inYW || inXG || inZW) m |= bmask({2});
        s.options[t] = {m};
    }
    return s;
}

static CoverSpec build_ref_pivot(bool drop_M_from_B3 = false) {
    CoverSpec s;
    s.name = "C15_Pivot";
    s.n_edges = 4;
    s.n_blocks = 3;
    auto atoms = build_pivot_regions();
    for (const auto& ar : atoms) {
        u32 t = ar.raw_mask;
        s.valid_types.push_back(t);
        bool b = bit(t, 0), e = bit(t, 1), a = bit(t, 2), w = bit(t, 3);
        bool inX = b && e;
        bool inM = b && !e && a;
        bool inN1 = !b && e && a;
        bool inB1 = b && !e && !a;
        bool inO = !b && !e && a;
        bool inErem = !b && e && !(a && w);
        if (inX) s.options[t] = {bmask({2}), bmask({1, 3})};
        else if (inN1 && !w) s.options[t] = {bmask({1, 2}), bmask({1, 3})};
        else if (inErem) s.options[t] = {bmask({2}), bmask({3})};
        else {
            u32 m = 0;
            if (inN1 && w) m |= bmask({1, 2});
            if (inB1) m |= bmask({1});
            if (inM) m |= drop_M_from_B3 ? bmask({2}) : bmask({2, 3});
            if (inO && w) m |= bmask({2, 3});
            s.options[t] = {m};
        }
    }
    return s;
}

struct NegCtrlRecord {
    std::string id;
    std::string description;
    u64 pairs_checked = 0;
    u64 assignments_checked = 0;
    u64 uncovered = 0;
    u32 first_bad_t1 = 0;
    u32 first_bad_t2 = 0;
    bool rejected = false;
};

static std::vector<NegCtrlRecord> run_negative_controls(
    const AntichainTable& ac1, const AntichainTable& ac2, const AntichainTable& ac3, const AntichainTable& ac4,
    const ProjectedInstance& t5_base, const CoverVec& t5_best_cover,
    const ProjectedInstance& t4_bcgi, const CoverVec& t4_bcgi_best,
    const ProjectedInstance& t4_begi, const CoverVec& t4_begi_best,
    const ProjectedInstance& t4_cegi, const CoverVec& t4_cegi_best,
    const ProjectedInstance& t6_base, const CoverVec& t6_best,
    const ProjectedInstance& bgi_inst, const CoverVec& bgi_best,
    const ABPoint& ptA, const ABPoint& ptB) {

    std::vector<NegCtrlRecord> recs;
    auto push_nc = [&](const std::string& id, const std::string& desc, const CoverResult& cr) {
        NegCtrlRecord nr;
        nr.id = id;
        nr.description = desc;
        nr.pairs_checked = cr.pairs_checked;
        nr.assignments_checked = cr.assignments_checked;
        nr.uncovered = cr.uncovered;
        nr.first_bad_t1 = cr.first_bad_t1;
        nr.first_bad_t2 = cr.first_bad_t2;
        nr.rejected = (cr.uncovered > 0);
        recs.push_back(std::move(nr));
    };

    auto find_pm_by_name = [](const ProjectedInstance& inst, const std::string& nm) -> u32 {
        for (const auto& ar : inst.surviving_atoms) {
            if (ar.name == nm) return project_mask(ar.raw_mask, inst.anchor_bits);
        }
        std::cerr << "FATAL: missing region " << nm << " in negative control\n";
        std::exit(98);
    };

    const u32 pm_XG = find_pm_by_name(t5_base, "XG");
    const u32 pm_YI = find_pm_by_name(t5_base, "YI");
    const u32 pm_ZG = find_pm_by_name(t5_base, "ZG");
    const u32 pm_X0 = find_pm_by_name(t5_base, "X0");
    const u32 pm_UI = find_pm_by_name(t5_base, "UI");
    const u32 pm_VG = find_pm_by_name(t5_base, "VG");

    // NC01: T5/2 drop lowest active block from XG
    {
        CoverSpec sp = cover_to_spec("NC01", t5_base, ac2, t5_best_cover);
        for (auto& m : sp.options[pm_XG]) if (m != 0u) m &= ~(1u << __builtin_ctz(m));
        push_nc("NC01_T5_drop_XG_block", "Drop one active block from XG in T5/2 minimal cover", check_cover(sp));
    }
    // NC02: T5/2 drop highest active block from YI
    {
        CoverSpec sp = cover_to_spec("NC02", t5_base, ac2, t5_best_cover);
        for (auto& m : sp.options[pm_YI]) if (m != 0u) m &= ~(1u << (31 - __builtin_clz(m)));
        push_nc("NC02_T5_drop_YI_block", "Drop one active block from YI in T5/2 minimal cover", check_cover(sp));
    }
    // NC03: T5/2 delete XG from all blocks
    {
        CoverSpec sp = cover_to_spec("NC03", t5_base, ac2, t5_best_cover);
        sp.options[pm_XG] = {0u};
        push_nc("NC03_T5_delete_XG", "Delete XG from all blocks in T5/2 cover", check_cover(sp));
    }
    // NC04: T5/2 swap UI={1} and XG={2}
    {
        CoverSpec sp = cover_to_spec("NC04", t5_base, ac2, t5_best_cover);
        sp.options[pm_UI] = {bmask({1})};
        sp.options[pm_XG] = {bmask({2})};
        sp.options[pm_VG] = {bmask({2})};
        push_nc("NC04_T5_swap_UI_XG_blocks", "Assign UI={1} and XG={2} in T5/2 cover", check_cover(sp));
    }
    // NC05: Claim ZGI=empty while ZGI and D0 are live in T5/2
    {
        CoverSpec sp = cover_to_spec("NC05", t5_base, ac2, t5_best_cover);
        u32 pm_ZGI = (1u << 1) | (1u << 2) | (1u << 3) | (1u << 4);
        sp.valid_types.push_back(pm_ZGI);
        sp.options[pm_ZGI] = {bmask({1, 2})};
        push_nc("NC05_T5_false_ZGI_empty", "Apply ZGI=empty T5/2 cover when ZGI and D0 are live", check_cover(sp));
    }
    // NC06: Hand-derived §2.3 omission bug: treat ZG as partnerless ({0}) while ZG is live
    {
        CoverSpec sp = cover_to_spec("NC06", t5_base, ac2, t5_best_cover);
        sp.options[pm_ZG] = {0u};
        push_nc("NC06_T5_omit_ZG_partner", "Omit ZG (testing YI-ZG hitting pair missing from hand list)", check_cover(sp));
    }
    // NC07: Leave X0 uncovered ({0}) while UGI is live in T5/2
    {
        CoverSpec sp = cover_to_spec("NC07", t5_base, ac2, t5_best_cover);
        sp.options[pm_X0] = {0u};
        push_nc("NC07_T5_false_UGI_empty", "Leave X0 uncovered ({0}) while UGI is live in T5/2", check_cover(sp));
    }
    // NC08: T4/3 {B,C,G,I} drop one active block from YI (BCI)
    {
        CoverSpec sp = cover_to_spec("NC08", t4_bcgi, ac3, t4_bcgi_best);
        u32 pm_BCI = (1u << 0) | (1u << 1) | (1u << 3);
        for (auto& m : sp.options[pm_BCI]) if (m != 0u) m &= ~(1u << __builtin_ctz(m));
        push_nc("NC08_T4_BCGI_drop_YI_block", "Drop one block from YI (BCI) in T4/3 {B,C,G,I} best cover", check_cover(sp));
    }
    // NC09: T4/3 {B,E,G,I} drop one active block from XG (BEG)
    {
        CoverSpec sp = cover_to_spec("NC09", t4_begi, ac3, t4_begi_best);
        u32 pm_BEG = (1u << 0) | (1u << 1) | (1u << 2);
        for (auto& m : sp.options[pm_BEG]) if (m != 0u) m &= ~(1u << (31 - __builtin_clz(m)));
        push_nc("NC09_T4_BEGI_drop_XG_block", "Drop one active block from XG (BEG) in T4/3 {B,E,G,I} cover", check_cover(sp));
    }
    // NC10: T4/3 {C,E,G,I} claim ZGI=empty while ZGI (full mask) is live
    {
        CoverSpec sp = cover_to_spec("NC10", t4_cegi, ac3, t4_cegi_best);
        sp.valid_types.push_back(15u);
        sp.options[15u] = {bmask({1, 2, 3})};
        push_nc("NC10_T4_CEGI_false_ZGI_empty", "Add live ZGI (full mask) to T4/3 {C,E,G,I} cover (uncovered vs E0)", check_cover(sp));
    }
    // NC11: T4/3 {C,E,G,I} delete Z0 (CE)
    {
        CoverSpec sp = cover_to_spec("NC11", t4_cegi, ac3, t4_cegi_best);
        u32 pm_CE = (1u << 0) | (1u << 1);
        sp.options[pm_CE] = {0u};
        push_nc("NC11_T4_CEGI_delete_Z0", "Delete Z0 (CE) from T4/3 {C,E,G,I} best cover", check_cover(sp));
    }
    // NC12: T6/1 drop VGF from Block 1
    {
        CoverSpec sp = cover_to_spec("NC12", t6_base, ac1, t6_best);
        u32 pm_VGF = (1u << 2) | (1u << 3) | (1u << 5);
        sp.options[pm_VGF] = {0u};
        push_nc("NC12_T6_drop_VGF", "Drop VGF from Block 1 in T6/1 cover", check_cover(sp));
    }
    // NC13: T6/1 apply ZGI=empty cover while ZGI and DF are live
    {
        CoverSpec sp = cover_to_spec("NC13", t6_base, ac1, t6_best);
        u32 pm_ZGI = (1u << 1) | (1u << 2) | (1u << 3) | (1u << 4);
        sp.valid_types.push_back(pm_ZGI);
        sp.options[pm_ZGI] = {0u};
        push_nc("NC13_T6_false_ZGI_empty", "Apply ZGI=empty T6/1 cover while ZGI and DF are live", check_cover(sp));
    }
    // NC14: Positive control mutations: Charge B drop ZG from B1 AND Pivot drop M from B3
    {
        auto r_ch = check_cover(build_ref_charge_B(true));
        auto r_pv = check_cover(build_ref_pivot(true));
        CoverResult comb;
        comb.pairs_checked = r_ch.pairs_checked + r_pv.pairs_checked;
        comb.assignments_checked = r_ch.assignments_checked + r_pv.assignments_checked;
        comb.uncovered = (r_ch.uncovered > 0 && r_pv.uncovered > 0) ? (r_ch.uncovered + r_pv.uncovered) : 0;
        comb.first_bad_t1 = r_ch.first_bad_t1;
        comb.first_bad_t2 = r_ch.first_bad_t2;
        push_nc("NC14_controls_chargeB_and_pivot_mutated",
                "Drop ZG from B1 in Strengthened Charge B and M from B3 in Pivot", comb);
    }
    // NC15: Good triple (B,G,I) 4-block cover: drop one active block from GI (0b110)
    {
        CoverSpec sp = cover_to_spec("NC15", bgi_inst, ac4, bgi_best);
        u32 pm_GI = (1u << 1) | (1u << 2);
        for (auto& m : sp.options[pm_GI]) if (m != 0u) m &= ~(1u << __builtin_ctz(m));
        push_nc("NC15_BGI_4block_drop_GI_block",
                "Drop one active block from GI (0b110) in (B,G,I) 4-block minimal cover", check_cover(sp));
    }
    // NC16: Good triple (B,G,I) inject full mask 0b111 AND reject UGI=0 by forcing row (F1)
    {
        CoverSpec sp = cover_to_spec("NC16", bgi_inst, ac4, bgi_best);
        sp.valid_types.push_back(7u);
        sp.options[7u] = {bmask({1, 2, 3, 4})};
        auto cr = check_cover(sp);
        bool f1_rejected = !check_forcing_rows_feasible(
            193, 162, Rat(119, 21), Rat(119, 21), Rat(0), Rat(0),
            Rat(1, 21), Rat(0), Rat(89, 21), Rat(89, 21), Rat(0), Rat(1361, 21));
        if (!f1_rejected) cr.uncovered = 0;
        push_nc("NC16_BGI_full_mask_and_F1_UGI_zero_rejected",
                "Inject full mask 0b111 into (B,G,I) cover AND reject UGI=0 by forcing row (F1)", cr);
    }
    // NC17: T4/3 {C,E,G,I} drop one active block from UGI (CGI, mask 0b1101) AND confirm Point A violates F-avoids-XG (i=16>10=X0)
    {
        CoverSpec sp = cover_to_spec("NC17", t4_cegi, ac3, t4_cegi_best);
        u32 pm_CGI = (1u << 0) | (1u << 2) | (1u << 3);
        for (auto& m : sp.options[pm_CGI]) if (m != 0u) m &= ~(1u << __builtin_ctz(m));
        auto cr = check_cover(sp);
        if (!(!ptA.f_avoids_xg_ok && ptB.f_avoids_xg_ok)) cr.uncovered = 0;
        push_nc("NC17_T4_CEGI_drop_UGI_and_PtA_F_avoids_XG_check",
                "Drop active block from UGI in T4/3 {C,E,G,I} AND verify Point A violates F-avoids-XG while Point B satisfies it", cr);
    }
    // NC18: T4/3 {B,C,G,I} swap CGI (0b1110) and BG (0b0101) to disjoint blocks {1} and {2}
    {
        CoverSpec sp = cover_to_spec("NC18", t4_bcgi, ac3, t4_bcgi_best);
        u32 pm_CGI = (1u << 1) | (1u << 2) | (1u << 3);
        u32 pm_BG  = (1u << 0) | (1u << 2);
        sp.options[pm_CGI] = {bmask({1})};
        sp.options[pm_BG]  = {bmask({2})};
        push_nc("NC18_T4_BCGI_disjoint_CGI_BG",
                "Assign CGI={1} and BG={2} in T4/3 {B,C,G,I} cover (breaks CGI-BG hitting pair)", check_cover(sp));
    }

    return recs;
}
// ============================================================================
// Section 9: Sweep Engine, A-B Segment Filter, T5/2 Death & Main
// ============================================================================

struct BranchSummary {
    u32 rep_zero_mask = 0;
    int branch_count = 0;
    int n_live_vertices = 0;
    int n_covers = 0;
    int best_cover_idx = -1;
    std::vector<std::string> live_names;
    Rat load_193_162;
    Rat load_193_162_egimax;
    Rat load_137_115_raw;
    Rat load_137_115_scaled;
    std::string best_entry_json;
};

struct TestSweepStats {
    std::string test_name;
    std::vector<std::string> anchors;
    int n_blocks = 0;
    int distinct_graphs = 0;
    u64 unique_covers_enumerated = 0;
    u64 total_pairs_checked = 0;
    u64 total_assignments_checked = 0;
    u64 total_uncovered = 0;
    bool any_excludes_193_162 = false;
    bool any_excludes_193_162_realizable = false;
    Rat best_overall_193_162 = Rat(1000000);
    Rat best_realizable_193_162 = Rat(1000000);
    Rat best_realizable_193_162_egimax = Rat(1000000);
    Rat best_realizable_137_115_raw = Rat(1000000);
    Rat best_realizable_137_115_scaled = Rat(1000000);
    Rat best_corner_193_162 = Rat(1000000);
    Rat best_corner_137_115_raw = Rat(1000000);
    Rat best_corner_137_115_scaled = Rat(1000000);
    std::string base_best_entry_json;
    std::string corner_best_entry_json;
    std::vector<BranchSummary> regimes;
    ProjectedInstance base_inst;
    CoverVec base_best_cover{};

    // A-B segment summary for this test
    u64 ab_realizable_covers_checked = 0;
    u64 ab_realizable_violated_whole_AB = 0;
    u64 ab_realizable_violated_at_B = 0;
    u64 ab_realizable_violated_any_pt = 0;
    u64 ab_hypothetical_violated_whole_AB = 0;
    u64 ab_hypothetical_violated_at_B = 0;
    Rat ab_min_slack_B_realizable = Rat(1000000);
    Rat ab_min_norm_slack_B_realizable = Rat(1000000);
    Rat ab_min_slack_A_realizable = Rat(1000000);
};

static std::vector<std::string> mask_to_zero_names(u32 zmask) {
    std::vector<std::string> out;
    for (int i = 0; i < 10; ++i) {
        if ((zmask >> i) & 1u) out.push_back(ZERO_SUBSET[i]);
    }
    return out;
}

static ABCoverEval evaluate_cover_on_ab_points(const std::string& test_name,
                                               const std::vector<std::string>& anchors,
                                               const ProjectedInstance& inst,
                                               const AntichainTable& ac,
                                               const CoverVec& cv,
                                               int cover_idx,
                                               u32 rel_z,
                                               bool is_t6_f_lattice,
                                               const std::vector<ABPoint>& ab_pts,
                                               const std::vector<VertexWeights>& ab_vws,
                                               bool emit_json) {
    ABCoverEval ev;
    ev.test_name = test_name;
    ev.n_blocks = ac.n_blocks;
    ev.zero_mask = rel_z;
    ev.realizable_at_A = ((rel_z & ~ab_pts.front().actual_zero_subset_mask) == 0u);
    ev.realizable_at_B = ((rel_z & ~ab_pts.back().actual_zero_subset_mask) == 0u);
    ev.realizable_on_AB = ev.realizable_at_A && ev.realizable_at_B;
    ev.cover_idx = cover_idx;
    ev.loads.resize(ab_pts.size());
    ev.slacks.resize(ab_pts.size());
    ev.norm_slacks.resize(ab_pts.size());

    bool all_viol = true;
    for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
        Rat m = eval_cover_minmax_load_vw(ab_vws[pi], ac, cv);
        Rat sl = m - ab_pts[pi].T;
        ev.loads[pi] = m;
        ev.slacks[pi] = sl;
        ev.norm_slacks[pi] = sl / ab_pts[pi].K;
        if (sl > Rat(0)) all_viol = false;
    }
    ev.violated_at_A = (ev.slacks.front() <= Rat(0));
    ev.violated_at_B = (ev.slacks.back() <= Rat(0));
    ev.violated_on_whole_AB = all_viol;

    if (emit_json) {
        CoverResult cr = check_cover(cover_to_spec(test_name, inst, ac, cv));
        if (cr.uncovered != 0) {
            std::cerr << "FATAL: invalid cover in AB eval " << test_name << "\n";
            std::exit(40);
        }
        auto znames = mask_to_zero_names(rel_z);
        std::ostringstream ex;
        ex << "\"realizable_on_AB\":" << (ev.realizable_on_AB ? "true" : "false")
           << ",\"realizable_at_B\":" << (ev.realizable_at_B ? "true" : "false")
           << ",\"violated_on_whole_AB\":" << (ev.violated_on_whole_AB ? "true" : "false")
           << ",\"violated_at_B\":" << (ev.violated_at_B ? "true" : "false")
           << ",\"ab_slacks\":{";
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            if (pi) ex << ",";
            ex << "\"" << ab_pts[pi].label << "\":\"" << ev.slacks[pi].str() << "\"";
        }
        ex << "}";
        ev.cover_json = format_cover_entry_json(
            test_name, anchors, ac.n_blocks, znames, inst, ac, cv, cr, is_t6_f_lattice, ex.str());
    }
    return ev;
}

static TestSweepStats run_test_sweep(const std::string& test_name,
                                     const std::vector<std::string>& anchors,
                                     const std::vector<AtomicRegion>& all_atoms,
                                     const std::vector<int>& anchor_bits,
                                     const AntichainTable& ac,
                                     bool is_t6_f_lattice,
                                     bool use_maxF_for_ab,
                                     bool emit_all_graph_covers,
                                     const std::vector<ABPoint>& ab_pts,
                                     std::vector<ABCoverEval>& ab_ranked_pool,
                                     std::vector<std::string>& gi_entries) {
    TestSweepStats st;
    st.test_name = test_name;
    st.anchors = anchors;
    st.n_blocks = ac.n_blocks;

    const Rat X_w(119, 21), Y_w(119, 21), w_w(1, 21), C_w(0, 1), Cp_w(0, 1);
    const Rat D_w(1, 21), Dp_w(0, 1), R_w(89, 21), Sv_w(89, 21);
    const Rat sc(137, 193);

    struct GraphCacheEntry {
        ProjectedInstance inst;
        std::vector<CoverVec> covers;
        std::vector<CoverResult> validities;
    };
    std::map<std::vector<u32>, GraphCacheEntry> graph_cache;
    std::map<std::pair<std::vector<u32>, u32>, BranchSummary> regime_map;

    u32 relevant_bits_mask = 0;
    {
        auto inst0 = build_projected_instance(all_atoms, anchor_bits, 0u);
        for (int i = 0; i < inst0.graph.n; ++i) {
            for (int aidx : inst0.pmask_to_atoms[i]) {
                int zb = inst0.surviving_atoms[aidx].zero_bit;
                if (zb >= 0) relevant_bits_mask |= (1u << zb);
            }
        }
    }
    const u32 corner_mask = ((1u << 6) | (1u << 7) | (1u << 8) | (1u << 9)) & relevant_bits_mask;

    for (u32 zmask = 0; zmask < 1024u; ++zmask) {
        auto inst = build_projected_instance(all_atoms, anchor_bits, zmask);
        auto git = graph_cache.find(inst.live_pmasks);
        if (git == graph_cache.end()) {
            GraphCacheEntry ce;
            ce.inst = inst;
            ce.covers = enumerate_galois_covers(ac, inst.graph);
            ce.validities.reserve(ce.covers.size());
            for (size_t ci = 0; ci < ce.covers.size(); ++ci) {
                CoverResult cr = check_cover_fast(inst.graph, ac, ce.covers[ci]);
                if (cr.uncovered != 0) {
                    std::cerr << "FATAL: enumerated invalid cover in " << test_name
                              << " uncovered=" << cr.uncovered << "\n";
                    std::exit(40);
                }
                st.total_pairs_checked += cr.pairs_checked;
                st.total_assignments_checked += cr.assignments_checked;
                st.total_uncovered += cr.uncovered;
                ce.validities.push_back(cr);
            }
            st.distinct_graphs++;
            st.unique_covers_enumerated += ce.covers.size();

            if (emit_all_graph_covers) {
                auto znames = mask_to_zero_names(zmask & relevant_bits_mask);
                for (size_t ci = 0; ci < ce.covers.size(); ++ci) {
                    CoverResult full_cr = check_cover(cover_to_spec(test_name, inst, ac, ce.covers[ci]));
                    if (full_cr.uncovered != 0) std::exit(40);
                    gi_entries.push_back(format_cover_entry_json(
                        test_name + "_catalog", anchors, ac.n_blocks, znames,
                        inst, ac, ce.covers[ci], full_cr, is_t6_f_lattice));
                }
            }
            git = graph_cache.emplace(inst.live_pmasks, std::move(ce)).first;
        }
        const auto& ce = git->second;
        u32 rel_z = zmask & relevant_bits_mask;
        auto rkey = std::make_pair(inst.live_pmasks, rel_z);
        auto rit = regime_map.find(rkey);
        if (rit == regime_map.end()) {
            BranchSummary bs;
            bs.rep_zero_mask = rel_z;
            bs.branch_count = 1;
            bs.n_live_vertices = inst.graph.n;
            bs.n_covers = static_cast<int>(ce.covers.size());
            for (int i = 0; i < inst.graph.n; ++i) {
                std::string label;
                for (size_t k = 0; k < inst.pmask_to_atoms[i].size(); ++k) {
                    if (k) label += "+";
                    label += inst.surviving_atoms[inst.pmask_to_atoms[i][k]].name;
                }
                bs.live_names.push_back(label);
            }

            // (1) Evaluate at (193, 162) and (137, 115) calibration points
            auto sz_193 = build_witness_sizes(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, rel_z, Rat(0));
            auto sz_137_raw = build_witness_sizes(137, 115, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, rel_z, Rat(0));
            auto sz_137_sc = build_witness_sizes(137, 115, X_w * sc, Y_w * sc, w_w * sc,
                                                 C_w, Cp_w, D_w * sc, Dp_w * sc, R_w * sc, Sv_w * sc, rel_z, Rat(0));

            auto best = find_best_cover(inst, ac, ce.covers, sz_193);
            bs.best_cover_idx = best.best_idx;
            if (best.best_idx >= 0) {
                bs.load_193_162 = best.best_load;
                if (rel_z == 0u || rel_z == corner_mask) {
                    auto sz_193_e = build_witness_sizes(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, rel_z, Rat(89, 21));
                    bs.load_193_162_egimax = find_best_cover(inst, ac, ce.covers, sz_193_e, best.best_idx).best_load;
                    bs.load_137_115_raw = find_best_cover(inst, ac, ce.covers, sz_137_raw, best.best_idx).best_load;
                    bs.load_137_115_scaled = find_best_cover(inst, ac, ce.covers, sz_137_sc, best.best_idx).best_load;
                } else {
                    bs.load_193_162_egimax = bs.load_193_162;
                    bs.load_137_115_raw = eval_cover_minmax_load(inst, ac, ce.covers[best.best_idx], sz_137_raw);
                    bs.load_137_115_scaled = eval_cover_minmax_load(inst, ac, ce.covers[best.best_idx], sz_137_sc);
                }
                if (bs.load_193_162 < st.best_overall_193_162) st.best_overall_193_162 = bs.load_193_162;
                if (bs.load_193_162 <= Rat(162)) st.any_excludes_193_162 = true;

                // Full CoverSpec check on the winning cover
                CoverResult full_cr = check_cover(cover_to_spec(test_name, inst, ac, ce.covers[best.best_idx]));
                if (full_cr.uncovered != 0) std::exit(40);
                auto znames = mask_to_zero_names(rel_z);
                std::string extra = "\"min_max_load_193_162\":\"" + bs.load_193_162.str() +
                                    "\",\"min_max_load_137_115_raw\":\"" + bs.load_137_115_raw.str() +
                                    "\",\"min_max_load_137_115_scaled\":\"" + bs.load_137_115_scaled.str() + "\"";
                bs.best_entry_json = format_cover_entry_json(
                    test_name, anchors, ac.n_blocks, znames,
                    inst, ac, ce.covers[best.best_idx], full_cr, is_t6_f_lattice, extra);
            }

            // (2) A-B EXHAUSTIVE segment filter across ALL covers of this regime!
            if (!ce.covers.empty()) {
                const bool real_A = ((rel_z & ~ab_pts.front().actual_zero_subset_mask) == 0u);
                const bool real_B = ((rel_z & ~ab_pts.back().actual_zero_subset_mask) == 0u);
                const bool real_AB = real_A && real_B;

                std::vector<VertexWeights> ab_vws;
                ab_vws.reserve(ab_pts.size());
                for (const auto& pt : ab_pts) {
                    const auto& base_m = use_maxF_for_ab ? pt.sizes_maxF : pt.sizes_minF;
                    if (rel_z == 0u || real_AB) {
                        ab_vws.push_back(build_vertex_weights(inst, base_m));
                    } else {
                        auto m = base_m;
                        for (int k = 0; k < 10; ++k) {
                            if ((rel_z >> k) & 1u) m[ZERO_SUBSET[k]] = Rat(0);
                        }
                        ab_vws.push_back(build_vertex_weights(inst, m));
                    }
                }

                // Exhaustively find exact minimum-load cover at EACH of the 6 AB points using zero-alloc i128 LB!
                std::set<int> interesting;
                std::array<BestCoverResult, 6> best_at_pt;
                int prev_seed = best.best_idx;
                for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
                    best_at_pt[pi] = find_best_cover_vw(ab_vws[pi], ac, ce.covers, prev_seed);
                    if (best_at_pt[pi].best_idx >= 0) {
                        interesting.insert(best_at_pt[pi].best_idx);
                        prev_seed = best_at_pt[pi].best_idx;
                    }
                }
                if (real_B) st.ab_realizable_covers_checked += ce.covers.size();

                // Necessary condition for ANY cover to violate all 6 points: best_at_pt[pi] <= T(pi) for all pi!
                bool all_pts_have_viol = true;
                for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
                    if (best_at_pt[pi].best_idx < 0 || best_at_pt[pi].best_load > ab_pts[pi].T) {
                        all_pts_have_viol = false;
                        break;
                    }
                }

                bool found_whole_viol = false;
                auto record_eval = [&](int ci) {
                    bool need_json = real_B || (ci == best_at_pt[5].best_idx);
                    ABCoverEval ev = evaluate_cover_on_ab_points(
                        test_name, anchors, inst, ac, ce.covers[ci], ci, rel_z,
                        is_t6_f_lattice, ab_pts, ab_vws, need_json);
                    bool any_v = false;
                    for (const auto& sl : ev.slacks) if (sl <= Rat(0)) { any_v = true; break; }
                    if (ev.violated_on_whole_AB) found_whole_viol = true;
                    if (real_B) {
                        if (ev.violated_on_whole_AB) st.ab_realizable_violated_whole_AB++;
                        if (ev.violated_at_B) st.ab_realizable_violated_at_B++;
                        if (any_v) st.ab_realizable_violated_any_pt++;
                        if (ev.slacks.back() < st.ab_min_slack_B_realizable) {
                            st.ab_min_slack_B_realizable = ev.slacks.back();
                            st.ab_min_norm_slack_B_realizable = ev.norm_slacks.back();
                        }
                        if (ev.slacks.front() < st.ab_min_slack_A_realizable) {
                            st.ab_min_slack_A_realizable = ev.slacks.front();
                        }
                        ab_ranked_pool.push_back(std::move(ev));
                    } else {
                        if (ev.violated_on_whole_AB) st.ab_hypothetical_violated_whole_AB++;
                        if (ev.violated_at_B) st.ab_hypothetical_violated_at_B++;
                        if (ev.violated_on_whole_AB && ab_ranked_pool.size() < 256) {
                            ab_ranked_pool.push_back(std::move(ev));
                        }
                    }
                };

                for (int ci : interesting) record_eval(ci);

                // If real_B and every point individually has a violation, yet none of {best_0..best_5}
                // simultaneously violated all 6 points, exhaustively scan every cover whose i128 LB <= T at all 6 points!
                if (real_B && all_pts_have_viol && !found_whole_viol) {
                    for (size_t ci = 0; ci < ce.covers.size(); ++ci) {
                        if (interesting.count(static_cast<int>(ci))) continue;
                        bool lb_ok_all = true;
                        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
                            i128 lb = quick_lb_scaled(ab_vws[pi], ac, ce.covers[ci]);
                            i128 dsc = static_cast<i128>(ac.n_blocks) * ab_vws[pi].common_den;
                            if (lb * ab_pts[pi].T.den > ab_pts[pi].T.num * dsc) {
                                lb_ok_all = false;
                                break;
                            }
                        }
                        if (lb_ok_all) {
                            record_eval(static_cast<int>(ci));
                            if (found_whole_viol) break;
                        }
                    }
                }
            }

            if (zmask == 0u) {
                st.base_inst = inst;
                if (best.best_idx >= 0) {
                    st.base_best_cover = ce.covers[best.best_idx];
                    st.best_realizable_193_162 = bs.load_193_162;
                    st.best_realizable_193_162_egimax = bs.load_193_162_egimax;
                    st.best_realizable_137_115_raw = bs.load_137_115_raw;
                    st.best_realizable_137_115_scaled = bs.load_137_115_scaled;
                    st.base_best_entry_json = bs.best_entry_json;
                    if (bs.load_193_162 <= Rat(162) || bs.load_193_162_egimax <= Rat(162))
                        st.any_excludes_193_162_realizable = true;
                }
            }
            if (rel_z == corner_mask && best.best_idx >= 0) {
                st.best_corner_193_162 = bs.load_193_162;
                st.best_corner_137_115_raw = bs.load_137_115_raw;
                st.best_corner_137_115_scaled = bs.load_137_115_scaled;
                st.corner_best_entry_json = bs.best_entry_json;
            }
            rit = regime_map.emplace(std::move(rkey), std::move(bs)).first;
        } else {
            rit->second.branch_count++;
        }
    }

    int total_branches = 0;
    for (auto& [_, bs] : regime_map) {
        total_branches += bs.branch_count;
        if (!bs.best_entry_json.empty()) gi_entries.push_back(bs.best_entry_json);
        st.regimes.push_back(std::move(bs));
    }
    if (total_branches != 1024) {
        std::cerr << "FATAL: branch count mismatch in " << test_name << "\n";
        std::exit(49);
    }
    return st;
}

// Structural cut-cost proof of T5/2 death at the forced 162/193 corner (§D)
struct T5DeathProof {
    int nonzero_live_vertices = 0;
    int nonzero_edges = 0;
    bool induced_is_tree = false;
    std::vector<std::string> internal_vertices;
    Rat live_total;
    Rat doubling_slack;
    Rat min_internal_cut_cost;
    Rat structural_lb;
    Rat exhaustive_min_max_load;
    bool structural_and_exhaustive_agree = false;
};

static T5DeathProof verify_t5_death_at_forced_corner(const ProjectedInstance& t5_inst,
                                                     const std::map<std::string, Rat>& forced_sz,
                                                     Rat T_budget,
                                                     Rat exhaustive_min_max) {
    T5DeathProof dp;
    dp.exhaustive_min_max_load = exhaustive_min_max;
    std::vector<int> nz_idx;
    std::map<int, int> to_sub;
    dp.live_total = Rat(0);
    for (int i = 0; i < t5_inst.graph.n; ++i) {
        const std::string& nm = t5_inst.surviving_atoms[t5_inst.pmask_to_atoms[i][0]].name;
        Rat sz = forced_sz.at(nm);
        if (sz > Rat(0)) {
            to_sub[i] = static_cast<int>(nz_idx.size());
            nz_idx.push_back(i);
            dp.live_total = dp.live_total + sz;
        }
    }
    dp.nonzero_live_vertices = static_cast<int>(nz_idx.size());
    std::vector<std::vector<int>> sub_adj(dp.nonzero_live_vertices);
    for (int a = 0; a < dp.nonzero_live_vertices; ++a) {
        int u = nz_idx[a];
        for (int v : t5_inst.graph.adj[u]) {
            auto it = to_sub.find(v);
            if (it != to_sub.end()) {
                sub_adj[a].push_back(it->second);
                if (it->second > a) dp.nonzero_edges++;
            }
        }
    }
    std::vector<bool> vis(dp.nonzero_live_vertices, false);
    std::vector<int> q;
    if (dp.nonzero_live_vertices > 0) {
        q.push_back(0);
        vis[0] = true;
        for (size_t qi = 0; qi < q.size(); ++qi) {
            for (int nb : sub_adj[q[qi]]) {
                if (!vis[nb]) { vis[nb] = true; q.push_back(nb); }
            }
        }
    }
    dp.induced_is_tree = (static_cast<int>(q.size()) == dp.nonzero_live_vertices) &&
                         (dp.nonzero_edges == dp.nonzero_live_vertices - 1);
    dp.min_internal_cut_cost = Rat(1000000);
    for (int a = 0; a < dp.nonzero_live_vertices; ++a) {
        if (sub_adj[a].size() >= 2) {
            const std::string& nm = t5_inst.surviving_atoms[t5_inst.pmask_to_atoms[nz_idx[a]][0]].name;
            dp.internal_vertices.push_back(nm);
            Rat sz = forced_sz.at(nm);
            if (sz < dp.min_internal_cut_cost) dp.min_internal_cut_cost = sz;
        }
    }
    dp.doubling_slack = Rat(2) * T_budget - dp.live_total;
    Rat sep_lb = (dp.live_total + dp.min_internal_cut_cost) / Rat(2);
    dp.structural_lb = (dp.live_total < sep_lb) ? dp.live_total : sep_lb;
    dp.structural_and_exhaustive_agree =
        dp.induced_is_tree &&
        (dp.min_internal_cut_cost > dp.doubling_slack) &&
        (dp.structural_lb > T_budget) &&
        (dp.exhaustive_min_max_load >= dp.structural_lb) &&
        (dp.exhaustive_min_max_load > T_budget);
    return dp;
}

int main(int argc, char** argv) {
    std::string out_gi_path;
    std::string out_t6_rows_path;
    if (argc >= 2) out_gi_path = argv[1];
    if (argc >= 3) out_t6_rows_path = argv[2];

    AntichainTable ac1, ac2, ac3, ac4;
    ac1.init(1);
    ac2.init(2);
    ac3.init(3);
    ac4.init(4);
    if (ac1.n_ac != 1 || ac2.n_ac != 4 || ac3.n_ac != 18 || ac4.n_ac != 166) {
        std::cerr << "FATAL: unexpected antichain counts\n";
        return 2;
    }

    // 0a. Exact parametric & forcing-corner audit (§A-§C)
    const std::array<std::pair<i64, i64>, 4> cal_pts = {{{187, 157}, {193, 162}, {137, 115}, {6, 5}}};
    for (const auto& [K, T] : cal_pts) {
        Rat cap(7 * K - 8 * T), L(4 * T - 3 * K), JM(11 * K - 13 * T);
        if (Rat(2) * cap + L - Rat(T) != JM) return 3;
    }
    const Rat X_w(119, 21), Y_w(119, 21), w_w(1, 21), C_w(0), Cp_w(0), D_w(1, 21), Dp_w(0), R_w(89, 21), Sv_w(89, 21);
    const ForcingAudit fa193 = verify_forcing_corner(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w);
    if (!fa193.free_identity_ok || !fa193.u_v0_identities_ok || !fa193.zero_slack_corner || !fa193.all_11_identities_ok) {
        std::cerr << "FATAL: forcing-corner audit failed at (193, 162)\n";
        return 4;
    }
    const Rat sc(137, 193);
    const ForcingAudit fa137_sc = verify_forcing_corner(137, 115, X_w * sc, Y_w * sc, w_w * sc,
                                                        C_w, Cp_w, D_w * sc, Dp_w * sc, R_w * sc, Sv_w * sc);

    // 0b. Build exact A-B segment points (A, 4 reduced mixes, B)
    const std::vector<ABPoint> ab_pts = {
        make_ab_mix("A_5_6",         1,    0),
        make_ab_mix("mix_1115_1337", 10,   1),
        make_ab_mix("mix_215_257",   1,    1),
        make_ab_mix("mix_47_56",     1,   40),
        make_ab_mix("mix_5755_6856", 1, 1000),
        make_ab_mix("B_115_137",     0,    1),
    };
    for (const auto& pt : ab_pts) {
        if (!pt.identities_ok) {
            std::cerr << "FATAL: A-B identities failed at " << pt.label << "\n";
            return 5;
        }
    }
    if (ab_pts.back().r1_slack != Rat(1)) {
        std::cerr << "FATAL: expected R1 slack == 1 at Point B, got " << ab_pts.back().r1_slack.str() << "\n";
        return 6;
    }

    std::vector<std::string> gi_entries;
    std::vector<ABCoverEval> ab_ranked_pool;

    // 1. Build region lattices strictly from avoidance facts
    const auto bcegi_zgi0 = build_bcegi_regions(true);
    const auto bcegi_zgi1 = build_bcegi_regions(false);
    const auto bcegif_zgi0 = build_bcegif_regions(true);
    const auto bcegif_zgi1 = build_bcegif_regions(false);

    auto list_hitting_pairs = [](const ProjectedInstance& inst) {
        std::vector<std::string> pairs;
        for (const auto& [u, v] : inst.graph.edges) {
            pairs.push_back(inst.surviving_atoms[inst.pmask_to_atoms[u][0]].name + "-" +
                            inst.surviving_atoms[inst.pmask_to_atoms[v][0]].name);
        }
        std::sort(pairs.begin(), pairs.end());
        return pairs;
    };
    const auto t5_zgi0_inst0 = build_projected_instance(bcegi_zgi0, {0, 1, 2, 3, 4}, 0u);
    const auto t5_zgi1_inst0 = build_projected_instance(bcegi_zgi1, {0, 1, 2, 3, 4}, 0u);
    const auto t5_pairs_zgi0 = list_hitting_pairs(t5_zgi0_inst0);
    const auto t5_pairs_zgi1 = list_hitting_pairs(t5_zgi1_inst0);

    // 2. Exhaustive sweeps across all 1,024 emptiness branches for T5/2, T4/3a, T4/3b, T4/3c, T6/1 (minF & maxF)
    auto st_t5 = run_test_sweep("T5_2_BCEGI_zgi0", {"B","C","E","G","I"},
                                bcegi_zgi0, {0,1,2,3,4}, ac2, false, false, true, ab_pts, ab_ranked_pool, gi_entries);
    auto st_t4a = run_test_sweep("T4_3_BCGI_zgi0", {"B","C","G","I"},
                                 bcegi_zgi0, {0,1,3,4}, ac3, false, false, false, ab_pts, ab_ranked_pool, gi_entries);
    auto st_t4b = run_test_sweep("T4_3_BEGI_zgi0", {"B","E","G","I"},
                                 bcegi_zgi0, {0,2,3,4}, ac3, false, false, false, ab_pts, ab_ranked_pool, gi_entries);
    auto st_t4c = run_test_sweep("T4_3_CEGI_zgi0", {"C","E","G","I"},
                                 bcegi_zgi0, {1,2,3,4}, ac3, false, false, false, ab_pts, ab_ranked_pool, gi_entries);
    auto st_t6_min = run_test_sweep("T6_1_BCEGIF_zgi0_minF", {"B","C","E","G","I","F"},
                                    bcegif_zgi0, {0,1,2,3,4,5}, ac1, true, false, false, ab_pts, ab_ranked_pool, gi_entries);
    auto st_t6_max = run_test_sweep("T6_1_BCEGIF_zgi0_maxF", {"B","C","E","G","I","F"},
                                    bcegif_zgi0, {0,1,2,3,4,5}, ac1, true, true, false, ab_pts, ab_ranked_pool, gi_entries);

    // Verify T5/2 exact death (exhaustive vs structural cut-cost proof) at forced 162/193 corner
    const T5DeathProof t5_death = verify_t5_death_at_forced_corner(
        t5_zgi0_inst0, fa193.forced_sizes, Rat(162), st_t5.best_realizable_193_162);
    if (!t5_death.structural_and_exhaustive_agree) {
        std::cerr << "FATAL: T5/2 death proof structural/exhaustive mismatch\n";
        return 41;
    }

    // Explicit T6/1 F-subregion emptiness sweep over {XF, ZIF, UGIF, VGIF} at forced 162/193 corner
    struct T6FBranch {
        std::vector<std::string> zero_f_atoms;
        int live_vertices = 0;
        Rat max_load_193_162;
        Rat min_load_193_162_o1199;
        bool excludes_max = false;
        bool excludes_min_o1199 = false;
    };
    std::vector<T6FBranch> t6_f_branches;
    {
        const std::array<std::string, 4> f_atoms = {"XF", "ZIF", "UGIF", "VGIF"};
        const Rat o_witness(1199, 21);
        const Rat vgif_lb = o_witness - fa193.forced_sizes.at("VI");
        for (u32 fm = 0; fm < 16u; ++fm) {
            std::set<std::string> dropped = {"UIF", "VGF"};
            T6FBranch fb;
            for (int k = 0; k < 4; ++k) {
                if ((fm >> k) & 1u) {
                    dropped.insert(f_atoms[k]);
                    fb.zero_f_atoms.push_back(f_atoms[k]);
                }
            }
            std::vector<AtomicRegion> sub_atoms;
            for (const auto& ar : bcegif_zgi0) {
                if (dropped.count(ar.name)) continue;
                sub_atoms.push_back(ar);
            }
            auto sub_inst = build_projected_instance(sub_atoms, {0,1,2,3,4,5}, 0u);
            auto sub_cov = enumerate_galois_covers(ac1, sub_inst.graph);
            auto sub_cr = check_cover(cover_to_spec("T6_F_branch", sub_inst, ac1, sub_cov[0]));
            if (sub_cr.uncovered != 0) return 42;
            fb.live_vertices = sub_inst.graph.n;

            auto sz_hi = fa193.forced_sizes;
            sz_hi["XF"] = dropped.count("XF") ? Rat(0) : fa193.forced_sizes.at("X0");
            sz_hi["X0_noF"] = fa193.forced_sizes.at("X0") - sz_hi["XF"];
            sz_hi["ZIF"] = dropped.count("ZIF") ? Rat(0) : fa193.forced_sizes.at("ZI");
            sz_hi["UGIF"] = dropped.count("UGIF") ? Rat(0) : fa193.forced_sizes.at("UGI");
            sz_hi["UGI_noF"] = fa193.forced_sizes.at("UGI") - sz_hi["UGIF"];
            sz_hi["VGIF"] = dropped.count("VGIF") ? Rat(0) : fa193.forced_sizes.at("VGI");
            sz_hi["UIF"] = Rat(0); sz_hi["VGF"] = Rat(0);

            auto sz_lo = sz_hi;
            if (!dropped.count("VGIF")) sz_lo["VGIF"] = vgif_lb;
            if (!dropped.count("UGIF")) sz_lo["UGIF"] = Rat(0);
            if (!dropped.count("XF")) { sz_lo["XF"] = Rat(0); sz_lo["X0_noF"] = fa193.forced_sizes.at("X0"); }
            if (!dropped.count("ZIF")) sz_lo["ZIF"] = Rat(0);

            fb.max_load_193_162 = eval_cover_minmax_load(sub_inst, ac1, sub_cov[0], sz_hi);
            fb.min_load_193_162_o1199 = eval_cover_minmax_load(sub_inst, ac1, sub_cov[0], sz_lo);
            fb.excludes_max = (fb.max_load_193_162 <= Rat(162));
            fb.excludes_min_o1199 = (fb.min_load_193_162_o1199 <= Rat(162));
            t6_f_branches.push_back(std::move(fb));
        }
    }

    // 3. Forced good triple (B, G, I) + 4 blocks (exhaustive over all 166 b=4 antichains!)
    const auto bgi_inst = build_projected_instance(bcegi_zgi0, {0, 3, 4}, 0u);
    if (bgi_inst.has_full_live || bgi_inst.graph.n != 6) return 43;
    const auto bgi_covers = enumerate_galois_covers(ac4, bgi_inst.graph);
    u64 bgi_pairs = 0, bgi_assigns = 0;
    for (const auto& cv : bgi_covers) {
        CoverResult cr = check_cover_fast(bgi_inst.graph, ac4, cv);
        if (cr.uncovered != 0) return 44;
        bgi_pairs += cr.pairs_checked;
        bgi_assigns += cr.assignments_checked;
    }
    auto ref_c01 = build_ref_star_halfsplits();
    auto ref_c02 = build_ref_star_centralarms();
    int match_c01 = -1, match_c02 = -1;
    bool ok_c01 = (check_cover(ref_c01).uncovered == 0) &&
                  covers_reproduce_reference(bgi_inst, ac4, bgi_covers, ref_c01, match_c01);
    bool ok_c02 = (check_cover(ref_c02).uncovered == 0) &&
                  covers_reproduce_reference(bgi_inst, ac4, bgi_covers, ref_c02, match_c02);
    if (!ok_c01 || !ok_c02) return 44;

    auto sz_bgi_egi0 = build_witness_sizes(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, 0u, Rat(0));
    auto sz_bgi_eqQ  = build_witness_sizes(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, 0u, Rat(10, 7));
    auto sz_bgi_emax = build_witness_sizes(193, 162, X_w, Y_w, w_w, C_w, Cp_w, D_w, Dp_w, R_w, Sv_w, 0u, Rat(89, 21));
    auto sz_bgi_137sc = build_witness_sizes(137, 115, X_w * sc, Y_w * sc, w_w * sc,
                                            C_w, Cp_w, D_w * sc, Dp_w * sc, R_w * sc, Sv_w * sc, 0u, Rat(0));

    const auto bgi_best_egi0  = find_best_cover(bgi_inst, ac4, bgi_covers, sz_bgi_egi0, match_c02);
    const auto bgi_best_eqQ   = find_best_cover(bgi_inst, ac4, bgi_covers, sz_bgi_eqQ, match_c02);
    const auto bgi_best_emax  = find_best_cover(bgi_inst, ac4, bgi_covers, sz_bgi_emax, match_c01);
    const auto bgi_best_137sc = find_best_cover(bgi_inst, ac4, bgi_covers, sz_bgi_137sc, match_c02);
    const Rat bgi_c01_egi0 = eval_cover_minmax_load(bgi_inst, ac4, bgi_covers[match_c01], sz_bgi_egi0);
    const Rat bgi_c02_egi0 = eval_cover_minmax_load(bgi_inst, ac4, bgi_covers[match_c02], sz_bgi_egi0);

    // Also run A-B segment filter over ALL bgi_covers (exact min at all 6 points + whole-AB check)!
    u64 bgi_ab_viol_whole = 0, bgi_ab_viol_B = 0, bgi_ab_viol_any = 0;
    Rat bgi_ab_min_slack_B(1000000);
    {
        std::vector<VertexWeights> bgi_ab_vws;
        bgi_ab_vws.reserve(ab_pts.size());
        for (const auto& pt : ab_pts) bgi_ab_vws.push_back(build_vertex_weights(bgi_inst, pt.sizes_minF));

        std::set<int> intr = {match_c01, match_c02};
        std::array<BestCoverResult, 6> bgi_best_pt;
        int prev_seed = match_c02;
        bool all_pts_viol = true;
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            bgi_best_pt[pi] = find_best_cover_vw(bgi_ab_vws[pi], ac4, bgi_covers, prev_seed);
            if (bgi_best_pt[pi].best_idx >= 0) {
                intr.insert(bgi_best_pt[pi].best_idx);
                prev_seed = bgi_best_pt[pi].best_idx;
            }
            if (bgi_best_pt[pi].best_idx < 0 || bgi_best_pt[pi].best_load > ab_pts[pi].T) all_pts_viol = false;
        }
        bool found_whole = false;
        auto rec_bgi = [&](int ci) {
            ABCoverEval ev = evaluate_cover_on_ab_points(
                "T3_4_BGI_good_triple", {"B","G","I"}, bgi_inst, ac4, bgi_covers[ci], ci, 0u,
                false, ab_pts, bgi_ab_vws, true);
            bool any_v = false;
            for (const auto& sl : ev.slacks) if (sl <= Rat(0)) { any_v = true; break; }
            if (ev.violated_on_whole_AB) { bgi_ab_viol_whole++; found_whole = true; }
            if (ev.violated_at_B) bgi_ab_viol_B++;
            if (any_v) bgi_ab_viol_any++;
            if (ev.slacks.back() < bgi_ab_min_slack_B) bgi_ab_min_slack_B = ev.slacks.back();
            ab_ranked_pool.push_back(std::move(ev));
        };
        for (int ci : intr) rec_bgi(ci);
        if (all_pts_viol && !found_whole) {
            for (size_t ci = 0; ci < bgi_covers.size(); ++ci) {
                if (intr.count(static_cast<int>(ci))) continue;
                bool lb_ok = true;
                for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
                    i128 lb = quick_lb_scaled(bgi_ab_vws[pi], ac4, bgi_covers[ci]);
                    i128 dsc = static_cast<i128>(4) * bgi_ab_vws[pi].common_den;
                    if (lb * ab_pts[pi].T.den > ab_pts[pi].T.num * dsc) { lb_ok = false; break; }
                }
                if (lb_ok) { rec_bgi(static_cast<int>(ci)); if (found_whole) break; }
            }
        }
    }

    {
        auto cr = check_cover(cover_to_spec("BGI_4block_best", bgi_inst, ac4, bgi_covers[bgi_best_egi0.best_idx]));
        if (cr.uncovered != 0) return 44;
        std::string extra = "\"min_max_load_193_162_egi0\":\"" + bgi_best_egi0.best_load.str() +
                            "\",\"min_max_load_193_162_egimax\":\"" + bgi_best_emax.best_load.str() +
                            "\",\"min_max_load_137_115_scaled\":\"" + bgi_best_137sc.best_load.str() + "\"";
        gi_entries.push_back(format_cover_entry_json(
            "T3_4_BGI_good_triple", {"B","G","I"}, 4, {},
            bgi_inst, ac4, bgi_covers[bgi_best_egi0.best_idx], cr, false, extra));
    }

    // 4. ZGI-live structural checks
    auto t5_zgi1_covers = enumerate_galois_covers(ac2, t5_zgi1_inst0.graph);
    u64 zgi1_pairs = 0, zgi1_assigns = 0;
    for (const auto& cv : t5_zgi1_covers) {
        auto cr = check_cover_fast(t5_zgi1_inst0.graph, ac2, cv);
        if (cr.uncovered != 0) return 45;
        zgi1_pairs += cr.pairs_checked;
        zgi1_assigns += cr.assignments_checked;
    }
    auto t4c_zgi1_inst = build_projected_instance(bcegi_zgi1, {1,2,3,4}, 0u);
    auto t4c_zgi1_covers = enumerate_galois_covers(ac3, t4c_zgi1_inst.graph);
    if (!t4c_zgi1_inst.has_full_live || !t4c_zgi1_covers.empty()) return 45;
    auto t6_zgi1_inst = build_projected_instance(bcegif_zgi1, {0,1,2,3,4,5}, 0u);
    auto t6_zgi1_covers = enumerate_galois_covers(ac1, t6_zgi1_inst.graph);
    if (t6_zgi1_covers.size() != 1) return 45;
    auto t6_zgi1_cr = check_cover(cover_to_spec("T6_1_zgi1", t6_zgi1_inst, ac1, t6_zgi1_covers[0]));
    if (t6_zgi1_cr.uncovered != 0) return 45;
    gi_entries.push_back(format_cover_entry_json(
        "T6_1_BCEGIF_zgi1", {"B","C","E","G","I","F"}, 1, {},
        t6_zgi1_inst, ac1, t6_zgi1_covers[0], t6_zgi1_cr, true));

    // 5. Positive Controls: Strengthened Charge (B,C,E,G,W; b=2) & Pivot (B,E,A,W; b=3)
    const auto charge_atoms = build_charge_regions();
    const auto charge_inst = build_projected_instance(charge_atoms, {0,1,2,3,4}, 0u);
    const auto charge_covers = enumerate_galois_covers(ac2, charge_inst.graph);
    u64 ctrl_pairs = 0, ctrl_assigns = 0;
    for (size_t ci = 0; ci < charge_covers.size(); ++ci) {
        auto cr = check_cover(cover_to_spec("CTRL_Charge", charge_inst, ac2, charge_covers[ci]));
        if (cr.uncovered != 0) return 46;
        ctrl_pairs += cr.pairs_checked;
        ctrl_assigns += cr.assignments_checked;
        gi_entries.push_back(format_cover_entry_json(
            "CTRL_Charge", {"B","C","E","G","W"}, 2, {},
            charge_inst, ac2, charge_covers[ci], cr, false));
    }
    auto ref_cA = build_ref_charge_A();
    auto ref_cB = build_ref_charge_B(false);
    int match_cA = -1, match_cB = -1;
    bool ok_cA = (check_cover(ref_cA).uncovered == 0) &&
                 covers_reproduce_reference(charge_inst, ac2, charge_covers, ref_cA, match_cA);
    bool ok_cB = (check_cover(ref_cB).uncovered == 0) &&
                 covers_reproduce_reference(charge_inst, ac2, charge_covers, ref_cB, match_cB);
    if (!ok_cA || !ok_cB) return 46;

    const auto pivot_atoms = build_pivot_regions();
    const auto pivot_inst = build_projected_instance(pivot_atoms, {0,1,2,3}, 0u);
    const auto pivot_covers = enumerate_galois_covers(ac3, pivot_inst.graph);
    for (size_t ci = 0; ci < pivot_covers.size(); ++ci) {
        auto cr = check_cover_fast(pivot_inst.graph, ac3, pivot_covers[ci]);
        if (cr.uncovered != 0) return 47;
        ctrl_pairs += cr.pairs_checked;
        ctrl_assigns += cr.assignments_checked;
    }
    auto ref_pv = build_ref_pivot(false);
    int match_pv = -1;
    bool ok_pv = (check_cover(ref_pv).uncovered == 0) &&
                 covers_reproduce_reference(pivot_inst, ac3, pivot_covers, ref_pv, match_pv);
    if (!ok_pv) return 48;
    {
        auto cr = check_cover(cover_to_spec("CTRL_Pivot_match", pivot_inst, ac3, pivot_covers[match_pv]));
        if (cr.uncovered != 0) return 48;
        gi_entries.push_back(format_cover_entry_json(
            "CTRL_Pivot", {"B","E","A","W"}, 3, {},
            pivot_inst, ac3, pivot_covers[match_pv], cr, false));
    }

    // 6. Run 18 Genuine Fail-Closed Negative Controls
    auto neg_ctrls = run_negative_controls(
        ac1, ac2, ac3, ac4,
        st_t5.base_inst, st_t5.base_best_cover,
        st_t4a.base_inst, st_t4a.base_best_cover,
        st_t4b.base_inst, st_t4b.base_best_cover,
        st_t4c.base_inst, st_t4c.base_best_cover,
        st_t6_min.base_inst, st_t6_min.base_best_cover,
        bgi_inst, bgi_covers[bgi_best_egi0.best_idx],
        ab_pts.front(), ab_pts.back());
    int nc_passed = 0;
    for (const auto& nr : neg_ctrls) {
        if (!nr.rejected || nr.uncovered == 0) {
            std::cerr << "FATAL: negative control " << nr.id << " was NOT rejected!\n";
            return 50;
        }
        nc_passed++;
    }

    // 7. Rank A-B segment candidates (headline first: realizable & violated on whole AB!)
    std::sort(ab_ranked_pool.begin(), ab_ranked_pool.end(), [](const ABCoverEval& a, const ABCoverEval& b) {
        if (a.realizable_on_AB != b.realizable_on_AB) return a.realizable_on_AB > b.realizable_on_AB;
        if (a.realizable_at_B != b.realizable_at_B) return a.realizable_at_B > b.realizable_at_B;
        if (a.violated_on_whole_AB != b.violated_on_whole_AB) return a.violated_on_whole_AB > b.violated_on_whole_AB;
        if (a.violated_at_B != b.violated_at_B) return a.violated_at_B > b.violated_at_B;
        if (a.norm_slacks.back() != b.norm_slacks.back()) return a.norm_slacks.back() < b.norm_slacks.back();
        if (a.norm_slacks.front() != b.norm_slacks.front()) return a.norm_slacks.front() < b.norm_slacks.front();
        if (a.test_name != b.test_name) return a.test_name < b.test_name;
        if (a.zero_mask != b.zero_mask) return a.zero_mask < b.zero_mask;
        return a.cover_idx < b.cover_idx;
    });

    const std::array<const TestSweepStats*, 6> all_sweeps = {
        &st_t5, &st_t4a, &st_t4b, &st_t4c, &st_t6_min, &st_t6_max
    };
    u64 tot_real_viol_whole = bgi_ab_viol_whole;
    u64 tot_real_viol_B = bgi_ab_viol_B;
    u64 tot_real_viol_any = bgi_ab_viol_any;
    u64 tot_hyp_viol_whole = 0;
    for (const auto* s : all_sweeps) {
        tot_real_viol_whole += s->ab_realizable_violated_whole_AB;
        tot_real_viol_B += s->ab_realizable_violated_at_B;
        tot_real_viol_any += s->ab_realizable_violated_any_pt;
        tot_hyp_viol_whole += s->ab_hypothetical_violated_whole_AB;
    }

    // 8a. Build & write T6/1 positivity rows + 115/137 obstruction-box exact LP audit
    const auto t6_pos_rows = build_t6_positivity_rows(bcegif_zgi0, ac1, fa193, ab_pts);
    if (!out_t6_rows_path.empty()) {
        write_t6_positivity_rows_json(out_t6_rows_path, t6_pos_rows, ab_pts);
    }

    // 8b. Write gi_covers.json artifact if requested
    if (!out_gi_path.empty()) {
        std::ofstream ofs(out_gi_path);
        if (!ofs) return 51;
        ofs << "{\"schema\":\"gi-covers\",\"entry_count\":" << gi_entries.size() << ",\"entries\":[\n";
        for (size_t i = 0; i < gi_entries.size(); ++i) {
            if (i) ofs << ",\n";
            ofs << gi_entries[i];
        }
        ofs << "\n]}\n";
    }

    // 9. Emit canonical deterministic JSON summary to stdout
    u64 grand_covers = t5_zgi1_covers.size() + t6_zgi1_covers.size() +
                       charge_covers.size() + pivot_covers.size() + bgi_covers.size();
    u64 grand_pairs = zgi1_pairs + t6_zgi1_cr.pairs_checked + ctrl_pairs + bgi_pairs;
    u64 grand_assigns = zgi1_assigns + t6_zgi1_cr.assignments_checked + ctrl_assigns + bgi_assigns;
    u64 grand_uncov = 0;
    for (const auto* s : all_sweeps) {
        grand_covers += s->unique_covers_enumerated;
        grand_pairs += s->total_pairs_checked;
        grand_assigns += s->total_assignments_checked;
        grand_uncov += s->total_uncovered;
    }

    const Rat bgi_sigma_egi0 = fa193.GI_lb + fa193.h + fa193.hp;
    const Rat bgi_sigma_emax = fa193.GI_ub_zgi0 + fa193.h + fa193.hp;
    const Rat thr_3K_2T(3 * 193 - 2 * 162);
    const Rat thr_5T_3K(5 * 162 - 3 * 193);
    const Rat thr_2Q_3 = Rat(2) * fa193.Q / Rat(3);
    const Rat forb_lo = fa193.L - fa193.dl;
    const Rat forb_hi = fa193.y;
    auto in_open = [](Rat v, Rat lo, Rat hi) { return v > lo && v < hi; };
    const Rat bgi137_sigma = fa137_sc.GI_lb + fa137_sc.h + fa137_sc.hp;
    const Rat thr137_3K_2T(3 * 137 - 2 * 115);
    const Rat thr137_2Q_3 = Rat(2) * fa137_sc.Q / Rat(3);

    std::cout << "{\n";
    std::cout << "  \"schema\": \"gi-covers-summary\",\n";

    // HEADLINE 1: T6/1 Positivity Rows + 115/137 Obstruction Box Audit
    {
        int n_excl_16 = 0, n_excl_64 = 0, n_cand_box = 0, n_cand_ab = 0;
        for (const auto& r : t6_pos_rows) {
            if (r.excludes_193_162 || r.excludes_B) {
                if (r.family == "forced_corner_16") n_excl_16++;
                else n_excl_64++;
                if (r.violated_everywhere_box) n_cand_box++;
                if (r.violated_whole_AB) n_cand_ab++;
            }
        }
        std::cout << "  \"t6_positivity_rows_audit\": {\n";
        std::cout << "    \"forced_corner_16_excluding_rows\": " << n_excl_16 << ",\n";
        std::cout << "    \"unconditional_64_excluding_rows\": " << n_excl_64 << ",\n";
        std::cout << "    \"rows_violated_everywhere_on_obstruction_box\": " << n_cand_box << ",\n";
        std::cout << "    \"rows_violated_on_whole_AB_segment\": " << n_cand_ab << ",\n";
        std::cout << "    \"any_barrier_breaking_t6_row\": " << ((n_cand_box > 0 || n_cand_ab > 0) ? "true" : "false") << ",\n";
        std::cout << "    \"forced_corner_16_table\": [\n";
        bool first = true;
        for (const auto& r : t6_pos_rows) {
            if (r.family != "forced_corner_16") continue;
            if (!first) std::cout << ",\n";
            first = false;
            std::cout << "      {\"src\":\"" << r.src << "\""
                      << ",\"excludes_193_162\":" << (r.excludes_193_162 ? "true" : "false")
                      << ",\"max_load_193_162\":\"" << r.max_load_193_162.str() << "\""
                      << ",\"margin_193_162\":\"" << r.margin_193_162.str() << "\""
                      << ",\"excludes_B\":" << (r.excludes_B ? "true" : "false")
                      << ",\"margin_B\":\"" << r.margin_B.str() << "\""
                      << ",\"slack_A_minmax\":[\"" << r.ab_minmax.front().first.str() << "\",\"" << r.ab_minmax.front().second.str() << "\"]"
                      << ",\"slack_B_minmax\":[\"" << r.ab_minmax.back().first.str() << "\",\"" << r.ab_minmax.back().second.str() << "\"]"
                      << ",\"box_system_minmax\":[\"" << r.box_system.first.str() << "\",\"" << r.box_system.second.str() << "\"]"
                      << ",\"box_with_F_avoids_XG_minmax\":[\"" << r.box_with_fx.first.str() << "\",\"" << r.box_with_fx.second.str() << "\"]"
                      << ",\"violated_everywhere_box\":" << (r.violated_everywhere_box ? "true" : "false")
                      << ",\"verdict\":\"" << json_escape(r.one_line_verdict) << "\"}";
        }
        std::cout << "\n    ]\n  },\n";
    }

    // HEADLINE: A-B segment filter verdict & ranked table
    std::cout << "  \"points_ab_segment_filter\": {\n";
    std::cout << "    \"any_realizable_cover_violated_on_whole_AB\": " << (tot_real_viol_whole > 0 ? "true" : "false") << ",\n";
    std::cout << "    \"any_realizable_cover_violated_at_B\": " << (tot_real_viol_B > 0 ? "true" : "false") << ",\n";
    std::cout << "    \"any_realizable_cover_violated_anywhere_on_AB\": " << (tot_real_viol_any > 0 ? "true" : "false") << ",\n";
    std::cout << "    \"realizable_violated_whole_AB_count\": " << tot_real_viol_whole << ",\n";
    std::cout << "    \"realizable_violated_at_B_count\": " << tot_real_viol_B << ",\n";
    std::cout << "    \"realizable_violated_any_pt_count\": " << tot_real_viol_any << ",\n";
    std::cout << "    \"hypothetical_branch_violated_whole_AB_count\": " << tot_hyp_viol_whole << ",\n";
    std::cout << "    \"points\": [\n";
    for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
        const auto& pt = ab_pts[pi];
        std::cout << "      {\"label\":\"" << pt.label << "\",\"mix_a\":" << pt.mix_a << ",\"mix_b\":" << pt.mix_b
                  << ",\"K\":\"" << pt.K.str() << "\",\"T\":\"" << pt.T.str() << "\",\"slope\":\"" << pt.slope_str << "\""
                  << ",\"identities_ok\":" << (pt.identities_ok ? "true" : "false")
                  << ",\"r1_slack\":\"" << pt.r1_slack.str() << "\""
                  << ",\"f_avoids_xg_slack\":\"" << pt.f_avoids_xg_slack.str() << "\""
                  << ",\"f_avoids_xg_ok\":" << (pt.f_avoids_xg_ok ? "true" : "false") << "}"
                  << (pi + 1 < ab_pts.size() ? "," : "") << "\n";
    }
    std::cout << "    ],\n";
    std::cout << "    \"per_test_summary\": {\n";
    for (size_t ti = 0; ti < all_sweeps.size(); ++ti) {
        const auto& s = *all_sweeps[ti];
        std::cout << "      \"" << s.test_name << "\": {"
                  << "\"realizable_covers_checked\":" << s.ab_realizable_covers_checked
                  << ",\"realizable_violated_whole_AB\":" << s.ab_realizable_violated_whole_AB
                  << ",\"realizable_violated_at_B\":" << s.ab_realizable_violated_at_B
                  << ",\"realizable_violated_any_pt\":" << s.ab_realizable_violated_any_pt
                  << ",\"hypothetical_violated_whole_AB\":" << s.ab_hypothetical_violated_whole_AB
                  << ",\"min_slack_B_realizable\":\"" << s.ab_min_slack_B_realizable.str() << "\""
                  << ",\"min_norm_slack_B_realizable\":\"" << s.ab_min_norm_slack_B_realizable.str() << "\""
                  << ",\"min_slack_A_realizable\":\"" << s.ab_min_slack_A_realizable.str() << "\"},\n";
    }
    std::cout << "      \"T3_4_BGI_good_triple\": {"
              << "\"realizable_covers_checked\":" << bgi_covers.size()
              << ",\"realizable_violated_whole_AB\":" << bgi_ab_viol_whole
              << ",\"realizable_violated_at_B\":" << bgi_ab_viol_B
              << ",\"realizable_violated_any_pt\":" << bgi_ab_viol_any
              << ",\"min_slack_B_realizable\":\"" << bgi_ab_min_slack_B.str() << "\"}\n";
    std::cout << "    },\n";

    // Emit top 24 ranked entries (all violated realizable covers + tightest realizable covers across all tests)
    size_t emit_n = std::min<size_t>(ab_ranked_pool.size(), 24);
    std::cout << "    \"ranked_top_covers\": [\n";
    for (size_t i = 0; i < emit_n; ++i) {
        const auto& ev = ab_ranked_pool[i];
        auto znames = mask_to_zero_names(ev.zero_mask);
        std::cout << "      {\"rank\":" << (i + 1)
                  << ",\"test\":\"" << ev.test_name << "\",\"n_blocks\":" << ev.n_blocks
                  << ",\"zero_regions\":[";
        for (size_t k = 0; k < znames.size(); ++k) { if (k) std::cout << ","; std::cout << "\"" << znames[k] << "\""; }
        std::cout << "],\"realizable_on_AB\":" << (ev.realizable_on_AB ? "true" : "false")
                  << ",\"realizable_at_B\":" << (ev.realizable_at_B ? "true" : "false")
                  << ",\"violated_on_whole_AB\":" << (ev.violated_on_whole_AB ? "true" : "false")
                  << ",\"violated_at_B\":" << (ev.violated_at_B ? "true" : "false")
                  << ",\"violated_at_A\":" << (ev.violated_at_A ? "true" : "false")
                  << ",\"loads\":{";
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            if (pi) std::cout << ",";
            std::cout << "\"" << ab_pts[pi].label << "\":\"" << ev.loads[pi].str() << "\"";
        }
        std::cout << "},\"slacks\":{";
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            if (pi) std::cout << ",";
            std::cout << "\"" << ab_pts[pi].label << "\":\"" << ev.slacks[pi].str() << "\"";
        }
        std::cout << "},\"norm_slacks_over_K\":{";
        for (size_t pi = 0; pi < ab_pts.size(); ++pi) {
            if (pi) std::cout << ",";
            std::cout << "\"" << ab_pts[pi].label << "\":\"" << ev.norm_slacks[pi].str() << "\"";
        }
        std::cout << "},\"cover\":" << (ev.cover_json.empty() ? "null" : ev.cover_json) << "}"
                  << (i + 1 < emit_n ? "," : "") << "\n";
    }
    std::cout << "    ]\n";
    std::cout << "  },\n";

    std::cout << "  \"forcing_audit_193_162\": {\n";
    std::cout << "    \"free_identity_2cap_plus_L_minus_T_eq_JM\": " << (fa193.free_identity_ok ? "true" : "false") << ",\n";
    std::cout << "    \"u_v0_identities_ok\": " << (fa193.u_v0_identities_ok ? "true" : "false") << ",\n";
    std::cout << "    \"all_11_partition_trace_identities_ok\": " << (fa193.all_11_identities_ok ? "true" : "false") << ",\n";
    std::cout << "    \"zero_slack_corner\": " << (fa193.zero_slack_corner ? "true" : "false") << ",\n";
    std::cout << "    \"J\": \"" << fa193.J.str() << "\", \"Jp\": \"" << fa193.Jp.str() << "\",\n";
    std::cout << "    \"UGI_lb\": \"" << fa193.UGI_lb.str() << "\", \"ap\": \"" << fa193.ap.str() << "\",\n";
    std::cout << "    \"VGI_lb\": \"" << fa193.VGI_lb.str() << "\", \"a\": \"" << fa193.a.str() << "\",\n";
    std::cout << "    \"GI_lb\": \"" << fa193.GI_lb.str() << "\", \"GI_ub_zgi0\": \"" << fa193.GI_ub_zgi0.str() << "\",\n";
    std::cout << "    \"GI_lb_over_K\": \"" << fa193.GI_frac_K.str() << "\",\n";
    std::cout << "    \"forced_regions\": {";
    {
        bool first = true;
        for (const auto& [k, v] : fa193.forced_sizes) {
            if (!first) std::cout << ", ";
            first = false;
            std::cout << "\"" << k << "\": \"" << v.str() << "\"";
        }
    }
    std::cout << "}\n  },\n";

    std::cout << "  \"t5_death_proof_193_162\": {\n";
    std::cout << "    \"nonzero_live_vertices\": " << t5_death.nonzero_live_vertices << ",\n";
    std::cout << "    \"nonzero_edges\": " << t5_death.nonzero_edges << ",\n";
    std::cout << "    \"induced_is_tree\": " << (t5_death.induced_is_tree ? "true" : "false") << ",\n";
    std::cout << "    \"internal_cut_vertices\": [";
    for (size_t i = 0; i < t5_death.internal_vertices.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << "\"" << t5_death.internal_vertices[i] << "\"";
    }
    std::cout << "],\n";
    std::cout << "    \"live_total\": \"" << t5_death.live_total.str() << "\",\n";
    std::cout << "    \"doubling_slack_2T_minus_total\": \"" << t5_death.doubling_slack.str() << "\",\n";
    std::cout << "    \"min_internal_cut_cost\": \"" << t5_death.min_internal_cut_cost.str() << "\",\n";
    std::cout << "    \"structural_lower_bound\": \"" << t5_death.structural_lb.str() << "\",\n";
    std::cout << "    \"exhaustive_min_max_load\": \"" << t5_death.exhaustive_min_max_load.str() << "\",\n";
    std::cout << "    \"structural_and_exhaustive_agree\": " << (t5_death.structural_and_exhaustive_agree ? "true" : "false") << "\n";
    std::cout << "  },\n";

    std::cout << "  \"bgi_good_triple_4block\": {\n";
    std::cout << "    \"B_cap_G_cap_I_empty_verified\": true,\n";
    std::cout << "    \"live_vertices\": " << bgi_inst.graph.n << ",\n";
    std::cout << "    \"b4_antichains_count\": " << ac4.n_ac << ",\n";
    std::cout << "    \"covers_enumerated_mod_S4\": " << bgi_covers.size() << ",\n";
    std::cout << "    \"pairs_checked\": " << bgi_pairs << ",\n";
    std::cout << "    \"assignments_checked\": " << bgi_assigns << ",\n";
    std::cout << "    \"C01_Star_HalfSplits_reproduced\": " << (ok_c01 ? "true" : "false") << ",\n";
    std::cout << "    \"C02_Star_CentralArms_reproduced\": " << (ok_c02 ? "true" : "false") << ",\n";
    std::cout << "    \"at_193_162_egi0\": {\n";
    std::cout << "      \"doubles\": [\"" << fa193.GI_lb.str() << "\", \"" << fa193.hp.str() << "\", \"" << fa193.h.str() << "\"],\n";
    std::cout << "      \"sigma\": \"" << bgi_sigma_egi0.str() << "\",\n";
    std::cout << "      \"3K_minus_2T\": \"" << thr_3K_2T.str() << "\",\n";
    std::cout << "      \"margin_3K_minus_2T_minus_sigma\": \"" << (thr_3K_2T - bgi_sigma_egi0).str() << "\",\n";
    std::cout << "      \"5T_minus_3K\": \"" << thr_5T_3K.str() << "\",\n";
    std::cout << "      \"Q\": \"" << fa193.Q.str() << "\",\n";
    std::cout << "      \"Q_minus_GI\": \"" << (fa193.Q - fa193.GI_lb).str() << "\",\n";
    std::cout << "      \"arm_inequality_available\": " << (fa193.GI_lb <= fa193.Q ? "true" : "false") << ",\n";
    std::cout << "      \"2Q_over_3\": \"" << thr_2Q_3.str() << "\",\n";
    std::cout << "      \"GI_minus_2Q_over_3\": \"" << (fa193.GI_lb - thr_2Q_3).str() << "\",\n";
    std::cout << "      \"forbidden_interval\": [\"" << forb_lo.str() << "\", \"" << forb_hi.str() << "\"],\n";
    std::cout << "      \"GI_in_forbidden\": " << (in_open(fa193.GI_lb, forb_lo, forb_hi) ? "true" : "false") << ",\n";
    std::cout << "      \"h_in_forbidden\": " << (in_open(fa193.h, forb_lo, forb_hi) ? "true" : "false") << ",\n";
    std::cout << "      \"hp_in_forbidden\": " << (in_open(fa193.hp, forb_lo, forb_hi) ? "true" : "false") << ",\n";
    std::cout << "      \"C01_load\": \"" << bgi_c01_egi0.str() << "\",\n";
    std::cout << "      \"C02_load\": \"" << bgi_c02_egi0.str() << "\",\n";
    std::cout << "      \"exhaustive_min_max_load\": \"" << bgi_best_egi0.best_load.str() << "\",\n";
    std::cout << "      \"excludes_193_162\": " << (bgi_best_egi0.best_load <= Rat(162) ? "true" : "false") << "\n";
    std::cout << "    },\n";
    std::cout << "    \"at_193_162_egi_eq_10_over_7_Q_boundary\": {\n";
    std::cout << "      \"GI\": \"" << (fa193.GI_lb + Rat(10, 7)).str() << "\",\n";
    std::cout << "      \"Q_minus_GI\": \"" << (fa193.Q - (fa193.GI_lb + Rat(10, 7))).str() << "\",\n";
    std::cout << "      \"arm_inequality_available\": true,\n";
    std::cout << "      \"exhaustive_min_max_load\": \"" << bgi_best_eqQ.best_load.str() << "\",\n";
    std::cout << "      \"excludes_193_162\": " << (bgi_best_eqQ.best_load <= Rat(162) ? "true" : "false") << "\n";
    std::cout << "    },\n";
    std::cout << "    \"at_193_162_egimax_89_over_21\": {\n";
    std::cout << "      \"GI\": \"" << fa193.GI_ub_zgi0.str() << "\",\n";
    std::cout << "      \"sigma\": \"" << bgi_sigma_emax.str() << "\",\n";
    std::cout << "      \"Q_minus_GI\": \"" << (fa193.Q - fa193.GI_ub_zgi0).str() << "\",\n";
    std::cout << "      \"arm_inequality_available\": " << (fa193.GI_ub_zgi0 <= fa193.Q ? "true" : "false") << ",\n";
    std::cout << "      \"exhaustive_min_max_load\": \"" << bgi_best_emax.best_load.str() << "\",\n";
    std::cout << "      \"excludes_193_162\": " << (bgi_best_emax.best_load <= Rat(162) ? "true" : "false") << "\n";
    std::cout << "    },\n";
    std::cout << "    \"at_137_115_scaled_egi0\": {\n";
    std::cout << "      \"GI_lb\": \"" << fa137_sc.GI_lb.str() << "\",\n";
    std::cout << "      \"sigma\": \"" << bgi137_sigma.str() << "\",\n";
    std::cout << "      \"3K_minus_2T\": \"" << thr137_3K_2T.str() << "\",\n";
    std::cout << "      \"Q\": \"" << fa137_sc.Q.str() << "\",\n";
    std::cout << "      \"Q_minus_GI\": \"" << (fa137_sc.Q - fa137_sc.GI_lb).str() << "\",\n";
    std::cout << "      \"2Q_over_3\": \"" << thr137_2Q_3.str() << "\",\n";
    std::cout << "      \"arm_inequality_available\": " << (fa137_sc.GI_lb <= fa137_sc.Q ? "true" : "false") << ",\n";
    std::cout << "      \"exhaustive_min_max_load\": \"" << bgi_best_137sc.best_load.str() << "\",\n";
    std::cout << "      \"excludes_137_115\": " << (bgi_best_137sc.best_load <= Rat(115) ? "true" : "false") << "\n";
    std::cout << "    }\n";
    std::cout << "  },\n";

    std::cout << "  \"t6_f_subregion_branches_193_162\": [\n";
    for (size_t i = 0; i < t6_f_branches.size(); ++i) {
        const auto& fb = t6_f_branches[i];
        std::cout << "    {\"zero_f_atoms\":[";
        for (size_t k = 0; k < fb.zero_f_atoms.size(); ++k) {
            if (k) std::cout << ",";
            std::cout << "\"" << fb.zero_f_atoms[k] << "\"";
        }
        std::cout << "],\"live\":" << fb.live_vertices
                  << ",\"max_load_193_162\":\"" << fb.max_load_193_162.str() << "\""
                  << ",\"min_load_o1199\":\"" << fb.min_load_193_162_o1199.str() << "\""
                  << ",\"excludes_max\":" << (fb.excludes_max ? "true" : "false")
                  << ",\"excludes_min_o1199\":" << (fb.excludes_min_o1199 ? "true" : "false") << "}"
                  << (i + 1 < t6_f_branches.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n";

    std::cout << "  \"t5_hitting_pairs_zgi0\": [";
    for (size_t i = 0; i < t5_pairs_zgi0.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << "\"" << t5_pairs_zgi0[i] << "\"";
    }
    std::cout << "],\n";
    std::cout << "  \"t5_hitting_pairs_zgi1\": [";
    for (size_t i = 0; i < t5_pairs_zgi1.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << "\"" << t5_pairs_zgi1[i] << "\"";
    }
    std::cout << "],\n";
    std::cout << "  \"t5_zgi1_covers_enumerated\": " << t5_zgi1_covers.size() << ",\n";
    std::cout << "  \"t4_cegi_zgi1_has_full_live\": true,\n";
    std::cout << "  \"t4_cegi_zgi1_covers_enumerated\": 0,\n";
    std::cout << "  \"gi_entries_emitted\": " << gi_entries.size() << ",\n";
    std::cout << "  \"grand_covers_verified\": " << grand_covers << ",\n";
    std::cout << "  \"grand_pairs_checked\": " << grand_pairs << ",\n";
    std::cout << "  \"grand_assignments_checked\": " << grand_assigns << ",\n";
    std::cout << "  \"grand_uncovered\": " << grand_uncov << ",\n";
    std::cout << "  \"tests\": {\n";
    for (size_t ti = 0; ti < all_sweeps.size(); ++ti) {
        const auto& s = *all_sweeps[ti];
        std::cout << "    \"" << s.test_name << "\": {\n";
        std::cout << "      \"n_blocks\": " << s.n_blocks << ",\n";
        std::cout << "      \"distinct_graphs\": " << s.distinct_graphs << ",\n";
        std::cout << "      \"distinct_regimes\": " << s.regimes.size() << ",\n";
        std::cout << "      \"unique_covers_enumerated\": " << s.unique_covers_enumerated << ",\n";
        std::cout << "      \"pairs_checked\": " << s.total_pairs_checked << ",\n";
        std::cout << "      \"assignments_checked\": " << s.total_assignments_checked << ",\n";
        std::cout << "      \"uncovered\": " << s.total_uncovered << ",\n";
        std::cout << "      \"best_realizable_193_162_egi0\": \"" << s.best_realizable_193_162.str() << "\",\n";
        std::cout << "      \"best_realizable_193_162_egimax\": \"" << s.best_realizable_193_162_egimax.str() << "\",\n";
        std::cout << "      \"best_realizable_137_115_raw\": \"" << s.best_realizable_137_115_raw.str() << "\",\n";
        std::cout << "      \"best_realizable_137_115_scaled\": \"" << s.best_realizable_137_115_scaled.str() << "\",\n";
        std::cout << "      \"best_corner_ugi_vgi_zg_zi_zero_193_162\": \"" << s.best_corner_193_162.str() << "\",\n";
        std::cout << "      \"best_corner_ugi_vgi_zg_zi_zero_137_115_raw\": \"" << s.best_corner_137_115_raw.str() << "\",\n";
        std::cout << "      \"best_corner_ugi_vgi_zg_zi_zero_137_115_scaled\": \"" << s.best_corner_137_115_scaled.str() << "\",\n";
        std::cout << "      \"best_overall_branch_193_162\": \"" << s.best_overall_193_162.str() << "\",\n";
        std::cout << "      \"excludes_193_162_realizable\": " << (s.any_excludes_193_162_realizable ? "true" : "false") << ",\n";
        std::cout << "      \"excludes_193_162_any_emptiness_branch\": " << (s.any_excludes_193_162 ? "true" : "false") << ",\n";
        std::cout << "      \"base_best_cover\": " << (s.base_best_entry_json.empty() ? "null" : s.base_best_entry_json) << ",\n";
        std::cout << "      \"corner_best_cover\": " << (s.corner_best_entry_json.empty() ? "null" : s.corner_best_entry_json) << "\n";
        std::cout << "    }" << (ti + 1 < all_sweeps.size() ? "," : "") << "\n";
    }
    std::cout << "  },\n";

    std::cout << "  \"t5_emptiness_regimes\": [\n";
    for (size_t ri = 0; ri < st_t5.regimes.size(); ++ri) {
        const auto& r = st_t5.regimes[ri];
        auto znames = mask_to_zero_names(r.rep_zero_mask);
        std::cout << "    {\"zero_regions\":[";
        for (size_t i = 0; i < znames.size(); ++i) { if (i) std::cout << ","; std::cout << "\"" << znames[i] << "\""; }
        std::cout << "],\"branch_count\":" << r.branch_count
                  << ",\"n_live\":" << r.n_live_vertices
                  << ",\"n_covers\":" << r.n_covers
                  << ",\"min_max_load_193_162\":\"" << r.load_193_162.str() << "\""
                  << ",\"min_max_load_137_115_raw\":\"" << r.load_137_115_raw.str() << "\""
                  << ",\"min_max_load_137_115_scaled\":\"" << r.load_137_115_scaled.str() << "\""
                  << ",\"excludes_193_162\":" << (r.load_193_162 <= Rat(162) ? "true" : "false")
                  << ",\"best_cover\":" << r.best_entry_json << "}"
                  << (ri + 1 < st_t5.regimes.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n";

    std::cout << "  \"positive_controls\": {\n";
    std::cout << "    \"charge_covers_enumerated\": " << charge_covers.size() << ",\n";
    std::cout << "    \"charge_cover_A_reproduced\": " << (ok_cA ? "true" : "false") << ",\n";
    std::cout << "    \"charge_cover_A_match_idx\": " << match_cA << ",\n";
    std::cout << "    \"charge_cover_B_reproduced\": " << (ok_cB ? "true" : "false") << ",\n";
    std::cout << "    \"charge_cover_B_match_idx\": " << match_cB << ",\n";
    std::cout << "    \"pivot_covers_enumerated\": " << pivot_covers.size() << ",\n";
    std::cout << "    \"pivot_reproduced\": " << (ok_pv ? "true" : "false") << ",\n";
    std::cout << "    \"pivot_match_idx\": " << match_pv << ",\n";
    std::cout << "    \"star_C01_reproduced\": " << (ok_c01 ? "true" : "false") << ",\n";
    std::cout << "    \"star_C02_reproduced\": " << (ok_c02 ? "true" : "false") << "\n";
    std::cout << "  },\n";

    std::cout << "  \"negative_controls_passed\": " << nc_passed << ",\n";
    std::cout << "  \"negative_controls\": [\n";
    for (size_t i = 0; i < neg_ctrls.size(); ++i) {
        const auto& nr = neg_ctrls[i];
        std::cout << "    {\"id\":\"" << nr.id << "\",\"description\":\"" << json_escape(nr.description)
                  << "\",\"pairs_checked\":" << nr.pairs_checked
                  << ",\"assignments_checked\":" << nr.assignments_checked
                  << ",\"uncovered\":" << nr.uncovered
                  << ",\"first_bad_t1\":" << nr.first_bad_t1
                  << ",\"first_bad_t2\":" << nr.first_bad_t2
                  << ",\"rejected\":" << (nr.rejected ? "true" : "false") << "}"
                  << (i + 1 < neg_ctrls.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n";
    std::cout << "  \"verdict\": \"PASS\"\n";
    std::cout << "}\n";
    return 0;
}
