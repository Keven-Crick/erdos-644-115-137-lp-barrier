// Copyright (c) 2026 Keven Crick
// SPDX-License-Identifier: Apache-2.0
//
// Freestanding C++20 cross-checker for the slope-parametric constraint system (chain_system.py).
//
// The rows are rebuilt here without any Python output: each inequality is written in chart
// coordinates as a numeric function of (K, T, variables), and its integer form is recovered by
// probing one input at a time. The rebuilt rows are compared with every certificate row, all
// certificates are re-verified on the rebuilt rows with the shipped weights in __int128, and the
// systems at three slopes are hashed for comparison with the Python generator.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = std::int64_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i128 = __int128_t;

[[noreturn]] static void die(const std::string& m) { throw std::runtime_error(m); }

// ------------------------------------------------------------------------------------------
// Inputs, in units of 1/60 point so that halves, thirds and thirtieths stay integral
// ------------------------------------------------------------------------------------------
constexpr i64 UNIT = 60;

struct In {
    i128 K = 0, T = 0;
    i128 a = 0, b = 0, d = 0, h = 0, p = 0, q = 0, r = 0, x = 0, y = 0, z = 0;
    i128 aa = 0, bb = 0, cc = 0, hh = 0, ii = 0, ll = 0, zz = 0;
    i128 X = 0, Y = 0, w = 0, C = 0, Cp = 0, D = 0, Dp = 0, R = 0, S = 0, i = 0, j = 0, o = 0;
    i128 UG = 0, UI = 0, UGI = 0, U0 = 0, VG = 0, VI = 0, VGI = 0, V0 = 0;
    i128 ZG = 0, ZI = 0, ZGI = 0, Z0 = 0, XG = 0, X0 = 0, YI = 0, Y0 = 0, GI = 0, OGI = 0;
};
struct Field { const char* name; i128 In::*at; };
#define FIELD(n) {#n, &In::n}
static const Field FIELDS[] = {
    FIELD(a), FIELD(b), FIELD(d), FIELD(h), FIELD(p), FIELD(q), FIELD(r), FIELD(x), FIELD(y), FIELD(z),
    FIELD(aa), FIELD(bb), FIELD(cc), FIELD(hh), FIELD(ii), FIELD(ll), FIELD(zz),
    FIELD(X), FIELD(Y), FIELD(w), FIELD(C), FIELD(Cp), FIELD(D), FIELD(Dp), FIELD(R), FIELD(S),
    FIELD(i), FIELD(j), FIELD(o),
    FIELD(UG), FIELD(UI), FIELD(UGI), FIELD(U0), FIELD(VG), FIELD(VI), FIELD(VGI), FIELD(V0),
    FIELD(ZG), FIELD(ZI), FIELD(ZGI), FIELD(Z0), FIELD(XG), FIELD(X0), FIELD(YI), FIELD(Y0),
    FIELD(GI), FIELD(OGI)};
#undef FIELD
static const std::vector<std::string> GI_VARS = {"GI", "OGI", "U0", "UG", "UGI", "UI", "V0", "VG", "VGI",
                                                 "VI", "X0", "XG", "Y0", "YI", "Z0", "ZG", "ZGI", "ZI"};

static i128 part(i128 v, int n) {
    if (v % n != 0) die("inexact division");
    return v / n;
}

// ------------------------------------------------------------------------------------------
// Rows as numeric values of (left side - right side) >= 0, or > 0 when strict
// ------------------------------------------------------------------------------------------
struct Val { i128 v; bool strict; };

struct Gen {
    const In& n;
    std::vector<Val> out;
    i128 K, T, f, H0, Q, P, L, dl, JM, cap;
    explicit Gen(const In& in)
        : n(in), K(in.K), T(in.T), f(K - T), H0(2 * K - T), Q(2 * T - K), P(3 * T - 2 * K), L(4 * T - 3 * K),
          dl(6 * T - 5 * K), JM(11 * K - 13 * T), cap(7 * K - 8 * T) {}
    void ge(i128 l, i128 r) { out.push_back({l - r, false}); }
    void gt(i128 l, i128 r) { out.push_back({l - r, true}); }
    void le(i128 l, i128 r) { ge(r, l); }
    void lt(i128 l, i128 r) { gt(r, l); }

    bool middle(const std::string& s) {
        const auto [p, q, r, a, b, d, h] = std::array<i128, 7>{n.p, n.q, n.r, n.a, n.b, n.d, n.h};
        ge(p, q); ge(q, r); le(p, part(2 * Q, 3)); le(q, part(Q, 2)); le(h, p);
        le(a + q + r, K); le(b + p + r, K); le(d + p + q, K); le(a + b + d + h, K);
        const i128 tot = 3 * T - K;
        if (s.rfind("3p_", 0) == 0) {
            const int k = s.at(3) - '0';
            if (k < 0 || k > 2 || s.size() != 7 || s.substr(4, 2) != ":c") return false;
            const i128 side[3] = {p, q, r}, tr[3] = {a, b, d};
            le(p, f);
            const int m = s.at(6) - '0';
            if (m == 1 || m == 2) gt(side[k] + tr[k] + side[(k + m) % 3] + tr[(k + m) % 3], 2 * T);
            else if (m == 3) gt(a + b + d + p + q + r + tr[k] + 2 * side[k], 4 * T);
            else return false;
            return true;
        }
        gt(p, f);
        if (s.rfind("reg0", 0) == 0) { le(p + q + r, T); le(h, 0); le(b, q + f); }
        else if (s.rfind("reg1", 0) == 0) { ge(p + q + r, T); le(h + T, p + q + r); le(q + r, p + f); }
        else return false;
        const std::string t = s.substr(4);
        if (t == ":b1") gt(b + h + q, T);
        else if (t == ":b2") gt(d + h + r, T);
        else if (t == "_h:tot") { gt(h, 0); ge(b + d + 2 * h + p, tot); }
        else {
            gt(a + p, T);
            if (t == "_ex:e1") gt(2 * a + b + d + h + 3 * p + q + r, 4 * T);
            else if (t == "_ex:e2") gt(a + b + d + h + 3 * p, 4 * T - K);
            else if (t.rfind("_as0:a", 0) == 0 || t.rfind("_as1:a", 0) == 0) {
                const bool zero = t.at(3) == '0';
                const i128 near = zero ? d + p + r : b + p + q;
                gt(a + h + p + (zero ? b + q : d + r), 2 * T);
                if (t.size() != 7) return false;
                if (t.at(6) == '1') gt(near, T);
                else if (t.at(6) == '2') gt(near + a + p, 2 * T);
                else if (t.at(6) == '3') gt(b + d + h + 2 * p, tot);
                else return false;
            } else return false;
        }
        return true;
    }

    bool minimum(const std::string& s) {
        const auto [x, y, z, a, b, d, h] = std::array<i128, 7>{n.x, n.y, n.z, n.a, n.b, n.d, n.h};
        gt(x, part(2 * Q, 3)); le(y, x); le(z, y); le(2 * x + y, H0);
        if (s == "free:xyf") { le(x, y + f); return true; }
        if (s == "free:yub") { ge(y, H0 - part(4 * Q, 3)); return true; }
        const std::string g = s.substr(s.find(':') + 1);
        if (s.rfind("case1:", 0) == 0) {
            ge(x, y + P); le(b + 2 * x, H0); le(d + 2 * x, H0); le(a, x + f);
            if (g == "s") ge(x + y + z, T);
            else if (g == "p1") gt(a + b + x + y, 2 * T);
            else if (g == "p2") gt(a + d + x + z, 2 * T);
            else if (g == "p3") gt(2 * a + b + d + 3 * x + y + z, 4 * T);
            else return false;
            return true;
        }
        lt(x, y + P); le(a + x + y, H0); le(b + h + x, K);
        if (s.rfind("case2_0:", 0) == 0) lt(x, P);
        else if (s.rfind("case2_1:", 0) == 0) { ge(x, P); le(b + h + 2 * x, H0); }
        else return false;
        if (g == "q") le(x, z + f);
        else if (g == "l1") ge(b + h + y, T);
        else if (g == "l2") ge(a + 2 * x, 2 * T);
        else if (g == "tot") ge(b + h + 2 * x, 3 * T - K);
        else return false;
        return true;
    }

    bool gpos(const std::string& s) {
        const auto [x, y, z, a, h] = std::array<i128, 5>{n.x, n.y, n.z, n.a, n.h};
        le(2 * x + y, H0); le(y, x); gt(y, part(Q, 2)); lt(z + P, x + y); lt(h + x, 4 * f);
        le(a + x + z, K); le(a + h + x, K); le(z + f, x);
        if (s.rfind("c1:", 0) == 0) le(h + y + z, T); else gt(h + y + z, T);
        if (s == "c1:g1" || s == "c2:g6") gt(h + x, Q);
        else if (s == "c1:g2") gt(a + h + 2 * y + z, 2 * T);
        else if (s == "c1:g3") gt(a + h + x + y, 3 * T - K);
        else if (s == "c2:g4") gt(a + y, T);
        else if (s == "c2:g5") gt(h + z, T);
        else return false;
        return true;
    }

    bool orient(const std::string& g, const std::string& s) {
        const auto [aa, bb, cc, hh, ii, ll, zz] =
            std::array<i128, 7>{n.aa, n.bb, n.cc, n.hh, n.ii, n.ll, n.zz};
        gt(ll, L); gt(ii, L);
        if (g == "orientG") { le(ll, ii); le(2 * ii + ll, H0); }
        else { le(ii, ll); le(ii + 2 * ll, H0); gt(2 * ii, ll + part(Q, 2)); }
        lt(ii, f + zz); lt(P + zz, ii + ll); ge(cc, ii); le(cc + ii + ll, H0);
        if (g == "orientG") le(hh + ll + zz, 5 * f);
        else {
            le(cc + ll + zz, 2 * P);
            if (g == "orientI_bnd") le(hh + 2 * ll + zz, T + L); else le(hh + ll, f + cc);
        }
        le(aa + ll + zz, K); le(bb, f + zz);
        if (s == "base:a62") ge(aa, part(2 * Q, 3));
        else if (s == "base:b62") ge(bb, part(2 * Q, 3));
        else if (s == "base:sum") gt(aa + bb + ll, H0);
        else if (s.rfind("R3:", 0) == 0 && s.size() == 4) {
            gt(aa, part(Q, 2)); lt(P + bb, aa + ll);
            if (s[3] == '1') gt(bb + zz, T);
            else if (s[3] == '2') gt(aa + ii, T);
            else if (s[3] == '3') lt(ii + zz, f + ll);
            else if (s[3] == '4') gt(bb + ii, Q);
            else return false;
        } else if (s.rfind("R2:", 0) == 0 && s.size() == 4) {
            gt(bb, part(Q, 2)); lt(P + aa, bb + ll);
            if (s[3] == '1') gt(aa + hh + ll, T);
            else if (s[3] == '2') gt(bb + cc, T);
            else if (s[3] == '3') gt(aa + cc, Q);
            else if (s[3] == '4') gt(hh + 2 * ll, Q + bb);
            else if (s[3] == '5') gt(cc + ll, P + bb);
            else return false;
        } else return false;
        return true;
    }

    // ---- main chart, written in the coordinates of verify_nc09_162_193_feasible() ----------
    void base() {
        const i128 J = JM - 2 * n.X - n.Y, Jp = JM - n.X - 2 * n.Y;
        le(n.Y, n.X); gt(n.w, 0); lt(n.w, n.Y); ge(J, 0);
        le(n.C, J); ge(n.D + n.C, J); ge(n.R, n.C); le(n.D, J + n.w + n.R);
        le(n.Cp, Jp); ge(n.Dp + n.Cp, Jp); ge(n.S, n.Cp); le(n.Dp, Jp + n.w + n.S);
        le(n.X + n.D, cap); le(n.R, L + n.D); le(n.Y + n.Dp, cap); le(n.S, L + n.Dp);
        ge(n.p, L + n.X); lt(f + n.q, n.Y + n.p); le(n.i, n.q);
        le(2 * n.X + n.Y + n.o, 8 * K - 9 * T + n.w); le(n.o + n.p + n.q, K);
    }
    void ell(int e) {
        const i128 room = e ? n.D : n.Y;
        if (e) lt(n.D, n.Y); else ge(n.D, n.Y);
        le(n.X + room + n.p, 8 * K - 9 * T);
        if (e) le(n.D + n.j + n.w, 2 * n.Y); else le(n.j + n.w, n.Y);
    }
    void strongf() {
        gt(n.D + n.Y + n.j + n.q, f + n.R + n.i + n.w);
        gt(n.Y + n.j + n.o + n.q, P + n.i + n.w);
        gt(n.Y + n.i + n.j + n.o, 3 * f);
    }
    void alt(int a) { if (a) gt(n.i + 2 * n.j + n.o, P); else gt(n.X + n.j + n.q, 2 * f); }
    i128 bG() const { return cap + 3 * n.Y - 2 * n.X - 2 * n.w - n.R; }
    i128 bI() const { return cap + 3 * n.X - 2 * n.Y - 2 * n.w - n.S; }
    i128 lamGI(int b1) const { return dl + (b1 ? n.Y - n.X + n.w : n.D); }
    i128 lamIG(int b2) const { return dl + (b2 ? n.X - n.Y + n.w : n.Dp); }
    i128 lamIF(int b3) const { return dl + (b3 ? n.X - n.j : n.Dp); }

    bool mainChart(const std::string& g, const std::string& s) {
        const i128 x = L + n.X, y = L + n.Y, z = (2 * L - P) + n.X + n.Y - n.w;
        const i128 u = K - y - z, v = K - x - z;
        base();
        if (g == "strongF") {
            if (s.size() != 10 || s.rfind("loads_", 0) != 0) return false;
            const int e = s.at(6) - '0';
            ell(e);
            switch (s.at(9)) {
                case '1': gt(n.j, dl + n.Y); break;
                case '2': gt(n.Y, dl + 2 * n.X); break;
                case '3': gt(n.i, L + n.w); break;
                case '4': gt(n.j + n.w, dl + 2 * n.Y); break;
                case '5': gt(y + n.j + n.o, T); break;
                case '6': gt(z + n.q, T); break;
                case '7': ge(n.X + n.q, cap + (e ? n.Y - n.D : 0)); break;
                default: return false;
            }
            return true;
        }
        if (g == "offset") {
            if (s.size() < 7) return false;
            ell(s.at(1) - '0'); strongf(); alt(s.at(4) - '0');
            const std::string t = s.substr(6);
            if (t == "X") ge(n.X, part(H0, 30));
            else if (t == "X2Y") ge(n.X - 2 * n.Y, part(dl, 2));
            else if (t == "o") lt(n.o, L - JM);
            else return false;
            return true;
        }
        // Node: oI_(ok|hi)_e#a#[_###]
        const bool ok = s.rfind("oI_ok_", 0) == 0;
        if (s.size() < 10 || (!ok && s.rfind("oI_hi_", 0) != 0)) return false;
        gt(dl + 2 * n.Y, n.D + n.w);
        if (ok) {
            le(n.Cp + 2 * n.X + 2 * n.Y, JM + dl + n.w);
            lt(n.Dp + n.w, 3 * n.X);
            lt(n.Cp + n.Dp + 2 * n.Y, JM + dl + n.X);
        } else gt(n.Cp + 2 * n.X + 2 * n.Y, JM + dl + n.w);
        ell(s.at(7) - '0'); strongf(); alt(s.at(9) - '0');
        if (g == "prune0") return s.size() == 10;
        if (s.size() < 14) return false;
        const int b1 = s.at(11) - '0', b2 = s.at(12) - '0', b3 = s.at(13) - '0';
        if (b1) ge(n.D + n.X, n.Y + n.w); else le(n.D + n.X, n.Y + n.w);
        if (b2) ge(n.Dp + n.Y, n.X + n.w); else le(n.Dp + n.Y, n.X + n.w);
        if (b3) ge(n.Dp + n.j, n.X); else le(n.Dp + n.j, n.X);
        const std::string t = s.substr(14);
        if (g == "prune") return t.empty();
        const i128 c = x + n.C, cp = y + n.Cp, h = cap - n.X - n.D, hp = cap - n.Y - n.Dp;
        const i128 lGI = lamGI(b1), lIG = lamIG(b2), lIF = lamIF(b3);
        if (g == "cross_pre") {
            const std::string k = t.substr(1);
            if (k == "lGI") le(lGI, 0);
            else if (k == "lIG") le(lIG, 0);
            else if (k == "lIF") le(lIF, 0);
            else if (k == "aGI1") gt(lGI, dl + n.Y - n.X + n.w);
            else if (k == "aGI2") le(f + n.X - n.Y + lGI, 0);
            else if (k == "aIG1") gt(lIG, dl + n.X - n.Y + n.w);
            else if (k == "aIG2") le(f + n.Y - n.X + lIG, 0);
            else if (k == "aIF1") gt(lIF, dl + n.X - n.j);
            else if (k == "aIF2") le(f + n.Y - n.X + lIF, 0);
            else if (k == "cGb1") gt(2 * n.Y + n.D, JM + dl + n.R + n.w);
            else if (k == "cIb1") gt(2 * n.X + n.Dp, JM + dl + n.S + n.w);
            else if (k == "cGb2") gt(lGI, dl + n.D);
            else if (k == "cIb2g") gt(lIG, dl + n.Dp);
            else if (k == "cIb2f") gt(lIF, dl + n.Dp);
            else if (k == "2mG") gt(2 * h, Q);
            else if (k == "2mI") gt(2 * hp, Q);
            else if (k == "2mF") gt(2 * n.q, Q);
            else if (k == "mvG") gt(hp + v, T);
            else if (k == "muI") gt(h + u, T);
            else if (k == "muF") gt(n.q + u, T);
            else return false;
            return true;
        }
        auto partnerF = [&](char k) {
            if (k == '0') ge(n.p - n.q, y - f);
            else if (k == '1') ge(n.p + bI(), Q);
            else if (k == '2') ge(K - n.q - n.o + bI(), Q + lIF);
            else return false;
            return true;
        };
        auto partnerG = [&](char k) {
            if (k == '1') ge(c + bI(), Q);
            else if (k == '2') ge(x + n.R + bI(), Q + lIG);
            else if (k == '3') ge(h + n.R - n.C - lIG, part(Q, 2));
            else return false;
            return true;
        };
        auto partnerI = [&](char k) {
            if (k == '1') ge(cp + bG(), Q);
            else if (k == '2') ge(y + n.S + bG(), Q + lGI);
            else if (k == '3') ge(hp + n.S - n.Cp - lGI, part(Q, 2));
            else return false;
            return true;
        };
        if (g == "no14") {
            if (t == "_G1") ge(c - h, y - f);
            else if (t == "_I1") ge(cp - hp, x - f);
            else if (t == "_F4") ge(K - n.p - n.o - lIF, part(Q, 2));
            else return false;
            return true;
        }
        if (g == "noG4I4") return t.size() == 4 && partnerF(t[1]) && partnerG(t[2]) && partnerI(t[3]);

        const i128 e1 = bG() - (Q - y - n.S), e2 = bI() - (Q - x - n.R), e2C = bI() - (Q - x - n.C);
        // Section 9 goals for base double x0, trace bound d and slack e; k has the witness digit removed.
        auto goal9 = [&](const std::string& k, i128 x0, i128 d, i128 e) {
            if (k == "my") ge(e, 2 * y - x0 - 2 * f);
            else if (k == "3e") gt(3 * e, x0 - 2 * f);
            else if (k == "dP") ge(d, P);
            else if (k == "mqB") gt(part(x0 + 3 * e, 2) + d, T);
            else if (k == "1+2e") gt(K + 2 * e, 2 * Q);
            else if (k == "v") le(part(3 * x0 - e, 2), P);
            else if (k == "vp") le(4 * K - 3 * T, part(x0 + e, 2) + 2 * d);
            else if (k == "mbd") gt(part(3 * (x0 + e), 2), H0);
            else return false;
            return true;
        };
        auto strip = [](std::string k, char w) {
            const auto at = k.rfind(w);
            if (at == std::string::npos) die("witness digit missing in " + k);
            return k.erase(at, 1);
        };
        const i128 d1 = f + n.X - n.Y + lGI + bG(), d2 = f + n.Y - n.X + lIG + bI();
        if (g == "S9_core" || g == "S9_aux1" || g == "S9_aux2") {
            if (t.size() < 5 || !partnerG(t[1]) || !partnerI(t[2])) return false;
            gt(e1, 0); gt(e2, 0);
            if (g == "S9_core") {
                const std::string k = t.substr(4);
                return k.size() == 7 && goal9(strip(k.substr(0, 3), '1'), x, d1, e1) &&
                       goal9(strip(k.substr(4), '2'), y, d2, e2);
            }
            const bool one = g == "S9_aux1";
            const i128 x0 = one ? x : y, e = one ? e1 : e2;
            lt(e, 2 * y - x0 - 2 * f); le(3 * e, x0 - 2 * f);
            return goal9(strip(t.substr(4), one ? '1' : '2'), x0, one ? d1 : d2, e);
        }
        if (ok) return false;
        ge(cp - hp, x - f);
        if (g == "oIhi_I1_G4") return t.size() == 2 && partnerF(t[1]) && partnerG('3');
        if (t.size() < 3 || !partnerF(t[1]) || !partnerG(t[2])) return false;
        if (g == "oIhi_I1_prune") return t.size() == 3;
        if (g == "oIhi_I1_rpr") { ge(n.R - n.C, lIG); return t.substr(3) == "_1"; }
        if (g == "oIhi_I1_S9") {
            if (t.substr(3, 3) != "_0:") return false;
            le(n.R - n.C, lIG); gt(e2C, 0);
            return goal9(strip(t.substr(6), '2'), y, d2, e2C);
        }
        return false;
    }

    void eq(i128 l, i128 r) { ge(l, r); le(l, r); }
    bool joint(const std::string& s) {  // s = "@gi" or "@gi.arm*.adm*.gap*"
        const i128 x = L + n.X, y = L + n.Y, h = cap - n.X - n.D, hp = cap - n.Y - n.Dp;
        const i128 room = L + JM + n.w;
        eq(n.UG + n.UI + n.UGI + n.U0, room - n.X - 2 * n.Y);
        eq(n.VG + n.VI + n.VGI + n.V0, room - 2 * n.X - n.Y);
        eq(n.ZG + n.ZI + n.ZGI + n.Z0, (2 * L - P) + n.X + n.Y - n.w);
        eq(n.XG + n.X0, x); eq(n.YI + n.Y0, y); eq(n.XG, h); eq(n.YI, hp);
        eq(n.ZG + n.ZGI + n.UG + n.UGI, x + n.C); eq(n.ZI + n.ZGI + n.VI + n.VGI, y + n.Cp);
        eq(n.VG + n.VGI, L + n.D - n.R); eq(n.UI + n.UGI, L + n.Dp - n.S);
        le(n.ZG + n.ZGI, n.Y - n.w); le(n.ZI + n.ZGI, n.X - n.w);
        // Forcing rows by eliminating UG, UI, U0 (VI, VG, V0) from the partition, not as quoted.
        le((x + n.C) - (n.Y - n.w) + (L + n.Dp - n.S) - n.UGI, room - n.X - 2 * n.Y);
        le((y + n.Cp) - (n.X - n.w) + (L + n.D - n.R) - n.VGI, room - 2 * n.X - n.Y);
        eq(n.GI, n.ZGI + n.UGI + n.VGI + n.OGI); le(n.OGI, n.R - n.C); le(n.OGI, n.S - n.Cp);
        lt(n.GI + h + hp, 3 * K - 2 * T);
        if (s == "@gi") return true;
        if (s.find(".armlo") != std::string::npos) { le(n.GI, part(Q, 2)); lt(n.GI + h + hp, T); }
        else if (s.find(".armhi") != std::string::npos) {
            ge(n.GI, part(Q, 2)); le(n.GI, Q); lt(h + hp, n.GI + f);
        } else if (s.find(".armoff") != std::string::npos) gt(n.GI, Q);
        else return false;
        if (s.find(".admno") != std::string::npos) gt(n.GI, part(2 * Q, 3));
        else if (s.find(".admhp") != std::string::npos) { le(n.GI, part(2 * Q, 3)); gt(hp, part(Q, 2)); }
        else if (s.find(".admh") != std::string::npos) { le(n.GI, part(2 * Q, 3)); gt(h, part(Q, 2)); }
        else return false;
        if (s.find(".gaplo") != std::string::npos) le(n.GI, 2 * f);
        else if (s.find(".gaphi") != std::string::npos) ge(n.GI, y);
        else return false;
        return true;
    }

    void run(const std::string& label) {
        bool ok = false;
        const auto cut = label.find('/');
        if (label.at(0) == '@') ok = joint(label);
        else if (cut != std::string::npos) {
            const std::string g = label.substr(0, cut), s = label.substr(cut + 1);
            if (g == "middle") ok = middle(s);
            else if (g == "min") ok = minimum(s);
            else if (g == "gpos") ok = gpos(s);
            else if (g.rfind("orient", 0) == 0) ok = orient(g, s);
            else ok = mainChart(g, s);
        }
        if (!ok) die("unknown branch " + label);
    }
};

// ------------------------------------------------------------------------------------------
// Integer forms by probing
// ------------------------------------------------------------------------------------------
struct Form {
    bool strict = false;
    i64 div = 1, cK = 0, cT = 0;
    std::map<std::string, i64> coef;
    i128 constAt(i64 K, i64 T) const { return (i128)cK * K + (i128)cT * T; }
};

static std::vector<Val> evaluate(const std::string& label, const In& in) {
    Gen g(in);
    g.run(label);
    return std::move(g.out);
}

static std::vector<Form> probe(const std::string& label) {
    const std::vector<Val> zero = evaluate(label, In{});
    std::vector<Form> out(zero.size());
    std::vector<std::map<std::string, i64>> raw(zero.size());
    auto take = [&](const std::string& name, const In& in) {
        const std::vector<Val> val = evaluate(label, in);
        if (val.size() != zero.size()) die("row count depends on the inputs");
        for (size_t k = 0; k < val.size(); ++k)
            if (val[k].v != 0) raw[k][name] = (i64)val[k].v;
    };
    for (const Val& v : zero) if (v.v != 0) die("absolute constant in " + label);
    In in;
    in.K = UNIT; take("K", in);
    in = In{}; in.T = UNIT; take("T", in);
    In generic;
    generic.K = 193 * UNIT; generic.T = 162 * UNIT;
    i64 step = 7;
    std::map<std::string, i64> at{{"K", 193}, {"T", 162}};
    for (const Field& fl : FIELDS) {
        in = In{}; in.*(fl.at) = UNIT; take(fl.name, in);
        generic.*(fl.at) = (i128)step * UNIT; at[fl.name] = step; step += 4;
    }
    const std::vector<Val> check = evaluate(label, generic);
    for (size_t k = 0; k < out.size(); ++k) {
        i128 sum = 0;
        i64 div = 1;
        for (const auto& [name, v] : raw[k]) {
            sum += (i128)v * at.at(name);
            div = std::lcm(div, UNIT / std::gcd(UNIT, v));
        }
        if (sum != check[k].v || zero[k].strict != check[k].strict) die("row is not linear in " + label);
        out[k].strict = zero[k].strict;
        out[k].div = div;
        for (const auto& [name, v] : raw[k]) {
            const i64 c = v * div / UNIT;
            if (name == "K") out[k].cK = c;
            else if (name == "T") out[k].cT = c;
            else out[k].coef[name] = c;
        }
    }
    return out;
}

// ------------------------------------------------------------------------------------------
// CERTS_V1
// ------------------------------------------------------------------------------------------
struct Cert {
    std::string group, name;
    int ncols = 0, nrows = 0;
    i64 den = 1;
    std::vector<std::string> cols;
    std::vector<i64> w;
    std::vector<int> strict;
    std::vector<std::vector<i64>> rows;
    std::string label() const { return group + "/" + name; }
};

static std::vector<Cert> loadCerts(const std::string& path) {
    std::ifstream in(path);
    std::string tag;
    int total = 0;
    if (!(in >> tag >> total) || tag != "CERTS_V1" || total <= 0) die("bad certificate header");
    std::vector<Cert> out((size_t)total);
    for (Cert& c : out) {
        if (!(in >> tag >> c.group >> c.name >> c.ncols >> c.nrows >> c.den) || tag != "CERT") die("bad CERT line");
        if (c.ncols < 1 || c.ncols > 64 || c.nrows < 1 || c.nrows > 256 || c.den < 1) die("bad CERT sizes");
        c.cols.resize((size_t)c.ncols);
        c.w.resize((size_t)c.nrows);
        c.strict.resize((size_t)c.nrows);
        c.rows.assign((size_t)c.nrows, std::vector<i64>((size_t)c.ncols));
        if (!(in >> tag) || tag != "COLS") die("bad COLS line");
        for (auto& v : c.cols) in >> v;
        if (!(in >> tag) || tag != "W") die("bad W line");
        for (auto& v : c.w) in >> v;
        for (size_t k = 0; k < c.rows.size(); ++k) {
            if (!(in >> tag >> c.strict[k]) || tag != "R") die("bad R line");
            for (auto& v : c.rows[k]) in >> v;
        }
        if (!in || c.cols[0] != "H") die("truncated certificate");
    }
    return out;
}

// UNIT times a rebuilt row at the certificate's scale and sign: -den/div * (const, coeffs).
static std::vector<i128> certRow(const Cert& c, const Form& fm, i64 K, i64 T) {
    std::vector<i128> v((size_t)c.ncols, 0);
    v[0] = fm.constAt(K, T);
    size_t seen = 0;
    for (size_t j = 1; j < v.size(); ++j) {
        const auto it = fm.coef.find(c.cols[j]);
        if (it != fm.coef.end()) { v[j] = it->second; ++seen; }
    }
    if (seen != fm.coef.size()) die("variable outside the certificate columns in " + c.label());
    if (UNIT % fm.div != 0) die("denominator does not divide the unit in " + c.label());
    for (i128& e : v) e *= -(i128)c.den * (UNIT / fm.div);
    return v;
}

using System = std::vector<std::pair<bool, std::vector<i128>>>;

static System certSystem(const Cert& c, const std::vector<Form>& forms, i64 K, i64 T) {
    System s;
    for (const Form& fm : forms) s.emplace_back(fm.strict, certRow(c, fm, K, T));
    return s;
}

static bool sameRows(const Cert& c, const System& s) {
    if (s.size() != c.rows.size()) return false;
    for (size_t k = 0; k < s.size(); ++k) {
        if (s[k].first != (c.strict[k] == 1)) return false;
        for (size_t j = 0; j < s[k].second.size(); ++j)
            if (s[k].second[j] != (i128)UNIT * c.rows[k][j]) return false;
    }
    return true;
}

static i128 PEAK = 0;

// Farkas check: rows mean R.(H, vars) <= 0 (< 0 if strict), vars >= 0, H = 1.
static bool refutes(const System& s, const std::vector<i64>& w) {
    if (s.size() != w.size() || s.empty()) return false;
    const i128 LIMIT = (i128)1 << 110;
    std::vector<i128> sum(s[0].second.size(), 0);
    i128 strict = 0;
    for (size_t k = 0; k < s.size(); ++k) {
        if (w[k] < 0) return false;
        if (s[k].first) strict += w[k];
        for (size_t j = 0; j < sum.size(); ++j) {
            sum[j] += (i128)w[k] * s[k].second[j];
            const i128 mag = sum[j] < 0 ? -sum[j] : sum[j];
            if (mag > LIMIT) die("128-bit guard");
            PEAK = std::max(PEAK, mag);
        }
    }
    for (const i128 v : sum) if (v < 0) return false;
    return sum[0] > 0 || strict > 0;
}

// ------------------------------------------------------------------------------------------
// SHA-256 of the canonical text
// ------------------------------------------------------------------------------------------
class Sha256 {
    std::array<u32, 8> s{0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
                         0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
    std::array<unsigned char, 64> buf{};
    size_t fill = 0;
    u64 total = 0;
    static u32 rot(u32 v, int n) { return (v >> n) | (v << (32 - n)); }
    void block() {
        static constexpr u32 k[64] = {
            0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
            0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
            0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
            0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
            0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
            0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
            0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
            0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};
        std::array<u32, 64> m{};
        for (size_t i = 0; i < 16; ++i)
            m[i] = (u32)buf[4 * i] << 24 | (u32)buf[4 * i + 1] << 16 | (u32)buf[4 * i + 2] << 8 | (u32)buf[4 * i + 3];
        for (size_t i = 16; i < 64; ++i)
            m[i] = m[i - 16] + (rot(m[i - 15], 7) ^ rot(m[i - 15], 18) ^ (m[i - 15] >> 3)) + m[i - 7] +
                   (rot(m[i - 2], 17) ^ rot(m[i - 2], 19) ^ (m[i - 2] >> 10));
        auto v = s;
        for (size_t i = 0; i < 64; ++i) {
            const u32 t1 = v[7] + (rot(v[4], 6) ^ rot(v[4], 11) ^ rot(v[4], 25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) +
                           k[i] + m[i];
            const u32 t2 = (rot(v[0], 2) ^ rot(v[0], 13) ^ rot(v[0], 22)) +
                           ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            v = {t1 + t2, v[0], v[1], v[2], v[3] + t1, v[4], v[5], v[6]};
        }
        for (size_t i = 0; i < 8; ++i) s[i] += v[i];
        fill = 0;
    }
public:
    void add(const std::string& t) {
        for (const char ch : t) {
            buf[fill++] = (unsigned char)ch;
            ++total;
            if (fill == 64) block();
        }
    }
    std::string hex() {
        const u64 bits = total * 8;
        buf[fill++] = 0x80;
        if (fill > 56) { while (fill < 64) buf[fill++] = 0; block(); }
        while (fill < 56) buf[fill++] = 0;
        for (int i = 7; i >= 0; --i) buf[fill++] = (unsigned char)(bits >> (8 * i));
        block();
        std::string out;
        char two[9];
        for (const u32 v : s) { std::snprintf(two, sizeof two, "%08x", v); out += two; }
        return out;
    }
};

static std::string str(i128 v) {
    const bool neg = v < 0;
    if (neg) v = -v;
    std::string t;
    do { t.insert(t.begin(), (char)('0' + (int)(v % 10))); v /= 10; } while (v != 0);
    return neg ? "-" + t : t;
}

int main(int argc, char** argv) try {
    const std::vector<Cert> certs = loadCerts(argc > 1 ? argv[1] : "certs_115_137.dat");
    std::map<std::string, std::vector<Form>> forms;
    std::map<std::string, std::vector<std::string>> columns;
    for (const Cert& c : certs) {
        if (forms.count(c.label())) die("duplicate certificate " + c.label());
        forms[c.label()] = probe(c.label());
        auto& names = columns[c.label()];
        names.assign(c.cols.begin() + 1, c.cols.end());
        std::sort(names.begin(), names.end());
    }
    std::vector<std::string> suffixes{"@gi"};
    for (const char* arm : {"lo", "hi", "off"})
        for (const char* adm : {"h", "hp", "no"})
            for (const char* gap : {"lo", "hi"})
                suffixes.push_back(std::string("@gi.arm") + arm + ".adm" + adm + ".gap" + gap);
    for (const std::string& s : suffixes) { forms[s] = probe(s); columns[s] = GI_VARS; }

    // Every certificate row, and every certificate on the rebuilt rows.
    u64 rows = 0, exact = 0, refuted = 0;
    for (const Cert& c : certs) {
        const System s = certSystem(c, forms.at(c.label()), 137, 115);
        rows += s.size();
        exact += sameRows(c, s) ? 1 : 0;
        refuted += refutes(s, c.w) ? 1 : 0;
    }

    const i128 peak = PEAK;

    // Fail-closed controls. The weights cannot see a tightened row, a consistent renaming of the
    // variables or a slope above 115/137 (blind = true); the row comparison must stop those.
    using Mutate = std::function<System(const Cert&, System)>;
    struct Control { std::string name; bool blind; u64 verified, identical; };
    std::vector<Control> controls;
    auto control = [&](const std::string& name, bool blind, i64 K, i64 T, const Mutate& mutate) {
        Control r{name, blind, 0, 0};
        for (const Cert& c : certs) {
            const System s = mutate(c, certSystem(c, forms.at(c.label()), K, T));
            r.verified += refutes(s, c.w) ? 1 : 0;
            r.identical += sameRows(c, s) ? 1 : 0;
        }
        controls.push_back(r);
    };
    auto active = [](const Cert& c) {
        size_t k = 0;
        while (k < c.w.size() && c.w[k] == 0) ++k;
        if (k == c.w.size()) die("certificate without weights");
        return k;
    };
    const Mutate keep = [](const Cert&, System s) { return s; };
    control("active_constant_loosened_by_1", false, 137, 115, [&](const Cert& c, System s) {
        s[active(c)].second[0] -= UNIT;
        return s;
    });
    control("active_constant_tightened_by_1", true, 137, 115, [&](const Cert& c, System s) {
        s[active(c)].second[0] += UNIT;
        return s;
    });
    control("active_row_dropped", false, 137, 115, [&](const Cert& c, System s) {
        auto& r = s[active(c)];
        std::fill(r.second.begin(), r.second.end(), (i128)0);
        r.first = false;
        return s;
    });
    control("strict_flags_cleared", false, 137, 115, [](const Cert&, System s) {
        for (auto& r : s) r.first = false;
        return s;
    });
    control("inequalities_reversed", false, 137, 115, [](const Cert&, System s) {
        for (auto& r : s)
            for (i128& v : r.second) v = -v;
        return s;
    });
    control("rows_of_193_162", false, 193, 162, keep);
    control("K_and_T_swapped", true, 115, 137, keep);
    control("two_variables_exchanged_in_one_row", false, 137, 115, [&](const Cert& c, System s) {
        auto& r = s[active(c)].second;
        std::swap(r[r.size() - 1], r[r.size() - 2]);
        return s;
    });
    control("rows_rotated", false, 137, 115, [](const Cert&, System s) {
        std::rotate(s.begin(), s.begin() + 1, s.end());
        return s;
    });
    u64 rejected = 0;
    for (const Control& r : controls)
        if (r.identical < certs.size() && (r.verified < certs.size()) != r.blind) ++rejected;
    u64 badLabels = 0, badTried = 0;
    for (const char* bad : {"S9_core/oI_ok_e1a0_000_11_m1y", "cross_pre/oI_ok_e1a0_000:zz", "nope/x", "middle/3p_3:c1",
                            "oIhi_I1_G4/oI_ok_e1a0_100_0", "@gi.armxx.admno.gaphi"}) {
        ++badTried;
        try { probe(bad); } catch (const std::exception&) { ++badLabels; }
    }
    if (badLabels == badTried) ++rejected;

    Sha256 all;
    std::string perSlope;
    for (const auto& [K, T] : std::vector<std::pair<i64, i64>>{{137, 115}, {193, 162}, {6, 5}}) {
        Sha256 one;
        auto put = [&](const std::string& t) { all.add(t); one.add(t); };
        put("SLOPE " + str(K) + " " + str(T) + "\n");
        for (const auto& [label, fs] : forms) {
            put("B " + label + "\n");
            for (const Form& fm : fs) {
                std::string t = std::string(fm.strict ? "1 " : "0 ") + str(fm.div) + " " + str(fm.constAt(K, T));
                for (const auto& [name, c] : fm.coef) t += " " + name + "=" + str(c);
                put(t + "\n");
            }
            for (const std::string& v : columns.at(label)) put("0 1 0 " + v + "=1\n");
        }
        perSlope += std::string(perSlope.empty() ? "" : ", ") + "\"" + str(K) + "/" + str(T) + "\": \"" + one.hex() + "\"";
    }

    const bool pass = exact == certs.size() && refuted == certs.size() && rejected == controls.size() + 1;
    std::cout << "{\n  \"certificates\": " << certs.size() << ",\n  \"rows_compared\": " << rows
              << ",\n  \"certs_with_identical_rows\": " << exact << ",\n  \"certs_reverified\": " << refuted
              << ",\n  \"max_abs_partial_sum_x60\": " << str(peak) << ",\n  \"system_hash\": \"" << all.hex()
              << "\",\n  \"slope_hashes\": {" << perSlope << "},\n  \"controls\": {";
    for (size_t k = 0; k < controls.size(); ++k) {
        const Control& r = controls[k];
        std::cout << (k ? "," : "") << "\n    \"" << r.name << "\": {\"reverified\": " << r.verified
                  << ", \"identical\": " << r.identical << ", \"weights_blind\": " << (r.blind ? "true" : "false") << "}";
    }
    std::cout << "\n  },\n  \"malformed_labels_refused\": " << badLabels << ",\n  \"controls_rejected\": " << rejected
              << ",\n  \"controls_total\": " << controls.size() + 1 << ",\n  \"verdict\": \"" << (pass ? "PASS" : "FAIL")
              << "\"\n}\n";
    return pass ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << "FAIL " << e.what() << "\n";
    return 2;
}
