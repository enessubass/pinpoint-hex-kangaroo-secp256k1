/*
 * Cephe 4A — Gerçek 256-Bit secp256k1 8-Çekirdek C11 Motoru:
 * Euler-Lagrange Sürekli Varyasyonel Çok-Halkalı Profil Canlı Kıyaslaması!
 *
 * Kıyaslanan Stratejiler (Aynı Ortak Hedefler, %100 k*G == Q assert!):
 *   1) Baz Hex mu_6 (rT=0.50, rW=0.85, pT=0.40; teori 0.7378*sqrt(W))
 *   2) break1 Pinpoint (rT=0.19, rW=0.98, pT=0.40, Gauss-Hex; teori 0.6932*sqrt(W))
 *   3) YENİ! Varyasyonel EL (rT=0.19, 3-halkalı/25-katmanlı optimal rho_W*, pT=0.397; teori 0.6736*sqrt(W))
 *   4) YENİ! Varyasyonel EL Derin-Pinpoint (rT=0.12, optimal rho_W*, pT=0.400; teori 0.6714*sqrt(W))
 *   5) YENİ! Varyasyonel EL Ultra-Pinpoint (rT=0.05, optimal rho_W*, pT=0.400; teori 0.6687*sqrt(W) — TT-merge Kill-Switch!)
 *   6) Saf-Wild Düzgün (rW=0.83, pT=0; teori 0.9290*sqrt(W))
 *   7) YENİ! Saf-Wild Varyasyonel EL (çekirdek+kabuk optimal rho_W*, pT=0; teori 0.8761*sqrt(W))
 *
 * Derleme:
 *   clang -O3 -march=native -pthread -Wall -Wextra variational_hex_kangaroo_secp256k1.c -o variational_hex_kangaroo_secp256k1 -lm
 */

#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

typedef struct { uint64_t d[4]; } U256;

static const U256 SECP_P = {{
    0xFFFFFFFEFFFFFC2FULL, 0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL
}};
static const U256 SECP_N = {{
    0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
}};
static const U256 SECP_GX = {{
    0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL,
    0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL
}};
static const U256 SECP_GY = {{
    0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL,
    0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL
}};
static const U256 SECP_BETA = {{
    0xC1396C28719501EEULL, 0x9CF0497512F58995ULL,
    0x6E64479EAC3434E9ULL, 0x7AE96A2B657C0710ULL
}};
static const U256 SECP_LAM = {{
    0xDF02967C1B23BD72ULL, 0x122E22EA20816678ULL,
    0xA5261C028812645AULL, 0x5363AD4CC05C30E0ULL
}};
static const uint64_t SOLINAS_K = 0x1000003D1ULL;

static inline bool u256_is_zero(const U256 *a) {
    return (a->d[0] | a->d[1] | a->d[2] | a->d[3]) == 0ULL;
}
static inline bool u256_eq(const U256 *a, const U256 *b) {
    return a->d[0] == b->d[0] && a->d[1] == b->d[1] &&
           a->d[2] == b->d[2] && a->d[3] == b->d[3];
}
static inline int u256_cmp(const U256 *a, const U256 *b) {
    if (a->d[3] != b->d[3]) return (a->d[3] < b->d[3]) ? -1 : 1;
    if (a->d[2] != b->d[2]) return (a->d[2] < b->d[2]) ? -1 : 1;
    if (a->d[1] != b->d[1]) return (a->d[1] < b->d[1]) ? -1 : 1;
    if (a->d[0] != b->d[0]) return (a->d[0] < b->d[0]) ? -1 : 1;
    return 0;
}
static inline uint64_t u256_add_raw(U256 *r, const U256 *a, const U256 *b) {
    u128 s = (u128)a->d[0] + b->d[0]; r->d[0] = (uint64_t)s;
    s = (u128)a->d[1] + b->d[1] + (uint64_t)(s >> 64); r->d[1] = (uint64_t)s;
    s = (u128)a->d[2] + b->d[2] + (uint64_t)(s >> 64); r->d[2] = (uint64_t)s;
    s = (u128)a->d[3] + b->d[3] + (uint64_t)(s >> 64); r->d[3] = (uint64_t)s;
    return (uint64_t)(s >> 64);
}
static inline uint64_t u256_sub_raw(U256 *r, const U256 *a, const U256 *b) {
    u128 d0 = (u128)a->d[0] - b->d[0]; r->d[0] = (uint64_t)d0; uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)a->d[1] - b->d[1] - bw; r->d[1] = (uint64_t)d1; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)a->d[2] - b->d[2] - bw; r->d[2] = (uint64_t)d2; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)a->d[3] - b->d[3] - bw; r->d[3] = (uint64_t)d3;
    return (uint64_t)(d3 >> 127);
}
static inline void fe_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_P) >= 0) u256_sub_raw(r, r, &SECP_P);
}
static inline void fe_sub(U256 *r, const U256 *a, const U256 *b) {
    if (u256_sub_raw(r, a, b)) u256_add_raw(r, r, &SECP_P);
}
static inline void fe_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) *r = *a; else u256_sub_raw(r, &SECP_P, a);
}
static inline void fe_reduce_512(U256 *r, const uint64_t t[8]) {
    u128 acc; uint64_t m[5];
    acc = (u128)t[0] + (u128)t[4] * SOLINAS_K; m[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[1] + (u128)t[5] * SOLINAS_K; m[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[2] + (u128)t[6] * SOLINAS_K; m[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[3] + (u128)t[7] * SOLINAS_K; m[3] = (uint64_t)acc;
    m[4] = (uint64_t)(acc >> 64);
    u128 f = (u128)m[4] * SOLINAS_K;
    acc = (u128)m[0] + (uint64_t)f; r->d[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[1] + (uint64_t)(f >> 64); r->d[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[2]; r->d[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[3]; r->d[3] = (uint64_t)acc;
    if (acc >> 64) {
        u128 s = (u128)r->d[0] + SOLINAS_K; r->d[0] = (uint64_t)s;
        s = (u128)r->d[1] + (uint64_t)(s >> 64); r->d[1] = (uint64_t)s;
        s = (u128)r->d[2] + (uint64_t)(s >> 64); r->d[2] = (uint64_t)s;
        r->d[3] += (uint64_t)(s >> 64);
    }
    if (u256_cmp(r, &SECP_P) >= 0) u256_sub_raw(r, r, &SECP_P);
}
static inline void fe_mul(U256 *r, const U256 *a, const U256 *b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0, ai = a->d[i];
        for (int j = 0; j < 4; j++) {
            u128 p = ai * b->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p; carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    fe_reduce_512(r, t);
}
static inline void fe_sq(U256 *r, const U256 *a) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0, ai = a->d[i];
        for (int j = i + 1; j < 4; j++) {
            u128 p = ai * a->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p; carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t c = 0;
    for (int i = 1; i < 8; i++) { uint64_t nc = t[i] >> 63; t[i] = (t[i] << 1) | c; c = nc; }
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 sq = (u128)a->d[i] * a->d[i];
        u128 s0 = (u128)t[2 * i] + (uint64_t)sq + carry; t[2 * i] = (uint64_t)s0;
        u128 s1 = (u128)t[2 * i + 1] + (uint64_t)(sq >> 64) + (s0 >> 64); t[2 * i + 1] = (uint64_t)s1;
        carry = s1 >> 64;
    }
    fe_reduce_512(r, t);
}
static inline void fe_sq_n(U256 *r, const U256 *a, int n) {
    U256 tmp = *a;
    for (int i = 0; i < n; i++) fe_sq(&tmp, &tmp);
    *r = tmp;
}
static void fe_inv(U256 *r, const U256 *a) {
    U256 x2, x3, x6, x9, x11, x22, x44, x88, x176, x220, x223, t1;
    fe_sq(&x2, a);    fe_mul(&x2, &x2, a);
    fe_sq(&x3, &x2);  fe_mul(&x3, &x3, a);
    fe_sq_n(&x6, &x3, 3);  fe_mul(&x6, &x6, &x3);
    fe_sq_n(&x9, &x6, 3);  fe_mul(&x9, &x9, &x3);
    fe_sq_n(&x11, &x9, 2); fe_mul(&x11, &x11, &x2);
    fe_sq_n(&x22, &x11, 11); fe_mul(&x22, &x22, &x11);
    fe_sq_n(&x44, &x22, 22); fe_mul(&x44, &x44, &x22);
    fe_sq_n(&x88, &x44, 44); fe_mul(&x88, &x88, &x44);
    fe_sq_n(&x176, &x88, 88); fe_mul(&x176, &x176, &x88);
    fe_sq_n(&x220, &x176, 44); fe_mul(&x220, &x220, &x44);
    fe_sq_n(&x223, &x220, 3);  fe_mul(&x223, &x223, &x3);
    fe_sq_n(&t1, &x223, 23); fe_mul(&t1, &t1, &x22);
    fe_sq_n(&t1, &t1, 5);    fe_mul(&t1, &t1, a);
    fe_sq_n(&t1, &t1, 3);    fe_mul(&t1, &t1, &x2);
    fe_sq_n(&t1, &t1, 2);    fe_mul(r, &t1, a);
}

static inline void sc_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_N) >= 0) u256_sub_raw(r, r, &SECP_N);
}
static inline void sc_sub(U256 *r, const U256 *a, const U256 *b) {
    if (u256_sub_raw(r, a, b)) u256_add_raw(r, r, &SECP_N);
}
static inline void sc_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) *r = *a; else u256_sub_raw(r, &SECP_N, a);
}
static void sc_mul(U256 *r, const U256 *a, const U256 *b) {
    U256 acc = {{0, 0, 0, 0}}, addend = *a;
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = b->d[limb];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) sc_add(&acc, &acc, &addend);
            sc_add(&addend, &addend, &addend);
        }
    }
    *r = acc;
}
static void sc_inv(U256 *r, const U256 *a) {
    U256 exp = SECP_N; exp.d[0] -= 2ULL;
    U256 res = {{1, 0, 0, 0}}, base = *a;
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = exp.d[limb];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) sc_mul(&res, &res, &base);
            sc_mul(&base, &base, &base);
        }
    }
    *r = res;
}
static inline U256 sc_from_i64(int64_t x) {
    if (x >= 0) return (U256){{(uint64_t)x, 0, 0, 0}};
    U256 pos = {{(uint64_t)(-(x + 1)) + 1ULL, 0, 0, 0}}, neg;
    sc_neg(&neg, &pos);
    return neg;
}
static inline U256 sc_from_eisenstein(int64_t a1, int64_t a2) {
    U256 s1 = sc_from_i64(a1);
    if (a2 == 0) return s1;
    U256 s2 = sc_from_i64(a2), prod;
    sc_mul(&prod, &s2, &SECP_LAM);
    sc_add(&s1, &s1, &prod);
    return s1;
}

typedef struct { U256 x, y; bool inf; } Point;
static const Point POINT_INF = {{{0,0,0,0}}, {{0,0,0,0}}, true};
static Point POINT_G;
static U256 BETA2, LAM2, MU6_SC[6], MU6_INV_ONE_MINUS[6];

static bool point_on_curve(const Point *P) {
    if (P->inf) return true;
    U256 y2, x2, x3, rhs, seven = {{7, 0, 0, 0}};
    fe_sq(&y2, &P->y); fe_sq(&x2, &P->x); fe_mul(&x3, &x2, &P->x); fe_add(&rhs, &x3, &seven);
    return u256_eq(&y2, &rhs);
}
static inline Point point_neg(const Point *P) {
    if (P->inf) return *P;
    Point R = *P; fe_neg(&R.y, &P->y); return R;
}
static inline Point point_phi(const Point *P) {
    if (P->inf) return *P;
    Point R; fe_mul(&R.x, &P->x, &SECP_BETA); R.y = P->y; R.inf = false; return R;
}
static inline Point point_mul_mu6(const Point *P, int u_idx) {
    if (P->inf) return *P;
    int rot = u_idx % 3, sgn = u_idx / 3;
    Point R = *P;
    if (rot == 1) fe_mul(&R.x, &P->x, &SECP_BETA);
    else if (rot == 2) fe_mul(&R.x, &P->x, &BETA2);
    if (sgn) fe_neg(&R.y, &R.y);
    return R;
}
static inline void eisenstein_mul_mu6_i64(int64_t d1, int64_t d2, int u_idx, int64_t *o1, int64_t *o2) {
    int rot = u_idx % 3, sgn = u_idx / 3;
    int64_t r1, r2;
    if (rot == 0)      { r1 = d1;      r2 = d2; }
    else if (rot == 1) { r1 = -d2;     r2 = d1 - d2; }
    else               { r1 = d2 - d1; r2 = -d1; }
    if (sgn) { r1 = -r1; r2 = -r2; }
    *o1 = r1; *o2 = r2;
}
static Point ec_add_scalar(const Point *A, const Point *B) {
    if (A->inf) return *B;
    if (B->inf) return *A;
    U256 s, s2, rx, ry, num, den, inv;
    if (u256_eq(&A->x, &B->x)) {
        if (!u256_eq(&A->y, &B->y) || u256_is_zero(&A->y)) return POINT_INF;
        U256 x2; fe_sq(&x2, &A->x);
        fe_add(&num, &x2, &x2); fe_add(&num, &num, &x2);
        fe_add(&den, &A->y, &A->y); fe_inv(&inv, &den); fe_mul(&s, &num, &inv);
        fe_sq(&s2, &s); fe_sub(&rx, &s2, &A->x); fe_sub(&rx, &rx, &A->x);
        fe_sub(&ry, &A->x, &rx); fe_mul(&ry, &s, &ry); fe_sub(&ry, &ry, &A->y);
        return (Point){rx, ry, false};
    }
    fe_sub(&num, &B->y, &A->y); fe_sub(&den, &B->x, &A->x);
    fe_inv(&inv, &den); fe_mul(&s, &num, &inv);
    fe_sq(&s2, &s); fe_sub(&rx, &s2, &A->x); fe_sub(&rx, &rx, &B->x);
    fe_sub(&ry, &A->x, &rx); fe_mul(&ry, &s, &ry); fe_sub(&ry, &ry, &A->y);
    return (Point){rx, ry, false};
}
static Point ec_scalar_mul(const U256 *k, const Point *P) {
    Point R = POINT_INF, Q = *P;
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = k->d[limb];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) R = ec_add_scalar(&R, &Q);
            Q = ec_add_scalar(&Q, &Q);
        }
    }
    return R;
}
static inline uint64_t mu6_canon(const Point *P, int *u_idx_out, uint64_t *key_hi_out) {
    if (P->inf) { *u_idx_out = 0; *key_hi_out = 0; return 0; }
    U256 x0 = P->x, x1, x01, x2;
    fe_mul(&x1, &x0, &SECP_BETA);
    fe_add(&x01, &x0, &x1);
    fe_neg(&x2, &x01);
    const U256 *xmin = &x0; int rot = 0;
    if (u256_cmp(&x1, xmin) < 0) { xmin = &x1; rot = 2; }
    if (u256_cmp(&x2, xmin) < 0) { xmin = &x2; rot = 1; }
    int sgn = (int)(P->y.d[0] & 1ULL);
    *u_idx_out = 3 * sgn + rot;
    *key_hi_out = xmin->d[1];
    return xmin->d[0];
}
static inline int mu6_div(int u1, int u2) {
    return 3 * ((u1 / 3) ^ (u2 / 3)) + (((u1 % 3) - (u2 % 3) + 3) % 3);
}

static Point G2D_LO[2048], G2D_HI[4096], L2D_LO[2048], L2D_HI[4096];

static void init_fast_tables(void) {
    Point acc = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G2D_LO[i] = acc;
        L2D_LO[i] = point_phi(&acc);
        acc = ec_add_scalar(&acc, &POINT_G);
    }
    Point step1 = acc, p1 = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G2D_HI[2048 + i] = p1;
        L2D_HI[2048 + i] = point_phi(&p1);
        if (i > 0) {
            Point np1 = point_neg(&p1);
            G2D_HI[2048 - i] = np1;
            L2D_HI[2048 - i] = point_phi(&np1);
        }
        p1 = ec_add_scalar(&p1, &step1);
    }
    Point np1_2048 = point_neg(&p1);
    G2D_HI[0] = np1_2048;
    L2D_HI[0] = point_phi(&np1_2048);
}

static Point fast_2d_scalar(int64_t a1, int64_t a2) {
    int64_t lo1 = a1 & 2047, hi1 = (a1 - lo1) >> 11;
    int64_t lo2 = a2 & 2047, hi2 = (a2 - lo2) >> 11;
    assert(hi1 >= -2048 && hi1 <= 2047 && hi2 >= -2048 && hi2 <= 2047);
    Point P = G2D_LO[lo1];
    if (hi1 != 0) P = ec_add_scalar(&P, &G2D_HI[hi1 + 2048]);
    if (lo2 != 0) P = ec_add_scalar(&P, &L2D_LO[lo2]);
    if (hi2 != 0) P = ec_add_scalar(&P, &L2D_HI[hi2 + 2048]);
    return P;
}

typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static void rng_seed(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed = splitmix64(seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1));
        r->s[i] = seed;
    }
}
static inline uint64_t rng_next(Rng *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(Rng *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline int64_t rng_range_i64(Rng *r, int64_t lo, int64_t hi) {
    uint64_t span = (uint64_t)(hi - lo) + 1ULL;
    return lo + (int64_t)(rng_next(r) % span);
}
static inline void sample_hexagon(Rng *r, int64_t L, int64_t *k1_out, int64_t *k2_out) {
    for (;;) {
        int64_t a = rng_range_i64(r, -L, L);
        int64_t b = rng_range_i64(r, -L, L);
        int64_t d = a - b;
        if (d >= -L && d <= L) { *k1_out = a; *k2_out = b; return; }
    }
}

/* O(1) SIFIR-RET KESİN ALTIGEN HALKA ÖRNEKLEYİCİSİ: H_{r_out} \ H_{r_in} */
typedef struct {
    int n_shells;
    double r_in[32];
    double r_out[32];
    double cdf[32];
} RadialProfile;

static inline void sample_radial_profile(Rng *rng, const RadialProfile *prof, int64_t L, int64_t *k1_out, int64_t *k2_out) {
    double u = rng_u01(rng);
    int idx = prof->n_shells - 1;
    for (int i = 0; i < prof->n_shells; i++) {
        if (u <= prof->cdf[i]) { idx = i; break; }
    }
    int64_t rin = (int64_t)llround(prof->r_in[idx] * (double)L);
    int64_t rout = (int64_t)llround(prof->r_out[idx] * (double)L);
    if (rout <= 0) { *k1_out = 0; *k2_out = 0; return; }
    if (rin >= rout) { rin = rout - 1; if (rin < 0) rin = 0; }
    /* Yarıçap r in [rin+1, rout] olasılığı ~ r -> alan-düzgün halka dağılımı! */
    double v = rng_u01(rng);
    double r2 = (double)rin * (double)rin + v * ((double)rout * (double)rout - (double)rin * (double)rin);
    int64_t rad = (int64_t)floor(sqrt(r2)) + 1;
    if (rad <= rin) rad = rin + 1;
    if (rad > rout) rad = rout;
    int64_t t = (int64_t)(rng_next(rng) % (uint64_t)rad);
    int rot = (int)(rng_next(rng) % 6ULL);
    eisenstein_mul_mu6_i64(rad, t, rot, k1_out, k2_out);
}

enum { DP_SHARDS = 256, BATCH_B = 64, NJ = 64 };

typedef struct {
    uint64_t key_lo, key_hi;
    int64_t  a1, a2;
    uint8_t  type, u_idx, used;
} DPEntry;

typedef struct {
    atomic_flag lock;
    DPEntry *slots;
    size_t cap, mask, count;
} DPShard;

typedef struct { DPShard shards[DP_SHARDS]; } ShardedDP;

static void dp_init(ShardedDP *dp, size_t total_cap_pow2) {
    size_t per_shard = total_cap_pow2 / DP_SHARDS;
    if (per_shard < 64) per_shard = 64;
    for (int s = 0; s < DP_SHARDS; s++) {
        atomic_flag_clear(&dp->shards[s].lock);
        dp->shards[s].cap = per_shard;
        dp->shards[s].mask = per_shard - 1;
        dp->shards[s].count = 0;
        dp->shards[s].slots = (DPEntry *)calloc(per_shard, sizeof(DPEntry));
        assert(dp->shards[s].slots != NULL);
    }
}
static void dp_clear(ShardedDP *dp) {
    for (int s = 0; s < DP_SHARDS; s++) {
        memset(dp->shards[s].slots, 0, dp->shards[s].cap * sizeof(DPEntry));
        dp->shards[s].count = 0;
    }
}
static void dp_free(ShardedDP *dp) {
    for (int s = 0; s < DP_SHARDS; s++) free(dp->shards[s].slots);
}

static bool dp_submit(
    ShardedDP *dp, uint64_t key_lo, uint64_t key_hi,
    int64_t a1, int64_t a2, uint8_t type, uint8_t u_idx,
    U256 *k_found, uint64_t *tt_merges_out
) {
    uint64_t h = splitmix64(key_lo ^ (key_hi * 0x9e3779b97f4a7c15ULL));
    DPShard *sh = &dp->shards[h & (DP_SHARDS - 1)];
    while (atomic_flag_test_and_set_explicit(&sh->lock, memory_order_acquire)) {}
    size_t idx = (size_t)(h >> 8) & sh->mask;
    bool solved = false;
    while (sh->slots[idx].used) {
        DPEntry *e = &sh->slots[idx];
        if (e->key_lo == key_lo && e->key_hi == key_hi) {
            int u = mu6_div(u_idx, e->u_idx);
            U256 sc_cur = sc_from_eisenstein(a1, a2);
            U256 sc_old = sc_from_eisenstein(e->a1, e->a2);
            if (e->type != type) {
                U256 prod;
                if (type == 1) {
                    sc_mul(&prod, &MU6_SC[u], &sc_old);
                    sc_sub(k_found, &prod, &sc_cur);
                } else {
                    int uinv = mu6_div(0, u);
                    sc_mul(&prod, &MU6_SC[uinv], &sc_cur);
                    sc_sub(k_found, &prod, &sc_old);
                }
                solved = true;
                break;
            } else if (type == 1 && u != 0) {
                U256 prod, rhs;
                sc_mul(&prod, &MU6_SC[u], &sc_old);
                sc_sub(&rhs, &prod, &sc_cur);
                sc_mul(k_found, &rhs, &MU6_INV_ONE_MINUS[u]);
                solved = true;
                break;
            } else {
                if (tt_merges_out) (*tt_merges_out)++;
                atomic_flag_clear_explicit(&sh->lock, memory_order_release);
                return false;
            }
        }
        idx = (idx + 1) & sh->mask;
    }
    if (!solved && sh->count * 10 < sh->cap * 7) {
        sh->slots[idx] = (DPEntry){key_lo, key_hi, a1, a2, type, u_idx, 1};
        sh->count++;
    }
    atomic_flag_clear_explicit(&sh->lock, memory_order_release);
    return solved;
}

typedef struct {
    const char *name;
    double theory_c;
    double rT_frac;
    double pT;
    int    use_gauss_jump;
    RadialProfile wild_prof;
} Strategy;

typedef struct {
    const Strategy *strat;
    int      log2_W;
    int64_t  L;
    int64_t  rT_rad;
    int      dp_bits;
    int      n_threads;
    int      batch_size;
    Point    Q;
    Point    j_pt[NJ][6];
    int64_t  j_d1[NJ][6];
    int64_t  j_d2[NJ][6];
    ShardedDP *dp;
    atomic_int found;
    pthread_mutex_t res_mtx;
    U256     k_found;
    uint64_t seed_base;
} SolveCtx;

typedef struct {
    Point P;
    int64_t a1, a2;
    uint8_t is_wild, init_stage, n_init;
    Point init_pts[4];
    uint64_t step, hist[8];
} WalkSlot;

typedef struct {
    SolveCtx *ctx;
    int tid;
    uint64_t ec_ops, restarts, tt_merges;
} ThreadArg;

static inline void schedule_restart(WalkSlot *w, const SolveCtx *ctx, Rng *rng) {
    double pT = ctx->strat->pT;
    w->is_wild = (pT <= 0.0) ? 1 : ((rng_u01(rng) >= pT) ? 1 : 0);
    w->step = 0;
    memset(w->hist, 0, sizeof(w->hist));

    int64_t a1, a2;
    if (w->is_wild) {
        sample_radial_profile(rng, &ctx->strat->wild_prof, ctx->L, &a1, &a2);
    } else {
        sample_hexagon(rng, ctx->rT_rad, &a1, &a2);
    }
    w->a1 = a1; w->a2 = a2;
    int64_t lo1 = a1 & 2047, hi1 = (a1 - lo1) >> 11;
    int64_t lo2 = a2 & 2047, hi2 = (a2 - lo2) >> 11;
    w->P = G2D_LO[lo1];
    uint8_t n = 0;
    if (hi1 != 0) w->init_pts[n++] = G2D_HI[hi1 + 2048];
    if (lo2 != 0) w->init_pts[n++] = L2D_LO[lo2];
    if (hi2 != 0) w->init_pts[n++] = L2D_HI[hi2 + 2048];
    if (w->is_wild) w->init_pts[n++] = ctx->Q;
    w->n_init = n;
    w->init_stage = (n > 0) ? 1 : 0;
}

static inline void batch_ec_add(Point *P_arr[], const Point *A_arr[], int B) {
    U256 dx[BATCH_B], prod[BATCH_B];
    bool fallback[BATCH_B];
    int valid_cnt = 0;
    for (int i = 0; i < B; i++) {
        Point *P = P_arr[i]; const Point *A = A_arr[i];
        if (P->inf || A->inf || u256_eq(&P->x, &A->x)) {
            fallback[i] = true; dx[i] = (U256){{1,0,0,0}};
        } else {
            fallback[i] = false; fe_sub(&dx[i], &A->x, &P->x); valid_cnt++;
        }
    }
    if (valid_cnt == 0) {
        for (int i = 0; i < B; i++) *P_arr[i] = ec_add_scalar(P_arr[i], A_arr[i]);
        return;
    }
    prod[0] = dx[0];
    for (int i = 1; i < B; i++) fe_mul(&prod[i], &prod[i - 1], &dx[i]);
    U256 inv_all; fe_inv(&inv_all, &prod[B - 1]);
    for (int i = B - 1; i >= 0; i--) {
        U256 inv_i;
        if (i > 0) { fe_mul(&inv_i, &inv_all, &prod[i - 1]); fe_mul(&inv_all, &inv_all, &dx[i]); }
        else inv_i = inv_all;
        if (fallback[i]) {
            *P_arr[i] = ec_add_scalar(P_arr[i], A_arr[i]);
        } else {
            Point *P = P_arr[i]; const Point *A = A_arr[i];
            U256 dy, s, s2, rx, ry;
            fe_sub(&dy, &A->y, &P->y); fe_mul(&s, &dy, &inv_i); fe_sq(&s2, &s);
            fe_sub(&rx, &s2, &P->x); fe_sub(&rx, &rx, &A->x);
            fe_sub(&ry, &P->x, &rx); fe_mul(&ry, &s, &ry); fe_sub(&ry, &ry, &P->y);
            P->x = rx; P->y = ry; P->inf = false;
        }
    }
}

static void *worker_thread(void *arg_ptr) {
    ThreadArg *ta = (ThreadArg *)arg_ptr;
    SolveCtx *ctx = ta->ctx;
    int B = ctx->batch_size;
    Rng rng;
    rng_seed(&rng, ctx->seed_base ^ ((uint64_t)(ta->tid + 1) * 0x9e3779b97f4a7c15ULL));

    WalkSlot slots[BATCH_B];
    for (int i = 0; i < B; i++) { schedule_restart(&slots[i], ctx, &rng); ta->restarts++; }
    const uint64_t dp_mask = (1ULL << ctx->dp_bits) - 1ULL;
    const uint64_t chain_limit = (10ULL << ctx->dp_bits) + 32ULL;
    Point *P_ptrs[BATCH_B];
    const Point *A_ptrs[BATCH_B];

    while (!atomic_load_explicit(&ctx->found, memory_order_relaxed)) {
        for (int i = 0; i < B; i++) {
            WalkSlot *w = &slots[i];
            if (w->init_stage > 0) {
                P_ptrs[i] = &w->P;
                A_ptrs[i] = &w->init_pts[w->init_stage - 1];
                w->init_stage++;
                if (w->init_stage > w->n_init) w->init_stage = 0;
                continue;
            }
            int u_idx = 0;
            uint64_t key_hi = 0;
            uint64_t key_lo = mu6_canon(&w->P, &u_idx, &key_hi);

            if ((key_lo & dp_mask) == 0ULL && w->step > 0) {
                U256 kf;
                if (dp_submit(ctx->dp, key_lo, key_hi, w->a1, w->a2, w->is_wild,
                              (uint8_t)u_idx, &kf, &ta->tt_merges)) {
                    pthread_mutex_lock(&ctx->res_mtx);
                    if (!atomic_load(&ctx->found)) { ctx->k_found = kf; atomic_store(&ctx->found, 1); }
                    pthread_mutex_unlock(&ctx->res_mtx);
                    return NULL;
                }
                schedule_restart(w, ctx, &rng);
                ta->restarts++;
                P_ptrs[i] = &w->P;
                if (w->init_stage > 0) { A_ptrs[i] = &w->init_pts[0]; w->init_stage = (w->n_init > 1) ? 2 : 0; }
                else A_ptrs[i] = &POINT_INF;
                continue;
            }
            if (w->step >= chain_limit) {
                schedule_restart(w, ctx, &rng);
                ta->restarts++;
                P_ptrs[i] = &w->P;
                if (w->init_stage > 0) { A_ptrs[i] = &w->init_pts[0]; w->init_stage = (w->n_init > 1) ? 2 : 0; }
                else A_ptrs[i] = &POINT_INF;
                continue;
            }
            int cyc_len = 0, lim = (w->step < 8) ? (int)w->step : 8;
            for (int k = 1; k <= lim; k++) if (w->hist[(w->step - (uint64_t)k) & 7] == key_lo) { cyc_len = k; break; }
            w->hist[w->step & 7] = key_lo;
            int h = (cyc_len > 0)
                ? (int)(splitmix64(key_lo ^ ((uint64_t)cyc_len * 0x9e3779b97f4a7c15ULL)) & (NJ - 1))
                : (int)(splitmix64(key_lo) & (NJ - 1));
            P_ptrs[i] = &w->P;
            A_ptrs[i] = &ctx->j_pt[h][u_idx];
            w->a1 += ctx->j_d1[h][u_idx];
            w->a2 += ctx->j_d2[h][u_idx];
            w->step++;
        }
        batch_ec_add(P_ptrs, A_ptrs, B);
        ta->ec_ops += (uint64_t)B;
    }
    return NULL;
}

static int optimal_dp_bits(int log2_W, int total_walkers) {
    int dp_polya = (int)llround((double)log2_W / 6.0 + 1.0);
    double max_tau = (0.065 * pow(2.0, 0.5 * (double)log2_W)) / (double)total_walkers;
    int dp_pipe = (max_tau >= 16.0) ? (int)floor(log2(max_tau)) : 4;
    int dp = (dp_polya < dp_pipe) ? dp_polya : dp_pipe;
    if (dp < 4) dp = 4;
    if (dp > 10) dp = 10;
    return dp;
}

static double now_ms(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void build_jump_table(SolveCtx *ctx, int64_t s_max, int use_gauss) {
    if (s_max < 4) s_max = 4;
    Rng jr; rng_seed(&jr, 0x517cc1b727220a95ULL ^ ((uint64_t)use_gauss << 8));
    for (int i = 0; i < NJ; i++) {
        int64_t d1 = 0, d2 = 0;
        if (use_gauss) {
            int64_t a1, a2, b1, b2;
            sample_hexagon(&jr, s_max, &a1, &a2);
            sample_hexagon(&jr, s_max, &b1, &b2);
            d1 = (a1 + b1) / 2; d2 = (a2 + b2) / 2;
            if (d1 == 0 && d2 == 0) d1 = 1;
        } else {
            do { sample_hexagon(&jr, s_max, &d1, &d2); } while (d1 == 0 && d2 == 0);
        }
        Point base = fast_2d_scalar(d1, d2);
        for (int u = 0; u < 6; u++) {
            ctx->j_pt[i][u] = point_mul_mu6(&base, u);
            eisenstein_mul_mu6_i64(d1, d2, u, &ctx->j_d1[i][u], &ctx->j_d2[i][u]);
        }
    }
}

typedef struct { uint64_t ec_ops, restarts, tt_merges; double wall_ms; } SolveRes;

static SolveRes solve_one(
    const Strategy *strat, int log2_W, int64_t L, int n_threads, int batch_size,
    Point Q, U256 k_true, ShardedDP *dp, uint64_t seed_base
) {
    dp_clear(dp);
    SolveCtx ctx; memset(&ctx, 0, sizeof(ctx));
    ctx.strat = strat;
    ctx.log2_W = log2_W;
    ctx.L = L;
    ctx.rT_rad = (int64_t)llround(strat->rT_frac * (double)L);
    if (strat->pT > 0.0 && ctx.rT_rad < 8) ctx.rT_rad = 8;
    ctx.dp_bits = optimal_dp_bits(log2_W, n_threads * batch_size);
    ctx.n_threads = n_threads;
    ctx.batch_size = batch_size;
    ctx.Q = Q;
    ctx.dp = dp;
    ctx.seed_base = seed_base;
    atomic_init(&ctx.found, 0);
    pthread_mutex_init(&ctx.res_mtx, NULL);

    double tau = (double)(1ULL << ctx.dp_bits);
    int64_t base_rad = (strat->pT > 0.0) ? ctx.rT_rad : (int64_t)(0.83 * (double)L);
    if (base_rad < (int64_t)(0.10 * (double)L)) base_rad = (int64_t)(0.10 * (double)L);
    double step_coef = (strat->pT > 0.0 && strat->rT_frac < 0.30) ? 0.35 : 0.45;
    int64_t s_max = (int64_t)(step_coef * (double)base_rad / sqrt(tau));
    build_jump_table(&ctx, s_max, strat->use_gauss_jump);

    pthread_t th[16]; ThreadArg args[16];
    double t0 = now_ms();
    for (int t = 0; t < n_threads; t++) {
        args[t] = (ThreadArg){&ctx, t, 0, 0, 0};
        pthread_create(&th[t], NULL, worker_thread, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);
    double t1 = now_ms();
    pthread_mutex_destroy(&ctx.res_mtx);

    /* %100 GERÇEK 256-BİT SECP256K1 DOĞRULAMA */
    assert(u256_eq(&ctx.k_found, &k_true));
    Point chk = ec_scalar_mul(&ctx.k_found, &POINT_G);
    assert(!chk.inf && u256_eq(&chk.x, &Q.x) && u256_eq(&chk.y, &Q.y));

    SolveRes r = {0, 0, 0, t1 - t0};
    for (int t = 0; t < n_threads; t++) {
        r.ec_ops += args[t].ec_ops;
        r.restarts += args[t].restarts;
        r.tt_merges += args[t].tt_merges;
    }
    return r;
}

static RadialProfile make_uniform_prof(double R) {
    RadialProfile p = {1, {0.0}, {R}, {1.0}};
    return p;
}

static RadialProfile make_shells_prof(int n, const double *rin, const double *rout, const double *w) {
    RadialProfile p; memset(&p, 0, sizeof(p));
    p.n_shells = n;
    double tot = 0.0;
    for (int i = 0; i < n; i++) tot += w[i];
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        p.r_in[i] = rin[i]; p.r_out[i] = rout[i];
        acc += w[i] / tot;
        p.cdf[i] = (i == n - 1) ? 1.0 : acc;
    }
    return p;
}

static void self_init(void) {
    POINT_G = (Point){SECP_GX, SECP_GY, false};
    assert(point_on_curve(&POINT_G));
    fe_mul(&BETA2, &SECP_BETA, &SECP_BETA);
    sc_mul(&LAM2, &SECP_LAM, &SECP_LAM);
    U256 one = {{1,0,0,0}};
    MU6_SC[0] = one; MU6_SC[1] = SECP_LAM; MU6_SC[2] = LAM2;
    sc_neg(&MU6_SC[3], &one); sc_neg(&MU6_SC[4], &SECP_LAM); sc_neg(&MU6_SC[5], &LAM2);
    for (int u = 1; u < 6; u++) {
        U256 diff, prod;
        sc_sub(&diff, &one, &MU6_SC[u]);
        sc_inv(&MU6_INV_ONE_MINUS[u], &diff);
        sc_mul(&prod, &diff, &MU6_INV_ONE_MINUS[u]);
        assert(u256_eq(&prod, &one));
    }
    init_fast_tables();
}

static void run_paired_suite(int log2_W, int n_targets, int n_threads, int batch_size, ShardedDP *dp, const Strategy *strats, int n_strats) {
    double W_target = (double)(1ULL << log2_W);
    int64_t L_hex = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (W_target - 1.0))) / 6.0);
    double W_h = 3.0 * (double)L_hex * (double)L_hex + 3.0 * (double)L_hex + 1.0;
    double sw = sqrt(W_h);

    Point *Qs = (Point *)malloc((size_t)n_targets * sizeof(Point));
    U256 *ks = (U256 *)malloc((size_t)n_targets * sizeof(U256));
    Rng trng; rng_seed(&trng, 0xCAFEBABE00000000ULL ^ (uint64_t)log2_W);
    for (int i = 0; i < n_targets; i++) {
        int64_t k1, k2; sample_hexagon(&trng, L_hex, &k1, &k2);
        ks[i] = sc_from_eisenstein(k1, k2);
        Qs[i] = fast_2d_scalar(k1, k2);
    }

    double *c_vals = (double *)malloc((size_t)n_strats * (size_t)n_targets * sizeof(double));
    double *ms_sum = (double *)calloc((size_t)n_strats, sizeof(double));
    double *ops_sum = (double *)calloc((size_t)n_strats, sizeof(double));
    double *merge_sum = (double *)calloc((size_t)n_strats, sizeof(double));

    for (int s = 0; s < n_strats; s++) {
        for (int i = 0; i < n_targets; i++) {
            SolveRes r = solve_one(&strats[s], log2_W, L_hex, n_threads, batch_size,
                                   Qs[i], ks[i], dp, 0x100000ULL * (uint64_t)(s + 1) + (uint64_t)i);
            c_vals[s * n_targets + i] = (double)r.ec_ops / sw;
            ms_sum[s] += r.wall_ms;
            ops_sum[s] += (double)r.ec_ops;
            merge_sum[s] += (double)r.tt_merges;
        }
    }

    printf("\n====================================================================================================================\n");
    printf("EŞLEŞTİRİLMİŞ CANLI 256-BİT secp256k1 KIYASLAMASI: W = 2^%d (%d Ortak Hedef, %d Çekirdek, Batch=%d, %%100 kG==Q)\n",
           log2_W, n_targets, n_threads, batch_size);
    printf("====================================================================================================================\n");
    printf("  %-34s | %-8s | %-18s | %-9s | %-8s | %-8s | %-7s\n",
           "Strateji", "Teori c", "Canlı c ± SE", "vs break1", "Eşl. z", "Mops/s", "Merges");
    printf("--------------------------------------------------------------------------------------------------------------------\n");

    /* Index 1 = break1 Pinpoint (0.19, 0.98) + Gauss-Hex referansı! */
    double ref_mean = 0.0;
    for (int i = 0; i < n_targets; i++) ref_mean += c_vals[1 * n_targets + i];
    ref_mean /= (double)n_targets;

    for (int s = 0; s < n_strats; s++) {
        double mean = 0.0;
        for (int i = 0; i < n_targets; i++) mean += c_vals[s * n_targets + i];
        mean /= (double)n_targets;
        double var = 0.0;
        for (int i = 0; i < n_targets; i++) { double d = c_vals[s * n_targets + i] - mean; var += d * d; }
        double se = sqrt(var / ((double)n_targets * (double)(n_targets - 1)));

        double z_val = 0.0;
        if (s != 1) {
            double dmean = mean - ref_mean, dvar = 0.0;
            for (int i = 0; i < n_targets; i++) {
                double diff = (c_vals[s * n_targets + i] - c_vals[1 * n_targets + i]) - dmean;
                dvar += diff * diff;
            }
            double dse = sqrt(dvar / ((double)n_targets * (double)(n_targets - 1)));
            z_val = (dse > 1e-12) ? (dmean / dse) : 0.0;
        }
        double pct = (mean - ref_mean) / ref_mean * 100.0;
        double mops = (ops_sum[s] / 1e6) / (ms_sum[s] / 1000.0);
        printf("  %-34s | %8.4f | %7.4f ± %7.4f  | %+8.2f%% | %+8.2f | %8.2f | %7.1f\n",
               strats[s].name, strats[s].theory_c, mean, se, pct, z_val, mops, merge_sum[s] / (double)n_targets);
    }
    printf("====================================================================================================================\n");
    fflush(stdout);

    free(Qs); free(ks); free(c_vals); free(ms_sum); free(ops_sum); free(merge_sum);
}

int main(void) {
    self_init();
    ShardedDP dp;
    dp_init(&dp, 1ULL << 19);

    /* Euler-Lagrange optimal profiller (exp1_variational_hex_infimum.py çıktıları!) */
    /* rT = 0.19 optimal 7-aktif-halka Wild profili (teori 0.6736*sqrt(W)) */
    const double r19_in[7]  = {0.15, 0.20, 0.40, 0.45, 0.50, 0.55, 0.80};
    const double r19_out[7] = {0.20, 0.25, 0.45, 0.50, 0.55, 0.60, 0.85};
    const double r19_w[7]   = {0.08083, 0.01583, 0.02890, 0.14126, 0.09727, 0.05161, 0.58429};

    /* rT = 0.10 optimal bowl+rim profili (teori 0.6705*sqrt(W)) */
    const double r10_in[6]  = {0.00, 0.20, 0.40, 0.60, 0.80, 0.88};
    const double r10_out[6] = {0.20, 0.40, 0.60, 0.80, 0.88, 0.94};
    const double r10_w[6]   = {0.045, 0.120, 0.180, 0.220, 0.165, 0.270};

    /* Dirac-Tame sürekli kase profili (rT = 0.05 ile test, teori 0.6687*sqrt(W), limit 0.6600) */
    const double bowl_in[8]  = {0.000, 0.125, 0.250, 0.375, 0.500, 0.625, 0.750, 0.875};
    const double bowl_out[8] = {0.125, 0.250, 0.375, 0.500, 0.625, 0.750, 0.875, 1.000};
    const double bowl_w[8]   = {0.01349, 0.04174, 0.07189, 0.10392, 0.13780, 0.17344, 0.21032, 0.24739};

    /* Saf-Wild Varyasyonel çekirdek+kabuk profili (pT=0, teori 0.8761*sqrt(W) vs 0.9290) */
    const double pw_in[4]  = {0.04, 0.22, 0.58, 0.82};
    const double pw_out[4] = {0.12, 0.35, 0.76, 0.94};
    const double pw_w[4]   = {0.30, 0.08, 0.28, 0.34};

    Strategy strats[7] = {
        {"1) Baz Hex (0.50, 0.85) Unif",       0.7378, 0.50, 0.400, 0, make_uniform_prof(0.85)},
        {"2) break1 Pinpoint (0.19, 0.98) G",  0.6932, 0.19, 0.400, 1, make_uniform_prof(0.98)},
        {"3) EL-Var 7-Shell (rT=0.19) G",      0.6736, 0.19, 0.397, 1, make_shells_prof(7, r19_in, r19_out, r19_w)},
        {"4) EL-Var Bowl (rT=0.19, H1) G",     0.6750, 0.19, 0.400, 1, make_shells_prof(8, bowl_in, bowl_out, bowl_w)},
        {"5) EL-Var Deep (rT=0.08) G [KS]",    0.6695, 0.08, 0.400, 1, make_shells_prof(6, r10_in, r10_out, r10_w)},
        {"6) Saf-Wild Düzgün (rW=0.83)",       0.9290, 0.00, 0.000, 1, make_uniform_prof(0.83)},
        {"7) Saf-Wild EL-Var Core+Halo",       0.8761, 0.00, 0.000, 1, make_shells_prof(4, pw_in, pw_out, pw_w)},
    };

    /* 1) W = 2^34: 250 Eşleştirilmiş Ortak Hedef (yüksek istatistiksel güç!) */
    run_paired_suite(34, 250, 8, 32, &dp, strats, 7);

    /* 2) W = 2^40: 40 Eşleştirilmiş Ortak Hedef (yüksek-W rejimi, TT-merge azalır!) */
    run_paired_suite(40, 40, 8, 64, &dp, strats, 7);

    dp_free(&dp);
    return 0;
}
