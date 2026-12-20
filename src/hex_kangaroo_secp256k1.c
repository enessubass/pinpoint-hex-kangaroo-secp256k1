/*
 * Cephe 1 — Hedef 1:
 * Gerçek 256-Bit secp256k1 (p = 2^256 - 2^32 - 977, n = N_SEC, gerçek beta & lambda)
 * 8-Çekirdek C11 + Sharded DP + Montgomery Batch-Inversion (B = 64) Motoru!
 *
 * Karşılaştırılan Algoritmalar (Tümü %100 gerçek 256-bit secp256k1 & k*G == Q assert!):
 *   1) 1D Galbraith-Ruprai (mu_2)
 *   2) 2D Dikdörtgen Gaudry-Schost (mu_2)
 *   3) 2D Altıgen-Eisenstein mu_6 Baz (rT=0.50, rW=0.85, pT=0.40; teori 0.737*sqrt(W))
 *   4) YENİ! 2D Altıgen-Eisenstein mu_6 Pinpoint-Tame (rT=0.15, rW=1.00, pT=0.40; teori 0.684*sqrt(W))
 *   5) Saf-Wild mu_6 (Tame-siz, 60° |1 - zeta_6| = 1 çarpışmaları; teori 0.928*sqrt(W))
 *   6) Optimizasyon Kill-Switch: 12-yönlü / ağırlıklı sıçrama / Ultra-Pinpoint (rT=0.08)
 *   7) Çok-Hedefli (M-Target, M = 1, 4, 16, 64) Paylaşımlı Tame mu_6-Kangaroo (~0.8165/sqrt(M)*sqrt(W))
 *   8) 1, 2, 4, 8 Çekirdek Ölçeklenme Benchmarkı (W = 2^40)
 *
 * Derleme & Çalıştırma:
 *   clang -O3 -march=native -pthread -Wall -Wextra hex_kangaroo_secp256k1.c -o hex_kangaroo_secp256k1 -lm
 *   ./hex_kangaroo_secp256k1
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

/* ============================================================================
 * 1. GERÇEK 256-BİT SECP256K1 ALAN ARİTMETİĞİ (4x64 LİMB + SOLİNAS İNDİRGEME)
 * ============================================================================ */

typedef struct {
    uint64_t d[4]; /* little-endian: d[0] + d[1]*2^64 + d[2]*2^128 + d[3]*2^192 */
} U256;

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

/* beta^2 + beta + 1 = 0 (mod p), phi(x, y) = (beta*x, y) = lambda * P */
static const U256 SECP_BETA = {{
    0xC1396C28719501EEULL, 0x9CF0497512F58995ULL,
    0x6E64479EAC3434E9ULL, 0x7AE96A2B657C0710ULL
}};

static const U256 SECP_LAM = {{
    0xDF02967C1B23BD72ULL, 0x122E22EA20816678ULL,
    0xA5261C028812645AULL, 0x5363AD4CC05C30E0ULL
}};

static const uint64_t SOLINAS_K = 0x1000003D1ULL; /* 2^256 mod p = 2^32 + 977 */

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
    u128 s = (u128)a->d[0] + b->d[0];
    r->d[0] = (uint64_t)s;
    s = (u128)a->d[1] + b->d[1] + (uint64_t)(s >> 64);
    r->d[1] = (uint64_t)s;
    s = (u128)a->d[2] + b->d[2] + (uint64_t)(s >> 64);
    r->d[2] = (uint64_t)s;
    s = (u128)a->d[3] + b->d[3] + (uint64_t)(s >> 64);
    r->d[3] = (uint64_t)s;
    return (uint64_t)(s >> 64);
}

static inline uint64_t u256_sub_raw(U256 *r, const U256 *a, const U256 *b) {
    u128 d0 = (u128)a->d[0] - b->d[0];
    r->d[0] = (uint64_t)d0;
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)a->d[1] - b->d[1] - bw;
    r->d[1] = (uint64_t)d1;
    bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)a->d[2] - b->d[2] - bw;
    r->d[2] = (uint64_t)d2;
    bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)a->d[3] - b->d[3] - bw;
    r->d[3] = (uint64_t)d3;
    return (uint64_t)(d3 >> 127);
}

static inline void fe_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_P) >= 0) {
        u256_sub_raw(r, r, &SECP_P);
    }
}

static inline void fe_sub(U256 *r, const U256 *a, const U256 *b) {
    uint64_t bw = u256_sub_raw(r, a, b);
    if (bw) {
        u256_add_raw(r, r, &SECP_P);
    }
}

static inline void fe_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) {
        *r = *a;
    } else {
        u256_sub_raw(r, &SECP_P, a);
    }
}

static inline void fe_reduce_512(U256 *r, const uint64_t t[8]) {
    /* Fold t[4..7] * SOLINAS_K into t[0..3] */
    u128 acc;
    uint64_t m[5];
    acc = (u128)t[0] + (u128)t[4] * SOLINAS_K;
    m[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[1] + (u128)t[5] * SOLINAS_K;
    m[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[2] + (u128)t[6] * SOLINAS_K;
    m[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[3] + (u128)t[7] * SOLINAS_K;
    m[3] = (uint64_t)acc;
    m[4] = (uint64_t)(acc >> 64);

    /* Second fold: m[4] * SOLINAS_K (< 2^68) into m[0..3] */
    u128 f = (u128)m[4] * SOLINAS_K;
    acc = (u128)m[0] + (uint64_t)f;
    r->d[0] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[1] + (uint64_t)(f >> 64);
    r->d[1] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[2];
    r->d[2] = (uint64_t)acc;
    acc = (acc >> 64) + (u128)m[3];
    r->d[3] = (uint64_t)acc;
    uint64_t c = (uint64_t)(acc >> 64);

    /* Final canonical reduction into [0, p-1] */
    if (c) {
        u128 s = (u128)r->d[0] + SOLINAS_K;
        r->d[0] = (uint64_t)s;
        s = (u128)r->d[1] + (uint64_t)(s >> 64);
        r->d[1] = (uint64_t)s;
        s = (u128)r->d[2] + (uint64_t)(s >> 64);
        r->d[2] = (uint64_t)s;
        r->d[3] += (uint64_t)(s >> 64);
    }
    if (u256_cmp(r, &SECP_P) >= 0) {
        u256_sub_raw(r, r, &SECP_P);
    }
}

static inline void fe_mul(U256 *r, const U256 *a, const U256 *b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        u128 ai = a->d[i];
        for (int j = 0; j < 4; j++) {
            u128 p = ai * b->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p;
            carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    fe_reduce_512(r, t);
}

static inline void fe_sq(U256 *r, const U256 *a) {
    uint64_t t[8] = {0};
    /* Off-diagonal products (doubled) */
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        u128 ai = a->d[i];
        for (int j = i + 1; j < 4; j++) {
            u128 p = ai * a->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)p;
            carry = p >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    /* Shift left by 1 */
    uint64_t c = 0;
    for (int i = 1; i < 8; i++) {
        uint64_t nc = t[i] >> 63;
        t[i] = (t[i] << 1) | c;
        c = nc;
    }
    /* Add diagonal squares */
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 sq = (u128)a->d[i] * a->d[i];
        u128 s0 = (u128)t[2 * i] + (uint64_t)sq + carry;
        t[2 * i] = (uint64_t)s0;
        u128 s1 = (u128)t[2 * i + 1] + (uint64_t)(sq >> 64) + (s0 >> 64);
        t[2 * i + 1] = (uint64_t)s1;
        carry = s1 >> 64;
    }
    fe_reduce_512(r, t);
}

static inline void fe_sq_n(U256 *r, const U256 *a, int n) {
    U256 tmp = *a;
    for (int i = 0; i < n; i++) fe_sq(&tmp, &tmp);
    *r = tmp;
}

/* Optimal secp256k1 Fermat a^(p-2) toplama zinciri (255 kare + 15 çarpım, branchless!) */
static void fe_inv(U256 *r, const U256 *a) {
    U256 x2, x3, x6, x9, x11, x22, x44, x88, x176, x220, x223, t1;
    fe_sq(&x2, a);    fe_mul(&x2, &x2, a);       /* 2^2 - 1 */
    fe_sq(&x3, &x2);  fe_mul(&x3, &x3, a);       /* 2^3 - 1 */
    fe_sq_n(&x6, &x3, 3);  fe_mul(&x6, &x6, &x3); /* 2^6 - 1 */
    fe_sq_n(&x9, &x6, 3);  fe_mul(&x9, &x9, &x3); /* 2^9 - 1 */
    fe_sq_n(&x11, &x9, 2); fe_mul(&x11, &x11, &x2); /* 2^11 - 1 */
    fe_sq_n(&x22, &x11, 11); fe_mul(&x22, &x22, &x11); /* 2^22 - 1 */
    fe_sq_n(&x44, &x22, 22); fe_mul(&x44, &x44, &x22); /* 2^44 - 1 */
    fe_sq_n(&x88, &x44, 44); fe_mul(&x88, &x88, &x44); /* 2^88 - 1 */
    fe_sq_n(&x176, &x88, 88); fe_mul(&x176, &x176, &x88); /* 2^176 - 1 */
    fe_sq_n(&x220, &x176, 44); fe_mul(&x220, &x220, &x44); /* 2^220 - 1 */
    fe_sq_n(&x223, &x220, 3);  fe_mul(&x223, &x223, &x3);  /* 2^223 - 1 */
    /* bits 32..0 = 0 + 22 ones + 0000 + 1 + 0 + 11 + 0 + 1 */
    fe_sq_n(&t1, &x223, 23); fe_mul(&t1, &t1, &x22);
    fe_sq_n(&t1, &t1, 5);    fe_mul(&t1, &t1, a);
    fe_sq_n(&t1, &t1, 3);    fe_mul(&t1, &t1, &x2);
    fe_sq_n(&t1, &t1, 2);    fe_mul(r, &t1, a);
}

/* ============================================================================
 * 2. 256-BİT SKALER ARİTMETİĞİ (MOD SECP_N)
 * ============================================================================ */

static inline void sc_add(U256 *r, const U256 *a, const U256 *b) {
    uint64_t c = u256_add_raw(r, a, b);
    if (c || u256_cmp(r, &SECP_N) >= 0) {
        u256_sub_raw(r, r, &SECP_N);
    }
}

static inline void sc_sub(U256 *r, const U256 *a, const U256 *b) {
    uint64_t bw = u256_sub_raw(r, a, b);
    if (bw) {
        u256_add_raw(r, r, &SECP_N);
    }
}

static inline void sc_neg(U256 *r, const U256 *a) {
    if (u256_is_zero(a)) *r = *a;
    else u256_sub_raw(r, &SECP_N, a);
}

static void sc_mul(U256 *r, const U256 *a, const U256 *b) {
    U256 acc = {{0, 0, 0, 0}};
    U256 addend = *a;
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
    /* a^(n-2) mod n */
    U256 exp = SECP_N;
    exp.d[0] -= 2ULL; /* SECP_N.d[0] = ...4141 >= 2 */
    U256 res = {{1, 0, 0, 0}};
    U256 base = *a;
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
    if (x >= 0) {
        return (U256){{(uint64_t)x, 0, 0, 0}};
    } else {
        U256 pos = {{(uint64_t)(-(x + 1)) + 1ULL, 0, 0, 0}};
        U256 neg;
        sc_neg(&neg, &pos);
        return neg;
    }
}

static inline U256 sc_from_eisenstein(int64_t a1, int64_t a2) {
    U256 s1 = sc_from_i64(a1);
    if (a2 == 0) return s1;
    U256 s2 = sc_from_i64(a2);
    U256 prod;
    sc_mul(&prod, &s2, &SECP_LAM);
    sc_add(&s1, &s1, &prod);
    return s1;
}

/* ============================================================================
 * 3. GERÇEK 256-BİT SECP256K1 NOKTA ARİTMETİĞİ & MU_6 KANONİKLEŞTİRME
 * ============================================================================ */

typedef struct {
    U256 x;
    U256 y;
    bool inf;
} Point;

static const Point POINT_INF = {{{0, 0, 0, 0}}, {{0, 0, 0, 0}}, true};
static Point POINT_G;
static U256 BETA2;
static U256 LAM2;
static U256 MU6_SC[6];
static U256 MU6_INV_ONE_MINUS[6];

static bool point_on_curve(const Point *P) {
    if (P->inf) return true;
    U256 y2, x2, x3, rhs, seven = {{7, 0, 0, 0}};
    fe_sq(&y2, &P->y);
    fe_sq(&x2, &P->x);
    fe_mul(&x3, &x2, &P->x);
    fe_add(&rhs, &x3, &seven);
    return u256_eq(&y2, &rhs);
}

static inline Point point_neg(const Point *P) {
    if (P->inf) return *P;
    Point R = *P;
    fe_neg(&R.y, &P->y);
    return R;
}

static inline Point point_phi(const Point *P) {
    if (P->inf) return *P;
    Point R;
    fe_mul(&R.x, &P->x, &SECP_BETA);
    R.y = P->y;
    R.inf = false;
    return R;
}

/* u_idx = 3*sgn + rot, burada rot in {0,1,2} -> lambda^rot, sgn in {0,1} -> (-1)^sgn */
static inline Point point_mul_mu6(const Point *P, int u_idx) {
    if (P->inf) return *P;
    int rot = u_idx % 3;
    int sgn = u_idx / 3;
    Point R = *P;
    if (rot == 1)      fe_mul(&R.x, &P->x, &SECP_BETA);
    else if (rot == 2) fe_mul(&R.x, &P->x, &BETA2);
    if (sgn) fe_neg(&R.y, &R.y);
    return R;
}

/* Eisenstein (d1, d2) -> u_idx * (d1 + d2*w) (w^2 = -1 - w):
 *   rot=0: (d1, d2)
 *   rot=1 (w): (-d2, d1 - d2)
 *   rot=2 (w^2): (d2 - d1, -d1)
 *   sgn=1: negate both! */
static inline void eisenstein_mul_mu6_i64(int64_t d1, int64_t d2, int u_idx, int64_t *o1, int64_t *o2) {
    int rot = u_idx % 3;
    int sgn = u_idx / 3;
    int64_t r1, r2;
    if (rot == 0)      { r1 = d1;       r2 = d2; }
    else if (rot == 1) { r1 = -d2;      r2 = d1 - d2; }
    else               { r1 = d2 - d1;  r2 = -d1; }
    if (sgn) { r1 = -r1; r2 = -r2; }
    *o1 = r1;
    *o2 = r2;
}

static Point ec_add_scalar(const Point *A, const Point *B) {
    if (A->inf) return *B;
    if (B->inf) return *A;
    U256 s, s2, rx, ry, num, den, inv;
    if (u256_eq(&A->x, &B->x)) {
        if (!u256_eq(&A->y, &B->y) || u256_is_zero(&A->y)) return POINT_INF;
        U256 x2;
        fe_sq(&x2, &A->x);
        fe_add(&num, &x2, &x2);
        fe_add(&num, &num, &x2);
        fe_add(&den, &A->y, &A->y);
        fe_inv(&inv, &den);
        fe_mul(&s, &num, &inv);
        fe_sq(&s2, &s);
        fe_sub(&rx, &s2, &A->x);
        fe_sub(&rx, &rx, &A->x);
        fe_sub(&ry, &A->x, &rx);
        fe_mul(&ry, &s, &ry);
        fe_sub(&ry, &ry, &A->y);
        return (Point){rx, ry, false};
    }
    fe_sub(&num, &B->y, &A->y);
    fe_sub(&den, &B->x, &A->x);
    fe_inv(&inv, &den);
    fe_mul(&s, &num, &inv);
    fe_sq(&s2, &s);
    fe_sub(&rx, &s2, &A->x);
    fe_sub(&rx, &rx, &B->x);
    fe_sub(&ry, &A->x, &rx);
    fe_mul(&ry, &s, &ry);
    fe_sub(&ry, &ry, &A->y);
    return (Point){rx, ry, false};
}

static Point ec_scalar_mul(const U256 *k, const Point *P) {
    Point R = POINT_INF;
    Point Q = *P;
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = k->d[limb];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) R = ec_add_scalar(&R, &Q);
            Q = ec_add_scalar(&Q, &Q);
        }
    }
    return R;
}

/* TEK FİELD ÇARPIMLI MU_6 KANONİKLEŞTİRME:
 * x2 = beta^2 * x0 = -(x0 + x1) mod p (cunku beta^2 + beta + 1 = 0 mod p)!
 * Ayrica p tek oldugundan P.y ve (-P).y = p - P.y daima ZIT pariteye sahiptir! */
static inline uint64_t mu6_canon(const Point *P, int *u_idx_out, uint64_t *key_hi_out) {
    if (P->inf) { *u_idx_out = 0; *key_hi_out = 0; return 0; }
    U256 x0 = P->x;
    U256 x1, x01, x2;
    fe_mul(&x1, &x0, &SECP_BETA);
    fe_add(&x01, &x0, &x1);
    fe_neg(&x2, &x01); /* x2 = beta^2 * x0 mod p */

    const U256 *xmin = &x0;
    int rot = 0;
    if (u256_cmp(&x1, xmin) < 0) { xmin = &x1; rot = 2; }
    if (u256_cmp(&x2, xmin) < 0) { xmin = &x2; rot = 1; }
    int sgn = (int)(P->y.d[0] & 1ULL);
    *u_idx_out = 3 * sgn + rot;
    *key_hi_out = xmin->d[1];
    return xmin->d[0];
}

static inline int mu6_div(int u1, int u2) {
    int s1 = u1 / 3, r1 = u1 % 3;
    int s2 = u2 / 3, r2 = u2 % 3;
    return 3 * (s1 ^ s2) + ((r1 - r2 + 3) % 3);
}

/* ============================================================================
 * 4. HIZLI 2048-TABANLI ÖN-TABLOLAR (W = 2^46'YA KADAR %100 TAM!)
 * ============================================================================ */

/* 1D: 4 basamaklı 2048-tabanı (44-bit + işaret = [-2^44..2^44]) */
static Point G1D_B0[2048]; /* i * G */
static Point G1D_B1[2048]; /* i * 2^11 * G */
static Point G1D_B2[2048]; /* i * 2^22 * G */
static Point G1D_B3[4096]; /* (i - 2048) * 2^33 * G */

/* 2D: 2 basamaklı 2048-tabanı (22-bit + işaret = [-4194304..4194303], W = 2^46'ya kadar!) */
static Point G2D_HI[4096]; /* (i - 2048) * 2048 * G */
static Point L2D_LO[2048]; /* i * phi(G) */
static Point L2D_HI[4096]; /* (i - 2048) * 2048 * phi(G) */

static void init_fast_tables(void) {
    Point acc = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G1D_B0[i] = acc;
        L2D_LO[i] = point_phi(&acc);
        acc = ec_add_scalar(&acc, &POINT_G);
    }
    Point step1 = acc; /* 2^11 * G */
    acc = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G1D_B1[i] = acc;
        acc = ec_add_scalar(&acc, &step1);
    }
    Point step2 = acc; /* 2^22 * G */
    acc = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G1D_B2[i] = acc;
        acc = ec_add_scalar(&acc, &step2);
    }
    Point step3 = acc; /* 2^33 * G */

    /* Signed HI tables for 2D (step1 = 2048*G) and 1D B3 (step3 = 2^33*G) */
    Point p1 = POINT_INF, p3 = POINT_INF;
    for (int i = 0; i < 2048; i++) {
        G2D_HI[2048 + i] = p1;
        L2D_HI[2048 + i] = point_phi(&p1);
        G1D_B3[2048 + i] = p3;
        if (i > 0) {
            Point np1 = point_neg(&p1);
            G2D_HI[2048 - i] = np1;
            L2D_HI[2048 - i] = point_phi(&np1);
            G1D_B3[2048 - i] = point_neg(&p3);
        }
        p1 = ec_add_scalar(&p1, &step1);
        p3 = ec_add_scalar(&p3, &step3);
    }
    /* -2048 index */
    Point np1_2048 = point_neg(&p1);
    G2D_HI[0] = np1_2048;
    L2D_HI[0] = point_phi(&np1_2048);
    G1D_B3[0] = point_neg(&p3);
}

static Point fast_2d_scalar(int64_t a1, int64_t a2) {
    int64_t lo1 = a1 & 2047;
    int64_t hi1 = (a1 - lo1) >> 11;
    int64_t lo2 = a2 & 2047;
    int64_t hi2 = (a2 - lo2) >> 11;
    assert(hi1 >= -2048 && hi1 <= 2047 && hi2 >= -2048 && hi2 <= 2047);
    Point P = G1D_B0[lo1];
    if (hi1 != 0) P = ec_add_scalar(&P, &G2D_HI[hi1 + 2048]);
    if (lo2 != 0) P = ec_add_scalar(&P, &L2D_LO[lo2]);
    if (hi2 != 0) P = ec_add_scalar(&P, &L2D_HI[hi2 + 2048]);
    return P;
}

static Point fast_1d_scalar(int64_t a) {
    int64_t b0 = a & 2047;
    int64_t r1 = (a - b0) >> 11;
    int64_t b1 = r1 & 2047;
    int64_t r2 = (r1 - b1) >> 11;
    int64_t b2 = r2 & 2047;
    int64_t b3 = (r2 - b2) >> 11;
    assert(b3 >= -2048 && b3 <= 2047);
    Point P = G1D_B0[b0];
    if (b1 != 0) P = ec_add_scalar(&P, &G1D_B1[b1]);
    if (b2 != 0) P = ec_add_scalar(&P, &G1D_B2[b2]);
    if (b3 != 0) P = ec_add_scalar(&P, &G1D_B3[b3 + 2048]);
    return P;
}

/* ============================================================================
 * 5. THREAD-LOCAL PRNG & 256-SHARDLI LOCK-FREE/SPINLOCK DP TABLOSU
 * ============================================================================ */

typedef struct {
    uint64_t s[4];
} Rng;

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

enum { DP_SHARDS = 256 };

typedef struct {
    uint64_t key_lo;
    uint64_t key_hi;
    int64_t  a1;
    int64_t  a2;
    uint8_t  type;   /* 0 = Tame, 1 = Wild */
    uint8_t  u_idx;
    uint8_t  used;
} DPEntry;

typedef struct {
    atomic_flag lock;
    DPEntry    *slots;
    size_t      cap;
    size_t      mask;
    size_t      count;
} DPShard;

typedef struct {
    DPShard shards[DP_SHARDS];
} ShardedDP;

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
    for (int s = 0; s < DP_SHARDS; s++) {
        free(dp->shards[s].slots);
        dp->shards[s].slots = NULL;
    }
}

/* Tek-hedef DP lookup/insert. Çarpışma varsa k_found hesaplar ve true döner! */
static bool dp_submit(
    ShardedDP *dp, uint64_t key_lo, uint64_t key_hi,
    int64_t a1, int64_t a2, uint8_t type, uint8_t u_idx,
    int group_m, bool is_1d, U256 *k_found
) {
    uint64_t h = splitmix64(key_lo ^ (key_hi * 0x9e3779b97f4a7c15ULL));
    DPShard *sh = &dp->shards[h & (DP_SHARDS - 1)];
    while (atomic_flag_test_and_set_explicit(&sh->lock, memory_order_acquire)) {}

    size_t idx = (size_t)(h >> 8) & sh->mask;
    bool solved = false;
    while (sh->slots[idx].used) {
        DPEntry *e = &sh->slots[idx];
        if (e->key_lo == key_lo && e->key_hi == key_hi) {
            int u = (group_m == 6) ? mu6_div(u_idx, e->u_idx)
                  : ((u_idx ^ e->u_idx) ? 3 : 0);
            U256 sc_cur = is_1d ? sc_from_i64(a1) : sc_from_eisenstein(a1, a2);
            U256 sc_old = is_1d ? sc_from_i64(e->a1) : sc_from_eisenstein(e->a1, e->a2);
            if (e->type != type) {
                /* Tame - Wild çarpışması:
                 * type==1 (Wild): k + sc_cur = u * sc_old => k = u*sc_old - sc_cur
                 * type==0 (Tame): k + sc_old = u^{-1} * sc_cur => k = u^{-1}*sc_cur - sc_old */
                U256 prod;
                if (type == 1) {
                    sc_mul(&prod, &MU6_SC[u], &sc_old);
                    sc_sub(k_found, &prod, &sc_cur);
                } else {
                    int uinv = (group_m == 6) ? mu6_div(0, u) : u;
                    sc_mul(&prod, &MU6_SC[uinv], &sc_cur);
                    sc_sub(k_found, &prod, &sc_old);
                }
                solved = true;
                break;
            } else if (type == 1 && u != 0) {
                /* Wild - Wild çarpışması (u != 1): (1 - u)*k = u*sc_old - sc_cur */
                U256 prod, rhs;
                sc_mul(&prod, &MU6_SC[u], &sc_old);
                sc_sub(&rhs, &prod, &sc_cur);
                sc_mul(k_found, &rhs, &MU6_INV_ONE_MINUS[u]);
                solved = true;
                break;
            } else {
                if (e->a1 == a1 && e->a2 == a2 && e->u_idx == u_idx) {
                    atomic_flag_clear_explicit(&sh->lock, memory_order_release);
                    return false;
                }
            }
        }
        idx = (idx + 1) & sh->mask;
    }

    if (!solved && sh->count * 10 < sh->cap * 7) {
        sh->slots[idx].key_lo = key_lo;
        sh->slots[idx].key_hi = key_hi;
        sh->slots[idx].a1 = a1;
        sh->slots[idx].a2 = a2;
        sh->slots[idx].type = type;
        sh->slots[idx].u_idx = u_idx;
        sh->slots[idx].used = 1;
        sh->count++;
    }

    atomic_flag_clear_explicit(&sh->lock, memory_order_release);
    return solved;
}

/* ============================================================================
 * 6. MONTGOMERY BATCH-INVERSION (B = 64) 8-ÇEKİRDEK PARALEL MOTOR
 * ============================================================================ */

enum { BATCH_B = 64, NJ = 64 };

typedef enum {
    ALGO_1D_GR_MU2 = 0,
    ALGO_2D_RECT_MU2 = 1,
    ALGO_2D_HEX_MU6 = 2
} AlgoKind;

typedef enum {
    JUMP_UNIFORM_HEX = 0,
    JUMP_12WAY_STAR = 1,
    JUMP_WEIGHTED_GAUSS = 2
} JumpKind;

typedef struct {
    AlgoKind algo;
    JumpKind jump_kind;
    int      log2_W;
    int64_t  L;         /* 1D: W, 2D rect: L_rect, 2D hex: L_hex */
    int64_t  rT_rad;    /* Tame yarıçapı */
    int64_t  rW_rad;    /* Wild yarıçapı */
    int      pT_pct;    /* Tame oranı % (0 => Saf Wild) */
    int      dp_bits;
    int      n_threads;
    int      batch_size;
    Point    Q;
    /* Sıçrama tabloları */
    Point    j_pt[NJ][6];
    int64_t  j_d1[NJ][6];
    int64_t  j_d2[NJ][6];
    /* Paylaşımlı durum */
    ShardedDP    *dp;
    atomic_int    found;
    pthread_mutex_t res_mtx;
    U256          k_found;
    uint64_t      seed_base;
} SolveCtx;

typedef struct {
    Point    P;
    int64_t  a1, a2;
    uint8_t  is_wild;
    uint8_t  init_stage; /* 0 = yürüyor, 1..4 = batched restart toplama adımı */
    uint8_t  n_init;
    Point    init_pts[4];
    uint64_t step;
    uint64_t hist[8];
} WalkSlot;

typedef struct {
    SolveCtx *ctx;
    int       tid;
    uint64_t  ec_ops;
    uint64_t  walk_steps;
    uint64_t  restarts;
    uint64_t  cycles_escaped;
    uint64_t  timeouts;
} ThreadArg;

static inline void schedule_restart(WalkSlot *w, const SolveCtx *ctx, Rng *rng) {
    w->is_wild = (ctx->pT_pct == 0) ? 1 : (((int)(rng_next(rng) % 100) >= ctx->pT_pct) ? 1 : 0);
    w->step = 0;
    memset(w->hist, 0, sizeof(w->hist));

    if (ctx->algo == ALGO_1D_GR_MU2) {
        int64_t rad = w->is_wild ? ctx->rW_rad : ctx->rT_rad;
        int64_t a = rng_range_i64(rng, -rad, rad);
        w->a1 = a;
        w->a2 = 0;
        int64_t b0 = a & 2047;
        int64_t r1 = (a - b0) >> 11;
        int64_t b1 = r1 & 2047;
        int64_t r2 = (r1 - b1) >> 11;
        int64_t b2 = r2 & 2047;
        int64_t b3 = (r2 - b2) >> 11;
        w->P = G1D_B0[b0];
        uint8_t n = 0;
        if (b1 != 0) w->init_pts[n++] = G1D_B1[b1];
        if (b2 != 0) w->init_pts[n++] = G1D_B2[b2];
        if (b3 != 0) w->init_pts[n++] = G1D_B3[b3 + 2048];
        if (w->is_wild) w->init_pts[n++] = ctx->Q;
        w->n_init = n;
        w->init_stage = (n > 0) ? 1 : 0;
    } else {
        int64_t a1, a2;
        int64_t rad = w->is_wild ? ctx->rW_rad : ctx->rT_rad;
        if (ctx->algo == ALGO_2D_HEX_MU6) {
            sample_hexagon(rng, rad, &a1, &a2);
        } else {
            a1 = rng_range_i64(rng, -rad, rad);
            a2 = rng_range_i64(rng, -rad, rad);
        }
        w->a1 = a1;
        w->a2 = a2;
        int64_t lo1 = a1 & 2047;
        int64_t hi1 = (a1 - lo1) >> 11;
        int64_t lo2 = a2 & 2047;
        int64_t hi2 = (a2 - lo2) >> 11;
        w->P = G1D_B0[lo1];
        uint8_t n = 0;
        if (hi1 != 0) w->init_pts[n++] = G2D_HI[hi1 + 2048];
        if (lo2 != 0) w->init_pts[n++] = L2D_LO[lo2];
        if (hi2 != 0) w->init_pts[n++] = L2D_HI[hi2 + 2048];
        if (w->is_wild) w->init_pts[n++] = ctx->Q;
        w->n_init = n;
        w->init_stage = (n > 0) ? 1 : 0;
    }
}

/* B noktayı TEK bir fe_inv (Montgomery batch inversion) ile paralel toplar! */
static inline void batch_ec_add(Point *P_arr[], const Point *A_arr[], int B) {
    U256 dx[BATCH_B];
    U256 prod[BATCH_B];
    bool fallback[BATCH_B];
    int valid_cnt = 0;

    for (int i = 0; i < B; i++) {
        Point *P = P_arr[i];
        const Point *A = A_arr[i];
        if (P->inf || A->inf || u256_eq(&P->x, &A->x)) {
            fallback[i] = true;
            dx[i] = (U256){{1, 0, 0, 0}};
        } else {
            fallback[i] = false;
            fe_sub(&dx[i], &A->x, &P->x);
            valid_cnt++;
        }
    }
    if (valid_cnt == 0) {
        for (int i = 0; i < B; i++) *P_arr[i] = ec_add_scalar(P_arr[i], A_arr[i]);
        return;
    }

    prod[0] = dx[0];
    for (int i = 1; i < B; i++) {
        fe_mul(&prod[i], &prod[i - 1], &dx[i]);
    }
    U256 inv_all;
    fe_inv(&inv_all, &prod[B - 1]);

    for (int i = B - 1; i >= 0; i--) {
        U256 inv_i;
        if (i > 0) {
            fe_mul(&inv_i, &inv_all, &prod[i - 1]);
            fe_mul(&inv_all, &inv_all, &dx[i]);
        } else {
            inv_i = inv_all;
        }
        if (fallback[i]) {
            *P_arr[i] = ec_add_scalar(P_arr[i], A_arr[i]);
        } else {
            Point *P = P_arr[i];
            const Point *A = A_arr[i];
            U256 dy, s, s2, rx, ry;
            fe_sub(&dy, &A->y, &P->y);
            fe_mul(&s, &dy, &inv_i);
            fe_sq(&s2, &s);
            fe_sub(&rx, &s2, &P->x);
            fe_sub(&rx, &rx, &A->x);
            fe_sub(&ry, &P->x, &rx);
            fe_mul(&ry, &s, &ry);
            fe_sub(&ry, &ry, &P->y);
            P->x = rx;
            P->y = ry;
            P->inf = false;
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
    for (int i = 0; i < B; i++) {
        schedule_restart(&slots[i], ctx, &rng);
        ta->restarts++;
    }

    const uint64_t dp_mask = (1ULL << ctx->dp_bits) - 1ULL;
    const uint64_t chain_limit = (10ULL << ctx->dp_bits) + 32ULL;
    const int group_m = (ctx->algo == ALGO_2D_HEX_MU6) ? 6 : 2;
    const bool is_1d = (ctx->algo == ALGO_1D_GR_MU2);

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

            /* Normal yürüyüş adımı: kanonikleştirme + DP kontrolü + döngü kaçışı */
            int u_idx = 0;
            uint64_t key_lo = 0, key_hi = 0;
            if (group_m == 6) {
                key_lo = mu6_canon(&w->P, &u_idx, &key_hi);
            } else {
                key_lo = w->P.x.d[0];
                key_hi = w->P.x.d[1];
                u_idx = (int)(w->P.y.d[0] & 1ULL);
            }

            if ((key_lo & dp_mask) == 0ULL && w->step > 0) {
                U256 kf;
                if (dp_submit(ctx->dp, key_lo, key_hi, w->a1, w->a2, w->is_wild,
                              (uint8_t)u_idx, group_m, is_1d, &kf)) {
                    pthread_mutex_lock(&ctx->res_mtx);
                    if (!atomic_load(&ctx->found)) {
                        ctx->k_found = kf;
                        atomic_store(&ctx->found, 1);
                    }
                    pthread_mutex_unlock(&ctx->res_mtx);
                    return NULL;
                }
                schedule_restart(w, ctx, &rng);
                ta->restarts++;
                P_ptrs[i] = &w->P;
                if (w->init_stage > 0) {
                    A_ptrs[i] = &w->init_pts[0];
                    w->init_stage = (w->n_init > 1) ? 2 : 0;
                } else {
                    A_ptrs[i] = &POINT_INF;
                }
                continue;
            }

            if (w->step >= chain_limit) {
                ta->timeouts++;
                schedule_restart(w, ctx, &rng);
                ta->restarts++;
                P_ptrs[i] = &w->P;
                if (w->init_stage > 0) {
                    A_ptrs[i] = &w->init_pts[0];
                    w->init_stage = (w->n_init > 1) ? 2 : 0;
                } else {
                    A_ptrs[i] = &POINT_INF;
                }
                continue;
            }

            int cyc_len = 0;
            int lim = (w->step < 8) ? (int)w->step : 8;
            for (int k = 1; k <= lim; k++) {
                if (w->hist[(w->step - (uint64_t)k) & 7] == key_lo) { cyc_len = k; break; }
            }
            w->hist[w->step & 7] = key_lo;

            int h;
            if (cyc_len > 0) {
                ta->cycles_escaped++;
                h = (int)(splitmix64(key_lo ^ ((uint64_t)cyc_len * 0x9e3779b97f4a7c15ULL)) & (NJ - 1));
            } else {
                h = (int)(splitmix64(key_lo) & (NJ - 1));
            }

            int j_u = (group_m == 6) ? u_idx : (u_idx ? 3 : 0);
            P_ptrs[i] = &w->P;
            A_ptrs[i] = &ctx->j_pt[h][j_u];
            w->a1 += ctx->j_d1[h][j_u];
            w->a2 += ctx->j_d2[h][j_u];
            w->step++;
            ta->walk_steps++;
        }

        batch_ec_add(P_ptrs, A_ptrs, B);
        ta->ec_ops += (uint64_t)B;
    }
    return NULL;
}

/* ============================================================================
 * 7. ÇÖZÜCÜ KURULUMU & SIÇRAMA TABLOSU ÜRETİCİLERİ
 * ============================================================================ */

static int optimal_dp_bits(int log2_W, int total_walkers) {
    /* İki koşulu birlikte sağlayan paralel-farkında DP ölçeklemesi:
     * 1) Pólya kendi-döngü & restart dengesi: tau ~ 2 * W^{1/6}
     * 2) Paralel boru-hattı gecikmesi: P * tau <= 0.06 * sqrt(W) */
    int dp_polya = (int)llround((double)log2_W / 6.0 + 1.0);
    double max_tau = (0.065 * pow(2.0, 0.5 * (double)log2_W)) / (double)total_walkers;
    int dp_pipe = (max_tau >= 16.0) ? (int)floor(log2(max_tau)) : 4;
    int dp = (dp_polya < dp_pipe) ? dp_polya : dp_pipe;
    if (dp < 4) dp = 4;
    if (dp > 10) dp = 10;
    return dp;
}

typedef struct {
    uint64_t ec_ops;
    uint64_t walk_steps;
    uint64_t restarts;
    uint64_t cycles;
    uint64_t timeouts;
    double   wall_ms;
    U256     k_found;
} SolveResult;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void build_jump_table(SolveCtx *ctx, int64_t s_max) {
    if (s_max < 4) s_max = 4;
    uint64_t seed = 0x517cc1b727220a95ULL ^ ((uint64_t)ctx->algo << 16) ^ ((uint64_t)ctx->jump_kind << 8);

    if (ctx->algo == ALGO_1D_GR_MU2) {
        for (int i = 0; i < NJ; i++) {
            seed = splitmix64(seed);
            int64_t d = (int64_t)(1 + (seed % (uint64_t)s_max));
            if (i & 1) d = -d;
            Point base = fast_1d_scalar(d);
            ctx->j_pt[i][0] = base;
            ctx->j_d1[i][0] = d;  ctx->j_d2[i][0] = 0;
            ctx->j_pt[i][3] = point_neg(&base);
            ctx->j_d1[i][3] = -d; ctx->j_d2[i][3] = 0;
        }
        return;
    }

    if (ctx->algo == ALGO_2D_RECT_MU2) {
        for (int i = 0; i < NJ; i++) {
            seed = splitmix64(seed);
            int64_t d1 = (int64_t)(seed % (uint64_t)(2 * s_max + 1)) - s_max;
            seed = splitmix64(seed);
            int64_t d2 = (int64_t)(seed % (uint64_t)(2 * s_max + 1)) - s_max;
            if (d1 == 0 && d2 == 0) d1 = 1;
            Point base = fast_2d_scalar(d1, d2);
            ctx->j_pt[i][0] = base;
            ctx->j_d1[i][0] = d1;  ctx->j_d2[i][0] = d2;
            ctx->j_pt[i][3] = point_neg(&base);
            ctx->j_d1[i][3] = -d1; ctx->j_d2[i][3] = -d2;
        }
        return;
    }

    /* 2D Altıgen mu_6 sıçrama kümesi */
    /* 12-yönlü yıldız: 6 birim eksen (1,0), (1,1), (0,1)... + 6 ara-açı (2,1), (1,-1)... */
    static const int64_t dir12[12][2] = {
        { 1, 0}, { 1, 1}, { 0, 1}, {-1, 0}, {-1,-1}, { 0,-1},
        { 2, 1}, { 1, 2}, {-1, 1}, {-2,-1}, {-1,-2}, { 1,-1}
    };
    Rng jr;
    rng_seed(&jr, seed);
    for (int i = 0; i < NJ; i++) {
        int64_t d1 = 0, d2 = 0;
        if (ctx->jump_kind == JUMP_12WAY_STAR) {
            int dir = i % 12;
            int64_t scale_max = (dir < 6) ? s_max : (s_max / 2);
            if (scale_max < 2) scale_max = 2;
            int64_t mag = 1 + (int64_t)(rng_next(&jr) % (uint64_t)scale_max);
            d1 = dir12[dir][0] * mag;
            d2 = dir12[dir][1] * mag;
        } else if (ctx->jump_kind == JUMP_WEIGHTED_GAUSS) {
            /* Üçgen / Gauss-benzeri çok ölçekli altıgen: 2 bağımsız altıgen toplamının yarısı */
            int64_t a1, a2, b1, b2;
            sample_hexagon(&jr, s_max, &a1, &a2);
            sample_hexagon(&jr, s_max, &b1, &b2);
            d1 = (a1 + b1) / 2;
            d2 = (a2 + b2) / 2;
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

static SolveResult run_parallel_solver(
    AlgoKind algo, JumpKind jkind, int log2_W, int64_t L,
    double rT_frac, double rW_frac, int pT_pct,
    int n_threads, int batch_size, Point Q, U256 k_true,
    ShardedDP *dp, uint64_t seed_base
) {
    dp_clear(dp);
    SolveCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.algo = algo;
    ctx.jump_kind = jkind;
    ctx.log2_W = log2_W;
    ctx.L = L;
    ctx.rT_rad = (int64_t)llround(rT_frac * (double)L);
    ctx.rW_rad = (int64_t)llround(rW_frac * (double)L);
    if (pT_pct > 0 && ctx.rT_rad < 8) ctx.rT_rad = 8;
    if (ctx.rW_rad < 8) ctx.rW_rad = 8;
    ctx.pT_pct = pT_pct;
    ctx.dp_bits = optimal_dp_bits(log2_W, n_threads * batch_size);
    ctx.n_threads = n_threads;
    ctx.batch_size = batch_size;
    ctx.Q = Q;
    ctx.dp = dp;
    ctx.seed_base = seed_base;
    atomic_init(&ctx.found, 0);
    pthread_mutex_init(&ctx.res_mtx, NULL);

    double tau = (double)(1ULL << ctx.dp_bits);
    int64_t base_rad;
    double step_coef = 0.45;
    if (algo == ALGO_1D_GR_MU2) {
        base_rad = ctx.rT_rad;
    } else if (pT_pct > 0) {
        base_rad = (ctx.rT_rad < ctx.rW_rad) ? ctx.rT_rad : ctx.rW_rad;
        if (rT_frac < 0.30) step_coef = 0.35; /* Pinpoint-Tame difüzyonunu sıkı tut! */
    } else {
        base_rad = ctx.rW_rad;
    }
    int64_t s_max = (int64_t)(step_coef * (double)base_rad / sqrt(tau));
    build_jump_table(&ctx, s_max);

    pthread_t th[16];
    ThreadArg args[16];
    double t0 = now_ms();
    for (int t = 0; t < n_threads; t++) {
        args[t] = (ThreadArg){&ctx, t, 0, 0, 0, 0, 0};
        pthread_create(&th[t], NULL, worker_thread, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
    }
    double t1 = now_ms();
    pthread_mutex_destroy(&ctx.res_mtx);

    SolveResult res = {0};
    res.wall_ms = t1 - t0;
    res.k_found = ctx.k_found;
    for (int t = 0; t < n_threads; t++) {
        res.ec_ops     += args[t].ec_ops;
        res.walk_steps += args[t].walk_steps;
        res.restarts   += args[t].restarts;
        res.cycles     += args[t].cycles_escaped;
        res.timeouts   += args[t].timeouts;
    }
    /* %100 GERÇEK 256-BİT SECP256K1 DOĞRULAMA: k_found == k_true VE k_found * G == Q! */
    assert(u256_eq(&res.k_found, &k_true));
    Point checkQ = ec_scalar_mul(&res.k_found, &POINT_G);
    assert(!checkQ.inf && u256_eq(&checkQ.x, &Q.x) && u256_eq(&checkQ.y, &Q.y));
    return res;
}

/* ============================================================================
 * 8. ÇOK-HEDEFLİ (M-TARGET) PAYLAŞIMLI TAME mu_6-KANGAROO BENCHMARKI
 * ============================================================================ */

typedef struct {
    int       M;
    int64_t   L_hex;
    int       dp_bits;
    int       n_threads;
    int       batch_size;
    uint64_t  tame_budget_per_thread;
    Point     Q[64];
    U256      k_true[64];
    atomic_int solved_mask[64];
    U256      k_found[64];
    atomic_int remaining;
    Point     j_pt[NJ][6];
    int64_t   j_d1[NJ][6];
    int64_t   j_d2[NJ][6];
    ShardedDP *dp;
    uint64_t  seed_base;
} MultiCtx;

typedef struct {
    MultiCtx *ctx;
    int       tid;
    uint64_t  ec_ops;
} MultiThreadArg;

/* Faz 1: Paylaşımlı Tame sürüsü H_{1.0 * L_hex} içine N_T = sqrt(M*W/6) adım atar */
static void *mt_tame_worker(void *arg_ptr) {
    MultiThreadArg *ta = (MultiThreadArg *)arg_ptr;
    MultiCtx *ctx = ta->ctx;
    int B = ctx->batch_size;
    Rng rng;
    rng_seed(&rng, ctx->seed_base ^ ((uint64_t)(ta->tid + 11) * 0x9e3779b97f4a7c15ULL));

    WalkSlot slots[BATCH_B];
    for (int i = 0; i < B; i++) {
        int64_t a1, a2;
        sample_hexagon(&rng, ctx->L_hex, &a1, &a2);
        slots[i].a1 = a1; slots[i].a2 = a2; slots[i].is_wild = 0; slots[i].step = 0;
        memset(slots[i].hist, 0, sizeof(slots[i].hist));
        int64_t lo1 = a1 & 2047, hi1 = (a1 - lo1) >> 11;
        int64_t lo2 = a2 & 2047, hi2 = (a2 - lo2) >> 11;
        slots[i].P = G1D_B0[lo1];
        uint8_t n = 0;
        if (hi1 != 0) slots[i].init_pts[n++] = G2D_HI[hi1 + 2048];
        if (lo2 != 0) slots[i].init_pts[n++] = L2D_LO[lo2];
        if (hi2 != 0) slots[i].init_pts[n++] = L2D_HI[hi2 + 2048];
        slots[i].n_init = n;
        slots[i].init_stage = (n > 0) ? 1 : 0;
    }

    const uint64_t dp_mask = (1ULL << ctx->dp_bits) - 1ULL;
    const uint64_t chain_limit = (10ULL << ctx->dp_bits) + 32ULL;
    Point *P_ptrs[BATCH_B];
    const Point *A_ptrs[BATCH_B];

    while (ta->ec_ops < ctx->tame_budget_per_thread) {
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
            uint64_t key_lo = 0, key_hi = 0;
            key_lo = mu6_canon(&w->P, &u_idx, &key_hi);
            if (((key_lo & dp_mask) == 0ULL && w->step > 0) || w->step >= chain_limit) {
                if ((key_lo & dp_mask) == 0ULL && w->step > 0) {
                    U256 dummy;
                    dp_submit(ctx->dp, key_lo, key_hi, w->a1, w->a2, 0, (uint8_t)u_idx, 6, false, &dummy);
                }
                int64_t a1, a2;
                sample_hexagon(&rng, ctx->L_hex, &a1, &a2);
                w->a1 = a1; w->a2 = a2; w->step = 0;
                memset(w->hist, 0, sizeof(w->hist));
                int64_t lo1 = a1 & 2047, hi1 = (a1 - lo1) >> 11;
                int64_t lo2 = a2 & 2047, hi2 = (a2 - lo2) >> 11;
                w->P = G1D_B0[lo1];
                uint8_t n = 0;
                if (hi1 != 0) w->init_pts[n++] = G2D_HI[hi1 + 2048];
                if (lo2 != 0) w->init_pts[n++] = L2D_LO[lo2];
                if (hi2 != 0) w->init_pts[n++] = L2D_HI[hi2 + 2048];
                w->n_init = n;
                w->init_stage = (n > 0) ? 1 : 0;
                P_ptrs[i] = &w->P;
                if (w->init_stage > 0) { A_ptrs[i] = &w->init_pts[0]; w->init_stage = (w->n_init > 1) ? 2 : 0; }
                else                   { A_ptrs[i] = &POINT_INF; }
                continue;
            }
            int cyc_len = 0;
            int lim = (w->step < 8) ? (int)w->step : 8;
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

/* Tame DP tablosunda salt-okuma arama (lock-free, çünkü Faz 2'de tablo değişmiyor!) */
static bool dp_lookup_tame_readonly(
    const ShardedDP *dp, uint64_t key_lo, uint64_t key_hi,
    int64_t a1, int64_t a2, uint8_t u_idx, U256 *k_found
) {
    uint64_t h = splitmix64(key_lo ^ (key_hi * 0x9e3779b97f4a7c15ULL));
    const DPShard *sh = &dp->shards[h & (DP_SHARDS - 1)];
    size_t idx = (size_t)(h >> 8) & sh->mask;
    while (sh->slots[idx].used) {
        const DPEntry *e = &sh->slots[idx];
        if (e->key_lo == key_lo && e->key_hi == key_hi && e->type == 0) {
            int u = mu6_div(u_idx, e->u_idx);
            U256 sc_cur = sc_from_eisenstein(a1, a2);
            U256 sc_old = sc_from_eisenstein(e->a1, e->a2);
            U256 prod;
            sc_mul(&prod, &MU6_SC[u], &sc_old);
            sc_sub(k_found, &prod, &sc_cur);
            return true;
        }
        idx = (idx + 1) & sh->mask;
    }
    return false;
}

typedef struct {
    WalkSlot w;
    int      target_id;
} MultiWalkSlot;

static int pick_unsolved_target(const MultiCtx *ctx, Rng *rng) {
    int start = (int)(rng_next(rng) % (uint64_t)ctx->M);
    for (int k = 0; k < ctx->M; k++) {
        int id = (start + k) % ctx->M;
        if (atomic_load_explicit(&ctx->solved_mask[id], memory_order_relaxed) == 0) return id;
    }
    return -1;
}

static void init_mt_wild(MultiWalkSlot *mw, const MultiCtx *ctx, Rng *rng, int64_t rW) {
    int tid = pick_unsolved_target(ctx, rng);
    if (tid < 0) { mw->target_id = -1; return; }
    mw->target_id = tid;
    int64_t a1, a2;
    sample_hexagon(rng, rW, &a1, &a2);
    mw->w.a1 = a1; mw->w.a2 = a2; mw->w.is_wild = 1; mw->w.step = 0;
    memset(mw->w.hist, 0, sizeof(mw->w.hist));
    int64_t lo1 = a1 & 2047, hi1 = (a1 - lo1) >> 11;
    int64_t lo2 = a2 & 2047, hi2 = (a2 - lo2) >> 11;
    mw->w.P = G1D_B0[lo1];
    uint8_t n = 0;
    if (hi1 != 0) mw->w.init_pts[n++] = G2D_HI[hi1 + 2048];
    if (lo2 != 0) mw->w.init_pts[n++] = L2D_LO[lo2];
    if (hi2 != 0) mw->w.init_pts[n++] = L2D_HI[hi2 + 2048];
    mw->w.init_pts[n++] = ctx->Q[tid];
    mw->w.n_init = n;
    mw->w.init_stage = 1;
}

static void *mt_wild_worker(void *arg_ptr) {
    MultiThreadArg *ta = (MultiThreadArg *)arg_ptr;
    MultiCtx *ctx = ta->ctx;
    int B = ctx->batch_size;
    Rng rng;
    rng_seed(&rng, ctx->seed_base ^ ((uint64_t)(ta->tid + 99) * 0xbf58476d1ce4e5b9ULL));

    /* Küçük Wild yayılımı (rW = 0.08 * L_hex): her hedef zaten H_L içinde! */
    int64_t rW = (int64_t)(0.08 * (double)ctx->L_hex);
    if (rW < 16) rW = 16;

    MultiWalkSlot slots[BATCH_B];
    for (int i = 0; i < B; i++) init_mt_wild(&slots[i], ctx, &rng, rW);

    const uint64_t dp_mask = (1ULL << ctx->dp_bits) - 1ULL;
    const uint64_t chain_limit = (10ULL << ctx->dp_bits) + 32ULL;
    Point *P_ptrs[BATCH_B];
    const Point *A_ptrs[BATCH_B];

    while (atomic_load_explicit(&ctx->remaining, memory_order_relaxed) > 0) {
        int active = 0;
        for (int i = 0; i < B; i++) {
            MultiWalkSlot *mw = &slots[i];
            if (mw->target_id < 0 || atomic_load_explicit(&ctx->solved_mask[mw->target_id], memory_order_relaxed)) {
                init_mt_wild(mw, ctx, &rng, rW);
                if (mw->target_id < 0) continue;
            }
            WalkSlot *w = &mw->w;
            if (w->init_stage > 0) {
                P_ptrs[active] = &w->P;
                A_ptrs[active] = &w->init_pts[w->init_stage - 1];
                w->init_stage++;
                if (w->init_stage > w->n_init) w->init_stage = 0;
                active++;
                continue;
            }
            int u_idx = 0;
            uint64_t key_lo = 0, key_hi = 0;
            key_lo = mu6_canon(&w->P, &u_idx, &key_hi);
            if (((key_lo & dp_mask) == 0ULL && w->step > 0) || w->step >= chain_limit) {
                if ((key_lo & dp_mask) == 0ULL && w->step > 0) {
                    U256 kf;
                    if (dp_lookup_tame_readonly(ctx->dp, key_lo, key_hi, w->a1, w->a2, (uint8_t)u_idx, &kf)) {
                        int expected = 0;
                        if (atomic_compare_exchange_strong(&ctx->solved_mask[mw->target_id], &expected, 1)) {
                            ctx->k_found[mw->target_id] = kf;
                            atomic_fetch_sub(&ctx->remaining, 1);
                        }
                    }
                }
                init_mt_wild(mw, ctx, &rng, rW);
                if (mw->target_id < 0) continue;
                P_ptrs[active] = &mw->w.P;
                A_ptrs[active] = &mw->w.init_pts[0];
                mw->w.init_stage = (mw->w.n_init > 1) ? 2 : 0;
                active++;
                continue;
            }
            int cyc_len = 0;
            int lim = (w->step < 8) ? (int)w->step : 8;
            for (int k = 1; k <= lim; k++) if (w->hist[(w->step - (uint64_t)k) & 7] == key_lo) { cyc_len = k; break; }
            w->hist[w->step & 7] = key_lo;
            int h = (cyc_len > 0)
                ? (int)(splitmix64(key_lo ^ ((uint64_t)cyc_len * 0x9e3779b97f4a7c15ULL)) & (NJ - 1))
                : (int)(splitmix64(key_lo) & (NJ - 1));
            P_ptrs[active] = &w->P;
            A_ptrs[active] = &ctx->j_pt[h][u_idx];
            w->a1 += ctx->j_d1[h][u_idx];
            w->a2 += ctx->j_d2[h][u_idx];
            w->step++;
            active++;
        }
        if (active == 0) break;
        batch_ec_add(P_ptrs, A_ptrs, active);
        ta->ec_ops += (uint64_t)active;
    }
    return NULL;
}

static void run_multitarget_benchmark(ShardedDP *dp, int n_threads) {
    printf("\n========================================================================================================\n");
    printf("BENCHMARK 4: ÇOK-HEDEFLİ (M-TARGET) PAYLAŞIMLI TAME mu_6-KANGAROO (Gerçek 256-bit secp256k1, W = 2^36)\n");
    printf("========================================================================================================\n");
    printf("  %-4s | %-12s | %-15s | %-16s | %-12s | %-10s\n",
           "M", "Toplam Ops", "Ops/(M*sqrt(W))", "Teori 0.8165/√M", "Süre/hedef", "Doğrulama");
    printf("--------------------------------------------------------------------------------------------------------\n");

    const int log2_W = 36;
    const double W_target = (double)(1ULL << log2_W);
    const int64_t L_hex = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (W_target - 1.0))) / 6.0);
    const double W_h = 3.0 * (double)L_hex * (double)L_hex + 3.0 * (double)L_hex + 1.0;
    const double sw = sqrt(W_h);
    const int Ms[] = {1, 4, 16, 64};

    Rng rng;
    rng_seed(&rng, 0xABCDEF1234567890ULL);

    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        int trials = (M <= 4) ? 8 : 4;
        double sum_ops = 0.0, sum_ms = 0.0;

        for (int tr = 0; tr < trials; tr++) {
            dp_clear(dp);
            MultiCtx ctx;
            memset(&ctx, 0, sizeof(ctx));
            ctx.M = M;
            ctx.L_hex = L_hex;
            ctx.dp_bits = 6; /* tau = 64 -> P*tau = 256*64 = 16384 = 0.06*sqrt(W)! */
            ctx.n_threads = n_threads;
            ctx.batch_size = 32;
            ctx.dp = dp;
            ctx.seed_base = 0x7777ULL + (uint64_t)(mi * 100 + tr);
            atomic_init(&ctx.remaining, M);

            /* Optimal Tame bütçesi: N_T = sqrt(M * W / 6) */
            double N_T = sqrt((double)M * W_h / 6.0);
            ctx.tame_budget_per_thread = (uint64_t)(N_T / (double)n_threads);

            /* Sıçrama tablosu: s_max = 0.12 * L_hex / sqrt(tau) */
            int64_t s_max = (int64_t)(0.12 * (double)L_hex / sqrt((double)(1ULL << ctx.dp_bits)));
            if (s_max < 8) s_max = 8;
            SolveCtx tmp_ctx;
            memset(&tmp_ctx, 0, sizeof(tmp_ctx));
            tmp_ctx.algo = ALGO_2D_HEX_MU6;
            tmp_ctx.jump_kind = JUMP_UNIFORM_HEX;
            build_jump_table(&tmp_ctx, s_max);
            memcpy(ctx.j_pt, tmp_ctx.j_pt, sizeof(ctx.j_pt));
            memcpy(ctx.j_d1, tmp_ctx.j_d1, sizeof(ctx.j_d1));
            memcpy(ctx.j_d2, tmp_ctx.j_d2, sizeof(ctx.j_d2));

            for (int j = 0; j < M; j++) {
                int64_t k1, k2;
                sample_hexagon(&rng, L_hex, &k1, &k2);
                ctx.k_true[j] = sc_from_eisenstein(k1, k2);
                ctx.Q[j] = fast_2d_scalar(k1, k2);
                atomic_init(&ctx.solved_mask[j], 0);
            }

            pthread_t th[16];
            MultiThreadArg args[16];
            double t0 = now_ms();
            /* Faz 1: Paylaşımlı Tame */
            for (int t = 0; t < n_threads; t++) {
                args[t] = (MultiThreadArg){&ctx, t, 0};
                pthread_create(&th[t], NULL, mt_tame_worker, &args[t]);
            }
            uint64_t total_ops = 0;
            for (int t = 0; t < n_threads; t++) {
                pthread_join(th[t], NULL);
                total_ops += args[t].ec_ops;
            }
            /* Faz 2: M hedef Wild (lock-free Tame tablosuna karşı!) */
            for (int t = 0; t < n_threads; t++) {
                args[t] = (MultiThreadArg){&ctx, t, 0};
                pthread_create(&th[t], NULL, mt_wild_worker, &args[t]);
            }
            for (int t = 0; t < n_threads; t++) {
                pthread_join(th[t], NULL);
                total_ops += args[t].ec_ops;
            }
            double t1 = now_ms();

            /* %100 assert: tüm M anahtar gerçek secp256k1'de k*G == Q! */
            for (int j = 0; j < M; j++) {
                assert(u256_eq(&ctx.k_found[j], &ctx.k_true[j]));
                Point chk = ec_scalar_mul(&ctx.k_found[j], &POINT_G);
                assert(!chk.inf && u256_eq(&chk.x, &ctx.Q[j].x) && u256_eq(&chk.y, &ctx.Q[j].y));
            }
            sum_ops += (double)total_ops;
            sum_ms += (t1 - t0);
        }

        double avg_ops = sum_ops / trials;
        double avg_ms = sum_ms / trials;
        double per_target_c = avg_ops / ((double)M * sw);
        double theory_c = sqrt(2.0 / 3.0) / sqrt((double)M);
        printf("  %-4d | %12.0f | %13.4f√W | %14.4f√W | %9.2f ms | 100%% (%d/%d)\n",
               M, avg_ops, per_target_c, theory_c, avg_ms / (double)M, M, M);
    }
    printf("========================================================================================================\n");
}

/* ============================================================================
 * 9. ÖZ-DOĞRULAMA (GERÇEK 256-BİT SECP256K1 %100 ASSERT)
 * ============================================================================ */

static void self_tests(void) {
    POINT_G = (Point){SECP_GX, SECP_GY, false};
    assert(point_on_curve(&POINT_G));

    /* beta^2 + beta + 1 == 0 (mod p) & lam^2 + lam + 1 == 0 (mod n) */
    fe_mul(&BETA2, &SECP_BETA, &SECP_BETA);
    U256 one = {{1, 0, 0, 0}}, sum;
    fe_add(&sum, &BETA2, &SECP_BETA);
    fe_add(&sum, &sum, &one);
    assert(u256_is_zero(&sum));

    sc_mul(&LAM2, &SECP_LAM, &SECP_LAM);
    sc_add(&sum, &LAM2, &SECP_LAM);
    sc_add(&sum, &sum, &one);
    assert(u256_is_zero(&sum));

    /* Fermat fe_inv doğrulaması (500 rastgele 256-bit alan elemanı) */
    Rng rng;
    rng_seed(&rng, 0x123456789ABCDEF0ULL);
    for (int t = 0; t < 500; t++) {
        U256 a = {{rng_next(&rng), rng_next(&rng), rng_next(&rng), rng_next(&rng) & 0x7FFFFFFFFFFFFFFFULL}};
        if (u256_is_zero(&a)) a.d[0] = 1;
        U256 inv, prod;
        fe_inv(&inv, &a);
        fe_mul(&prod, &a, &inv);
        assert(u256_eq(&prod, &one));
    }

    /* MU_6 skaler ve (1 - u)^{-1} mod n tabloları */
    MU6_SC[0] = one;
    MU6_SC[1] = SECP_LAM;
    MU6_SC[2] = LAM2;
    sc_neg(&MU6_SC[3], &one);
    sc_neg(&MU6_SC[4], &SECP_LAM);
    sc_neg(&MU6_SC[5], &LAM2);
    for (int u = 1; u < 6; u++) {
        U256 diff, prod;
        sc_sub(&diff, &one, &MU6_SC[u]);
        sc_inv(&MU6_INV_ONE_MINUS[u], &diff);
        sc_mul(&prod, &diff, &MU6_INV_ONE_MINUS[u]);
        assert(u256_eq(&prod, &one));
    }

    /* Gerçek secp256k1 GLV doğrulaması: phi(G) == lambda * G ve (n - 1) * G == -G */
    Point phiG = point_phi(&POINT_G);
    Point lamG = ec_scalar_mul(&SECP_LAM, &POINT_G);
    assert(!phiG.inf && u256_eq(&phiG.x, &lamG.x) && u256_eq(&phiG.y, &lamG.y));
    U256 nm1 = SECP_N;
    nm1.d[0] -= 1ULL;
    Point nm1G = ec_scalar_mul(&nm1, &POINT_G);
    Point negG = point_neg(&POINT_G);
    assert(!nm1G.inf && u256_eq(&nm1G.x, &negG.x) && u256_eq(&nm1G.y, &negG.y));

    /* Ön-tabloların doğruluğu */
    init_fast_tables();
    for (int t = 0; t < 40; t++) {
        int64_t a = rng_range_i64(&rng, -(1LL << 42), (1LL << 42));
        Point P1 = fast_1d_scalar(a);
        U256 sa = sc_from_i64(a);
        Point P2 = ec_scalar_mul(&sa, &POINT_G);
        assert(u256_eq(&P1.x, &P2.x) && u256_eq(&P1.y, &P2.y));

        int64_t k1 = rng_range_i64(&rng, -(1LL << 21), (1LL << 21));
        int64_t k2 = rng_range_i64(&rng, -(1LL << 21), (1LL << 21));
        Point Q1 = fast_2d_scalar(k1, k2);
        U256 sk = sc_from_eisenstein(k1, k2);
        Point Q2 = ec_scalar_mul(&sk, &POINT_G);
        assert(u256_eq(&Q1.x, &Q2.x) && u256_eq(&Q1.y, &Q2.y));
    }

    /* mu_6 kanonikleştirme (tek-çarpımlı x2 = -(x0+x1) ve P.y&1 paritesi) %100 eşvaryantlık! */
    for (int t = 0; t < 200; t++) {
        int64_t k1 = rng_range_i64(&rng, -1000000, 1000000);
        int64_t k2 = rng_range_i64(&rng, -1000000, 1000000);
        if (k1 == 0 && k2 == 0) k1 = 1;
        Point P = fast_2d_scalar(k1, k2);
        int u0 = 0;
        uint64_t hi0 = 0;
        uint64_t lo0 = mu6_canon(&P, &u0, &hi0);
        for (int u = 0; u < 6; u++) {
            Point Pu = point_mul_mu6(&P, u);
            int uu = 0;
            uint64_t hiu = 0;
            uint64_t lou = mu6_canon(&Pu, &uu, &hiu);
            assert(lou == lo0 && hiu == hi0 && mu6_div(uu, u0) == u);
        }
    }

    /* Montgomery batch_ec_add doğrulaması (B = 64) */
    Point bp[BATCH_B], ba[BATCH_B], bref[BATCH_B];
    Point *pp[BATCH_B];
    const Point *ap[BATCH_B];
    for (int i = 0; i < BATCH_B; i++) {
        bp[i] = fast_2d_scalar(i + 10, -i - 3);
        ba[i] = fast_2d_scalar(2 * i + 7, i - 5);
        bref[i] = ec_add_scalar(&bp[i], &ba[i]);
        pp[i] = &bp[i];
        ap[i] = &ba[i];
    }
    batch_ec_add(pp, ap, BATCH_B);
    for (int i = 0; i < BATCH_B; i++) {
        assert(bp[i].inf == bref[i].inf && u256_eq(&bp[i].x, &bref[i].x) && u256_eq(&bp[i].y, &bref[i].y));
    }

    printf("[OK] Gerçek 256-bit secp256k1 (p, n, G, phi(G)==lam*G, 4x64 Solinas, Fermat inv, Batch-64, mu_6-eşvaryantlık) %%100 doğrulandı!\n\n");
}

/* ============================================================================
 * 10. ANA BENCHMARK PAKETİ (W = 2^24 .. 2^44, 8-ÇEKİRDEK ÖLÇEKLENME, KILL-SWITCH)
 * ============================================================================ */

int main(int argc, char **argv) {
    self_tests();

    ShardedDP dp;
    /* 2^20 = 1,048,576 slot (256 shard x 4096 slot, ~40 MB RAM) -> W=2^44'e kadar rahat! */
    dp_init(&dp, 1ULL << 20);

    Rng rng;
    rng_seed(&rng, 0x20261219DEADBEEFULL);

    if (argc > 1 && strcmp(argv[1], "--killswitch") == 0) {
        /* Yüksek istatistiksel hassasiyetli (250 ortak hedef, SE ~ +-0.025*sqrt(W)) Kill-Switch! */
        const int b = 34;
        const double Wt = (double)(1ULL << b);
        const int64_t L_h = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (Wt - 1.0))) / 6.0);
        const double W_h = 3.0 * (double)L_h * (double)L_h + 3.0 * (double)L_h + 1.0;
        const int n_tr = 250;

        Point Qs[250]; U256 Ks[250]; uint64_t Seeds[250];
        for (int i = 0; i < n_tr; i++) {
            int64_t k1, k2;
            sample_hexagon(&rng, L_h, &k1, &k2);
            Ks[i] = sc_from_eisenstein(k1, k2);
            Qs[i] = fast_2d_scalar(k1, k2);
            Seeds[i] = rng_next(&rng);
        }

        typedef struct {
            const char *name;
            JumpKind    jk;
            double      rT, rW;
            int         pT;
            double      theory;
        } Cand;

        const Cand cands[] = {
            {"1) Baz Hex mu_6 (rT=0.50, rW=0.85)",      JUMP_UNIFORM_HEX,    0.50, 0.85, 40, 0.7372},
            {"2) 12-Yönlü Yıldız Sıçrama (Baz rT/rW)",  JUMP_12WAY_STAR,     0.50, 0.85, 40, 0.7372},
            {"3) Ağırlıklı Gauss-Altıgen (Baz rT/rW)",  JUMP_WEIGHTED_GAUSS, 0.50, 0.85, 40, 0.7372},
            {"4) Pinpoint-Tame (rT=0.19, rW=0.98)",     JUMP_UNIFORM_HEX,    0.19, 0.98, 40, 0.6930},
            {"5) Pinpoint-Tame (rT=0.15, rW=1.00)",     JUMP_UNIFORM_HEX,    0.15, 1.00, 40, 0.6840},
            {"6) Pinpoint (0.19, 0.98) + Gauss Jump",   JUMP_WEIGHTED_GAUSS, 0.19, 0.98, 40, 0.6930},
            {"7) Saf-Wild mu_6 (pT=0, rW=0.83)",        JUMP_UNIFORM_HEX,    0.00, 0.83,  0, 0.9279},
        };
        printf("================================================================================================================\n");
        printf("YÜKSEK-HASSASİYETLİ KILL-SWITCH (Gerçek 256-bit secp256k1, W = 2^34, N = %d ortak hedef, Ortalama ± SE)\n", n_tr);
        printf("================================================================================================================\n");
        printf("  %-40s | %-10s | %-18s | %-9s | %-8s | %s\n",
               "Aday Strateji", "Teori c", "Canlı c ± SE", "vs Baz", "z-skoru", "Karar");
        printf("----------------------------------------------------------------------------------------------------------------\n");
        double base_vals[250] = {0};
        double base_mean = 0.0;
        for (int ci = 0; ci < 7; ci++) {
            double vals[250];
            double s = 0.0, s2 = 0.0, diff_s = 0.0, diff_s2 = 0.0;
            for (int tr = 0; tr < n_tr; tr++) {
                SolveResult r = run_parallel_solver(
                    ALGO_2D_HEX_MU6, cands[ci].jk, b, L_h,
                    cands[ci].rT, cands[ci].rW, cands[ci].pT,
                    8, 16, Qs[tr], Ks[tr], &dp, Seeds[tr]
                );
                double c = (double)r.ec_ops / sqrt(W_h);
                vals[tr] = c;
                s += c; s2 += c * c;
                if (ci == 0) base_vals[tr] = c;
                else {
                    double d = c - base_vals[tr];
                    diff_s += d; diff_s2 += d * d;
                }
            }
            double mean = s / n_tr;
            double var = (s2 / n_tr) - mean * mean;
            double se = sqrt(var / n_tr);
            if (ci == 0) {
                base_mean = mean;
                printf("  %-40s | %8.4f√W | %7.4f ± %6.4f√W |    +0.00%% |     0.00 | BAZ\n",
                       cands[ci].name, cands[ci].theory, mean, se);
            } else {
                double dmean = diff_s / n_tr;
                double dvar = (diff_s2 / n_tr) - dmean * dmean;
                double dse = sqrt(dvar / n_tr);
                double z = (dse > 1e-12) ? (dmean / dse) : 0.0;
                double pct = (mean - base_mean) / base_mean * 100.0;
                const char *v = (z < -2.0) ? "POZİTİF (p<0.05!)"
                              : (z > 2.0)  ? "DAHA KÖTÜ"
                              : "NÖTR (fark yok)";
                printf("  %-40s | %8.4f√W | %7.4f ± %6.4f√W | %+8.2f%% | %+8.2f | %s\n",
                       cands[ci].name, cands[ci].theory, mean, se, pct, z, v);
            }
            fflush(stdout);
        }
        printf("================================================================================================================\n");
        dp_free(&dp);
        return 0;
    }

    /* =========================================================================
     * BENCHMARK 1: GERÇEK 256-BİT SECP256K1 W = 2^24 .. 2^44 ANA TABLO (8 ÇEKİRDEK)
     * ========================================================================= */
    const int log2_Ws[]   = {24, 28, 32, 36, 40, 42, 44};
    const int trials_1d[] = {40, 30, 24, 16,  8,  5,  3};
    const int trials_h[]  = {50, 40, 32, 24, 14,  8,  5};
    const int n_sizes = 7;

    printf("=====================================================================================================================================\n");
    printf("BENCHMARK 1: GERÇEK 256-BİT SECP256K1 (8-ÇEKİRDEK + BATCH-64) — ADIM / sqrt(W) VE GERÇEK DUVAR-SAATİ (ms)\n");
    printf("=====================================================================================================================================\n");
    printf("%-6s | %-15s | %-15s | %-16s | %-17s | %-15s | %-9s\n",
           "log2 W", "1D GR (mu2)", "2D Rect (mu2)", "Hex mu6 Baz", "Hex mu6 Pinpoint", "Saf-Wild mu6", "Hız(Mop/s)");
    printf("-------------------------------------------------------------------------------------------------------------------------------------\n");

    for (int si = 0; si < n_sizes; si++) {
        int b = log2_Ws[si];
        int n_th = (b <= 24) ? 2 : ((b <= 28) ? 4 : 8);
        int bs   = (b <= 32) ? 16 : ((b <= 36) ? 32 : 64);
        uint64_t W_target = 1ULL << b;
        double sw = sqrt((double)W_target);

        int64_t L_r = (int64_t)llround((sw - 1.0) / 2.0);
        int64_t L_h = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (double)(W_target - 1))) / 6.0);
        double W_r = (double)(2 * L_r + 1) * (double)(2 * L_r + 1);
        double W_h = 3.0 * (double)L_h * (double)L_h + 3.0 * (double)L_h + 1.0;

        double c_sum[5] = {0}, ms_sum[5] = {0};
        double hex_ops_tot = 0.0, hex_ms_tot = 0.0;

        /* 1) 1D Galbraith-Ruprai (mu2, merkezli [-W/2, +W/2]) & 2) 2D Rect (mu2) */
        for (int tr = 0; tr < trials_1d[si]; tr++) {
            int64_t halfW = (int64_t)(W_target / 2ULL);
            int64_t k1d = rng_range_i64(&rng, -halfW, halfW);
            U256 sc1 = sc_from_i64(k1d);
            Point Q1 = fast_1d_scalar(k1d);
            SolveResult r1 = run_parallel_solver(
                ALGO_1D_GR_MU2, JUMP_UNIFORM_HEX, b, (int64_t)W_target,
                0.25, 0.50, 45, n_th, bs, Q1, sc1, &dp, rng_next(&rng)
            );
            c_sum[0] += (double)r1.ec_ops / sw;
            ms_sum[0] += r1.wall_ms;

            int64_t rx = rng_range_i64(&rng, -L_r, L_r);
            int64_t ry = rng_range_i64(&rng, -L_r, L_r);
            U256 scr = sc_from_eisenstein(rx, ry);
            Point Qr = fast_2d_scalar(rx, ry);
            SolveResult r2 = run_parallel_solver(
                ALGO_2D_RECT_MU2, JUMP_UNIFORM_HEX, b, L_r,
                0.85, 0.85, 50, n_th, bs, Qr, scr, &dp, rng_next(&rng)
            );
            c_sum[1] += (double)r2.ec_ops / sqrt(W_r);
            ms_sum[1] += r2.wall_ms;
        }

        /* 3) Hex mu6 Baz (0.50, 0.85, 40%), 4) Hex mu6 Pinpoint (0.19, 0.98, 40%), 5) Saf-Wild (0, 0.83, 0%) */
        for (int tr = 0; tr < trials_h[si]; tr++) {
            int64_t k1, k2;
            sample_hexagon(&rng, L_h, &k1, &k2);
            U256 sc = sc_from_eisenstein(k1, k2);
            Point Q = fast_2d_scalar(k1, k2);

            SolveResult r3 = run_parallel_solver(
                ALGO_2D_HEX_MU6, JUMP_UNIFORM_HEX, b, L_h,
                0.50, 0.85, 40, n_th, bs, Q, sc, &dp, rng_next(&rng)
            );
            c_sum[2] += (double)r3.ec_ops / sqrt(W_h);
            ms_sum[2] += r3.wall_ms;
            hex_ops_tot += (double)r3.ec_ops;
            hex_ms_tot  += r3.wall_ms;

            SolveResult r4 = run_parallel_solver(
                ALGO_2D_HEX_MU6, JUMP_UNIFORM_HEX, b, L_h,
                0.19, 0.98, 40, n_th, bs, Q, sc, &dp, rng_next(&rng)
            );
            c_sum[3] += (double)r4.ec_ops / sqrt(W_h);
            ms_sum[3] += r4.wall_ms;
            hex_ops_tot += (double)r4.ec_ops;
            hex_ms_tot  += r4.wall_ms;

            SolveResult r5 = run_parallel_solver(
                ALGO_2D_HEX_MU6, JUMP_UNIFORM_HEX, b, L_h,
                0.00, 0.83, 0, n_th, bs, Q, sc, &dp, rng_next(&rng)
            );
            c_sum[4] += (double)r5.ec_ops / sqrt(W_h);
            ms_sum[4] += r5.wall_ms;
        }

        double mops = (hex_ops_tot / 1e6) / (hex_ms_tot / 1000.0);
        printf("2^%-4d | %5.3f (%6.1fms) | %5.3f (%6.1fms) | %5.3f (%6.1fms) | %5.3f (%6.1fms) | %5.3f (%6.1fms) | %7.2f\n",
               b,
               c_sum[0] / trials_1d[si], ms_sum[0] / trials_1d[si],
               c_sum[1] / trials_1d[si], ms_sum[1] / trials_1d[si],
               c_sum[2] / trials_h[si],  ms_sum[2] / trials_h[si],
               c_sum[3] / trials_h[si],  ms_sum[3] / trials_h[si],
               c_sum[4] / trials_h[si],  ms_sum[4] / trials_h[si],
               mops);
        fflush(stdout);
    }
    printf("-------------------------------------------------------------------------------------------------------------------------------------\n");
    printf("Teori  | 1.276 * sqrt(W) | 1.540 * sqrt(W) | 0.737 * sqrt(W)  | 0.693 * sqrt(W)   | 0.928 * sqrt(W) | —\n");
    printf("=====================================================================================================================================\n");

    /* =========================================================================
     * BENCHMARK 2: 8-ÇEKİRDEK ÖLÇEKLENME TESTİ (W = 2^40, 1 vs 2 vs 4 vs 8 THREAD)
     * ========================================================================= */
    printf("\n========================================================================================================\n");
    printf("BENCHMARK 2: ÇOK-ÇEKİRDEK ÖLÇEKLENME (Gerçek 256-bit secp256k1, W = 2^40, Hex mu_6 Pinpoint, 8 deney)\n");
    printf("========================================================================================================\n");
    printf("  %-8s | %-12s | %-14s | %-13s | %-14s\n",
           "Çekirdek", "Ort. Adım/√W", "Ort. Süre (ms)", "Hız (Mops/s)", "Paralel Ölçek");
    printf("--------------------------------------------------------------------------------------------------------\n");
    {
        const int b = 40;
        const double Wt = (double)(1ULL << b);
        const int64_t L_h = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (Wt - 1.0))) / 6.0);
        const double W_h = 3.0 * (double)L_h * (double)L_h + 3.0 * (double)L_h + 1.0;
        const int th_list[] = {1, 2, 4, 8};
        const int n_tr = 8;
        Point Qs[8]; U256 Ks[8]; uint64_t Seeds[8];
        for (int i = 0; i < n_tr; i++) {
            int64_t k1, k2;
            sample_hexagon(&rng, L_h, &k1, &k2);
            Ks[i] = sc_from_eisenstein(k1, k2);
            Qs[i] = fast_2d_scalar(k1, k2);
            Seeds[i] = rng_next(&rng);
        }
        double base_mops = 0.0;
        for (int ti = 0; ti < 4; ti++) {
            int nt = th_list[ti];
            double s_c = 0.0, s_ms = 0.0, s_ops = 0.0;
            for (int tr = 0; tr < n_tr; tr++) {
                SolveResult r = run_parallel_solver(
                    ALGO_2D_HEX_MU6, JUMP_UNIFORM_HEX, b, L_h,
                    0.19, 0.98, 40, nt, 64, Qs[tr], Ks[tr], &dp, Seeds[tr]
                );
                s_c += (double)r.ec_ops / sqrt(W_h);
                s_ms += r.wall_ms;
                s_ops += (double)r.ec_ops;
            }
            double mops = (s_ops / 1e6) / (s_ms / 1000.0);
            if (ti == 0) base_mops = mops;
            printf("  %-8d | %10.4f√W | %11.2f ms | %10.2f    | %12.2fx\n",
                   nt, s_c / n_tr, s_ms / n_tr, mops, mops / base_mops);
            fflush(stdout);
        }
    }
    printf("========================================================================================================\n");

    /* =========================================================================
     * BENCHMARK 3: 0.737 * sqrt(W) ALTINA İNME KILL-SWITCH TESTİ (W = 2^38, 40 DENEY)
     * ========================================================================= */
    printf("\n========================================================================================================\n");
    printf("BENCHMARK 3: 0.737*sqrt(W) OPTİMİZASYON KILL-SWITCH (Gerçek 256-bit secp256k1, W = 2^38, 40 ortak hedef)\n");
    printf("========================================================================================================\n");
    printf("  %-38s | %-11s | %-11s | %-10s | %-14s\n",
           "Aday Strateji", "Teori c", "Canlı c", "vs Baz", "Kill-Switch");
    printf("--------------------------------------------------------------------------------------------------------\n");
    {
        const int b = 38;
        const double Wt = (double)(1ULL << b);
        const int64_t L_h = (int64_t)llround((-3.0 + sqrt(9.0 + 12.0 * (Wt - 1.0))) / 6.0);
        const double W_h = 3.0 * (double)L_h * (double)L_h + 3.0 * (double)L_h + 1.0;
        const int n_tr = 40;

        Point Qs[40]; U256 Ks[40]; uint64_t Seeds[40];
        for (int i = 0; i < n_tr; i++) {
            int64_t k1, k2;
            sample_hexagon(&rng, L_h, &k1, &k2);
            Ks[i] = sc_from_eisenstein(k1, k2);
            Qs[i] = fast_2d_scalar(k1, k2);
            Seeds[i] = rng_next(&rng);
        }

        typedef struct {
            const char *name;
            JumpKind    jk;
            double      rT, rW;
            int         pT;
            double      theory;
        } Cand;

        const Cand cands[] = {
            {"1) Baz Hex mu_6 (rT=0.50, rW=0.85)",      JUMP_UNIFORM_HEX,    0.50, 0.85, 40, 0.7372},
            {"2) 12-Yönlü Yıldız Sıçrama (Baz rT/rW)",  JUMP_12WAY_STAR,     0.50, 0.85, 40, 0.7372},
            {"3) Ağırlıklı Gauss-Altıgen Sıçrama",      JUMP_WEIGHTED_GAUSS, 0.50, 0.85, 40, 0.7372},
            {"4) Pinpoint-Tame (rT=0.19, rW=0.98)",     JUMP_UNIFORM_HEX,    0.19, 0.98, 40, 0.6930},
            {"5) Pinpoint-Tame (rT=0.15, rW=1.00)",     JUMP_UNIFORM_HEX,    0.15, 1.00, 40, 0.6840},
            {"6) Ultra-Pinpoint (rT=0.08, rW=1.00)",    JUMP_UNIFORM_HEX,    0.08, 1.00, 40, 0.6745},
        };
        double base_live = 0.0;
        for (int ci = 0; ci < 6; ci++) {
            double s_c = 0.0;
            for (int tr = 0; tr < n_tr; tr++) {
                SolveResult r = run_parallel_solver(
                    ALGO_2D_HEX_MU6, cands[ci].jk, b, L_h,
                    cands[ci].rT, cands[ci].rW, cands[ci].pT,
                    8, 32, Qs[tr], Ks[tr], &dp, Seeds[tr]
                );
                s_c += (double)r.ec_ops / sqrt(W_h);
            }
            double live = s_c / n_tr;
            if (ci == 0) base_live = live;
            double pct = (live - base_live) / base_live * 100.0;
            const char *verdict = (ci == 0) ? "BAZ"
                                : (live < base_live * 0.96) ? "POZİTİF (<0.737!)"
                                : (live < base_live * 0.99) ? "MARJİNAL"
                                : "ELENDİ (NÖTR)";
            printf("  %-38s | %9.4f√W | %9.4f√W | %+8.2f%% | %s\n",
                   cands[ci].name, cands[ci].theory, live, pct, verdict);
            fflush(stdout);
        }
    }
    printf("========================================================================================================\n");

    /* =========================================================================
     * BENCHMARK 4: ÇOK-HEDEFLİ (M-TARGET) PAYLAŞIMLI TAME mu_6-KANGAROO
     * ========================================================================= */
    run_multitarget_benchmark(&dp, 8);

    dp_free(&dp);
    printf("\n[OK] TÜM 256-BİT SECP256K1 BENCHMARKLARI VE %s100 k*G == Q DOĞRULAMALARI TAMAMLANDI!\n", "%");
    return 0;
}
