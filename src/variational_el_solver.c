
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline double hex_cap_area(double a1, double b1, double a2, double b2, double a3, double b3) {
    if (a1 >= b1 || a2 >= b2 || a3 >= b3) return 0.0;
    double pts[6];
    int n = 0;
    pts[n++] = a1;
    pts[n++] = b1;
    double cands[4] = {a2 + a3, a2 + b3, b2 + a3, b2 + b3};
    for (int i = 0; i < 4; i++) {
        if (cands[i] > a1 && cands[i] < b1) pts[n++] = cands[i];
    }
    for (int i = 1; i < n; i++) {
        double v = pts[i];
        int j = i - 1;
        while (j >= 0 && pts[j] > v) { pts[j + 1] = pts[j]; j--; }
        pts[j + 1] = v;
    }
    double area = 0.0;
    for (int i = 0; i < n - 1; i++) {
        double u0 = pts[i], u1 = pts[i + 1];
        if (u1 - u0 <= 1e-15) continue;
        double um = 0.5 * (u0 + u1);
        double hi = (b2 < um - a3) ? b2 : (um - a3);
        double lo = (a2 > um - b3) ? a2 : (um - b3);
        if (hi > lo) area += (hi - lo) * (u1 - u0);
    }
    return area;
}

static inline double hex_overlap(double R1, double R2, double dx, double dy) {
    if (R1 <= 0.0 || R2 <= 0.0) return 0.0;
    double a1 = (-R1 > dx - R2) ? -R1 : (dx - R2);
    double b1 = ( R1 < dx + R2) ?  R1 : (dx + R2);
    double a2 = (-R1 > dy - R2) ? -R1 : (dy - R2);
    double b2 = ( R1 < dy + R2) ?  R1 : (dy + R2);
    double dxy = dx - dy;
    double a3 = (-R1 > dxy - R2) ? -R1 : (dxy - R2);
    double b3 = ( R1 < dxy + R2) ?  R1 : (dxy + R2);
    return hex_cap_area(a1, b1, a2, b2, a3, b3);
}

typedef struct {
    int K;
    int Q;
    int dirac_tame;
    int pure_wild;
    double *edges;
    double *areas;
    double *qw;
    double *M;
    double *N;
} ShellProblem;

static void build_shell_problem(ShellProblem *P, const double *edges, int K, int grid, int dirac_tame, int pure_wild) {
    P->K = K;
    P->dirac_tame = dirac_tame;
    P->pure_wild = pure_wild;
    P->edges = (double *)malloc((size_t)(K + 1) * sizeof(double));
    P->areas = (double *)malloc((size_t)K * sizeof(double));
    memcpy(P->edges, edges, (size_t)(K + 1) * sizeof(double));
    for (int i = 0; i < K; i++) {
        P->areas[i] = 3.0 * (edges[i + 1] * edges[i + 1] - edges[i] * edges[i]);
    }
    int Q = grid * (grid + 1) / 2;
    P->Q = Q;
    P->qw = (double *)malloc((size_t)Q * sizeof(double));
    double *kx = (double *)malloc((size_t)Q * sizeof(double));
    double *ky = (double *)malloc((size_t)Q * sizeof(double));
    double wsum = 0.0;
    int q = 0;
    for (int ix = 0; ix < grid; ix++) {
        for (int iy = 0; iy <= ix; iy++) {
            if (iy < ix) {
                kx[q] = (ix + 0.5) / (double)grid;
                ky[q] = (iy + 0.5) / (double)grid;
                P->qw[q] = 1.0;
            } else {
                kx[q] = (ix + 2.0 / 3.0) / (double)grid;
                ky[q] = (ix + 1.0 / 3.0) / (double)grid;
                P->qw[q] = 0.5;
            }
            wsum += P->qw[q];
            q++;
        }
    }
    for (int i = 0; i < Q; i++) P->qw[i] /= wsum;

    size_t KK = (size_t)K * (size_t)K;
    P->N = (double *)calloc((size_t)Q * KK, sizeof(double));
    if (pure_wild) P->M = NULL;
    else if (dirac_tame) P->M = (double *)calloc((size_t)Q * (size_t)K, sizeof(double));
    else P->M = (double *)calloc((size_t)Q * KK, sizeof(double));

    int Kp1 = K + 1;
    double *O = (double *)malloc((size_t)Kp1 * (size_t)Kp1 * sizeof(double));

    for (int qi = 0; qi < Q; qi++) {
        double x = kx[qi], y = ky[qi];
        if (!pure_wild) {
            if (dirac_tame) {
                double dxy = fabs(x - y);
                double rk = fabs(x);
                if (fabs(y) > rk) rk = fabs(y);
                if (dxy > rk) rk = dxy;
                for (int j = 0; j < K; j++) {
                    if ((rk >= edges[j] && rk < edges[j + 1]) || (j == K - 1 && rk <= edges[j + 1] + 1e-12)) {
                        P->M[(size_t)qi * K + j] = 6.0 / P->areas[j];
                        break;
                    }
                }
            } else {
                for (int a = 0; a <= K; a++)
                    for (int b = 0; b <= K; b++)
                        O[a * Kp1 + b] = hex_overlap(edges[a], edges[b], x, y);
                double *Mq = P->M + (size_t)qi * KK;
                for (int i = 0; i < K; i++) {
                    for (int j = 0; j < K; j++) {
                        double val = O[(i + 1) * Kp1 + (j + 1)] - O[i * Kp1 + (j + 1)]
                                   - O[(i + 1) * Kp1 + j]       + O[i * Kp1 + j];
                        if (val < 0.0) val = 0.0;
                        Mq[i * K + j] = 6.0 * val / (P->areas[i] * P->areas[j]);
                    }
                }
            }
        }
        double shifts[5][2] = {
            {2.0 * x, 2.0 * y},
            {x + y, 2.0 * y - x},
            {x - y, x},
            {2.0 * x - y, x + y},
            {y, y - x}
        };
        double *Nq = P->N + (size_t)qi * KK;
        for (int s = 0; s < 5; s++) {
            double dx = shifts[s][0], dy = shifts[s][1];
            for (int a = 0; a <= K; a++) {
                for (int b = a; b <= K; b++) {
                    double v = hex_overlap(edges[a], edges[b], dx, dy);
                    O[a * Kp1 + b] = v;
                    O[b * Kp1 + a] = v;
                }
            }
            for (int i = 0; i < K; i++) {
                for (int j = i; j < K; j++) {
                    double val = O[(i + 1) * Kp1 + (j + 1)] - O[i * Kp1 + (j + 1)]
                               - O[(i + 1) * Kp1 + j]       + O[i * Kp1 + j];
                    if (val < 0.0) val = 0.0;
                    double inc = val / (P->areas[i] * P->areas[j]);
                    Nq[i * K + j] += inc;
                    if (j != i) Nq[j * K + i] += inc;
                }
            }
        }
    }
    free(O); free(kx); free(ky);
}

static void free_shell_problem(ShellProblem *P) {
    free(P->edges); free(P->areas); free(P->qw); free(P->M); free(P->N);
}

static double eval_and_grad(
    const ShellProblem *P, const double *a, const double *b, double pT,
    double *rT, double *rW, double *dpT
) {
    int K = P->K, Q = P->Q;
    size_t KK = (size_t)K * (size_t)K;
    double pW = 1.0 - pT;
    double c_pref = sqrt(M_PI / 2.0) / sqrt(3.0);

    if (rT) memset(rT, 0, (size_t)K * sizeof(double));
    if (rW) memset(rW, 0, (size_t)K * sizeof(double));
    double g_pT = 0.0, J = 0.0;

    double *Mb = (double *)malloc((size_t)K * sizeof(double));
    double *Nb = (double *)malloc((size_t)K * sizeof(double));
    double *Ma = (double *)malloc((size_t)K * sizeof(double));

    for (int qi = 0; qi < Q; qi++) {
        double tw = 0.0, ww = 0.0;
        const double *Nq = P->N + (size_t)qi * KK;
        for (int i = 0; i < K; i++) {
            double s = 0.0;
            const double *row = Nq + i * K;
            for (int j = 0; j < K; j++) s += row[j] * b[j];
            Nb[i] = s;
            ww += b[i] * s;
        }
        if (!P->pure_wild && pT > 0.0) {
            if (P->dirac_tame) {
                const double *Mq = P->M + (size_t)qi * K;
                for (int j = 0; j < K; j++) tw += Mq[j] * b[j];
            } else {
                const double *Mq = P->M + (size_t)qi * KK;
                for (int i = 0; i < K; i++) {
                    double s = 0.0;
                    const double *row = Mq + i * K;
                    for (int j = 0; j < K; j++) s += row[j] * b[j];
                    Mb[i] = s;
                    tw += a[i] * s;
                }
            }
        }
        double lam = 2.0 * pT * pW * tw + pW * pW * ww;
        if (lam <= 1e-18) { free(Mb); free(Nb); free(Ma); return 1e9; }
        double term = P->qw[qi] * c_pref / sqrt(lam);
        J += term;
        if (rT || rW || dpT) {
            double gq = 0.5 * term / lam;
            if (dpT) g_pT += -gq * (2.0 * (1.0 - 2.0 * pT) * tw - 2.0 * pW * ww);
            if (rT && !P->pure_wild && !P->dirac_tame && pT > 0.0) {
                double f = 2.0 * pT * pW * gq;
                for (int i = 0; i < K; i++) rT[i] += f * Mb[i];
            }
            if (rW) {
                double fw = 2.0 * pW * pW * gq;
                for (int i = 0; i < K; i++) rW[i] += fw * Nb[i];
                if (!P->pure_wild && pT > 0.0) {
                    double ft = 2.0 * pT * pW * gq;
                    if (P->dirac_tame) {
                        const double *Mq = P->M + (size_t)qi * K;
                        for (int j = 0; j < K; j++) rW[j] += ft * Mq[j];
                    } else {
                        const double *Mq = P->M + (size_t)qi * KK;
                        for (int j = 0; j < K; j++) Ma[j] = 0.0;
                        for (int i = 0; i < K; i++) {
                            double ai = a[i];
                            if (ai == 0.0) continue;
                            const double *row = Mq + i * K;
                            for (int j = 0; j < K; j++) Ma[j] += ai * row[j];
                        }
                        for (int j = 0; j < K; j++) rW[j] += ft * Ma[j];
                    }
                }
            }
        }
    }
    if (dpT) *dpT = g_pT;
    free(Mb); free(Nb); free(Ma);
    return J;
}

typedef struct {
    double J, pT, kkt_T, kkt_W, grad_pT;
    double *a, *b;
} OptRes;

static OptRes optimize_shell(const ShellProblem *P, int init_pinpoint_tame, int max_iters) {
    int K = P->K;
    double *a = (double *)calloc((size_t)K, sizeof(double));
    double *b = (double *)calloc((size_t)K, sizeof(double));
    double *an = (double *)malloc((size_t)K * sizeof(double));
    double *bn = (double *)malloc((size_t)K * sizeof(double));
    double *rT = (double *)malloc((size_t)K * sizeof(double));
    double *rW = (double *)malloc((size_t)K * sizeof(double));

    double pT = P->pure_wild ? 0.0 : 0.40;
    if (!P->pure_wild && !P->dirac_tame) {
        if (init_pinpoint_tame) {
            a[0] = 0.85;
            for (int i = 1; i < K; i++) a[i] = 0.15 / (double)(K - 1);
        } else {
            for (int i = 0; i < K; i++) a[i] = 1.0 / (double)K;
        }
    }
    double sB = 0.0;
    for (int i = 0; i < K; i++) {
        if (P->edges[i + 1] <= 1.0001) b[i] = P->areas[i];
        else b[i] = 0.01 * P->areas[i];
        sB += b[i];
    }
    for (int i = 0; i < K; i++) b[i] /= sB;

    double dpT = 0.0;
    double J = eval_and_grad(P, a, b, pT, rT, rW, &dpT);
    double lr = 2.0;

    for (int it = 0; it < max_iters; it++) {
        double dotT = 0.0, maxT = -1e9, dotW = 0.0, maxW = -1e9;
        for (int i = 0; i < K; i++) {
            dotT += a[i] * rT[i];
            if (rT[i] > maxT) maxT = rT[i];
            dotW += b[i] * rW[i];
            if (rW[i] > maxW) maxW = rW[i];
        }
        double kktT = (P->pure_wild || P->dirac_tame) ? 0.0 : (maxT - dotT);
        double kktW = maxW - dotW;
        if (kktT < 1e-7 && kktW < 1e-7 && fabs(dpT) < 1e-7 && it > 50) break;

        int accepted = 0;
        double step = lr;
        for (int bt = 0; bt < 24; bt++) {
            if (!P->pure_wild && !P->dirac_tame) {
                double mT = -1e30;
                for (int i = 0; i < K; i++) {
                    double v = step * (rT[i] - dotT);
                    if (v > mT) mT = v;
                }
                double sumA = 0.0;
                for (int i = 0; i < K; i++) {
                    double base = (a[i] > 1e-12) ? a[i] : 1e-12;
                    an[i] = base * exp(step * (rT[i] - dotT) - mT);
                    sumA += an[i];
                }
                for (int i = 0; i < K; i++) an[i] /= sumA;
            } else {
                memcpy(an, a, (size_t)K * sizeof(double));
            }

            double mW = -1e30;
            for (int i = 0; i < K; i++) {
                double v = step * (rW[i] - dotW);
                if (v > mW) mW = v;
            }
            double sumB = 0.0;
            for (int i = 0; i < K; i++) {
                double base = (b[i] > 1e-12) ? b[i] : 1e-12;
                bn[i] = base * exp(step * (rW[i] - dotW) - mW);
                sumB += bn[i];
            }
            for (int i = 0; i < K; i++) bn[i] /= sumB;

            double pTn = pT;
            if (!P->pure_wild) {
                pTn = pT - 0.15 * step * dpT;
                if (pTn < 0.01) pTn = 0.01;
                if (pTn > 0.90) pTn = 0.90;
            }
            double Jn = eval_and_grad(P, an, bn, pTn, NULL, NULL, NULL);
            if (Jn < J - 1e-13) {
                memcpy(a, an, (size_t)K * sizeof(double));
                memcpy(b, bn, (size_t)K * sizeof(double));
                pT = pTn;
                J = eval_and_grad(P, a, b, pT, rT, rW, &dpT);
                lr = (step * 1.25 < 20.0) ? (step * 1.25) : 20.0;
                accepted = 1;
                break;
            }
            step *= 0.5;
        }
        if (!accepted) {
            /* Frank-Wolfe direction on max-reward vertex */
            int best_iT = 0, best_iW = 0;
            for (int i = 1; i < K; i++) {
                if (rT[i] > rT[best_iT]) best_iT = i;
                if (rW[i] > rW[best_iW]) best_iW = i;
            }
            double gamma = 0.10;
            for (int bt = 0; bt < 18; bt++) {
                memcpy(an, a, (size_t)K * sizeof(double));
                memcpy(bn, b, (size_t)K * sizeof(double));
                if (!P->pure_wild && !P->dirac_tame) {
                    for (int i = 0; i < K; i++) an[i] *= (1.0 - gamma);
                    an[best_iT] += gamma;
                }
                for (int i = 0; i < K; i++) bn[i] *= (1.0 - gamma);
                bn[best_iW] += gamma;
                double Jn = eval_and_grad(P, an, bn, pT, NULL, NULL, NULL);
                if (Jn < J - 1e-13) {
                    memcpy(a, an, (size_t)K * sizeof(double));
                    memcpy(b, bn, (size_t)K * sizeof(double));
                    J = eval_and_grad(P, a, b, pT, rT, rW, &dpT);
                    accepted = 1;
                    break;
                }
                gamma *= 0.5;
            }
            if (!accepted) break;
        }
    }

    double dotT = 0.0, maxT = -1e9, dotW = 0.0, maxW = -1e9;
    for (int i = 0; i < K; i++) {
        dotT += a[i] * rT[i];
        if (rT[i] > maxT) maxT = rT[i];
        dotW += b[i] * rW[i];
        if (rW[i] > maxW) maxW = rW[i];
    }
    OptRes res = {J, pT, (P->pure_wild || P->dirac_tame) ? 0.0 : (maxT - dotT), maxW - dotW, dpT, a, b};
    free(an); free(bn); free(rT); free(rW);
    return res;
}

static void run_full_2d_euler_lagrange(
    int L, double Rmax_ratio, int pure_wild,
    double *c_out, double *pT_out, double *kkt_out, double *center_mass_out, double *corner_edge_ratio_out
) {
    int R = (int)ceil(Rmax_ratio * (double)L);
    int S = 2 * R + 1;
    int *orb_id = (int *)malloc((size_t)S * (size_t)S * sizeof(int));
    for (int i = 0; i < S * S; i++) orb_id[i] = -1;

    int max_orbs = (R + 2) * (R + 2);
    int *orb_size = (int *)calloc((size_t)max_orbs, sizeof(int));
    int *orb_in_H1 = (int *)calloc((size_t)max_orbs, sizeof(int));
    int *orb_cx = (int *)calloc((size_t)max_orbs, sizeof(int));
    int *orb_cy = (int *)calloc((size_t)max_orbs, sizeof(int));
    int n_orbs = 0;

    for (int x = 0; x <= R; x++) {
        for (int y = 0; 2 * y <= x; y++) {
            int id = n_orbs++;
            orb_cx[id] = x; orb_cy[id] = y;
            orb_in_H1[id] = (x <= L) ? 1 : 0;
            int base[2][2] = {{x, y}, {x, x - y}};
            for (int c = 0; c < 2; c++) {
                int bx = base[c][0], by = base[c][1];
                int imgs[6][2] = {
                    { bx,  by}, {-bx, -by},
                    {-by, bx - by}, { by, by - bx},
                    {by - bx, -bx}, {bx - by,  bx}
                };
                for (int u = 0; u < 6; u++) {
                    int ix = imgs[u][0], iy = imgs[u][1];
                    int idx = (ix + R) * S + (iy + R);
                    if (orb_id[idx] < 0) { orb_id[idx] = id; orb_size[id]++; }
                }
            }
        }
    }

    int W_H1 = 0;
    for (int id = 0; id < n_orbs; id++) if (orb_in_H1[id]) W_H1 += orb_size[id];

    int n_pts = 0;
    for (int x = -R; x <= R; x++)
        for (int y = -R; y <= R; y++)
            if (abs(x - y) <= R) n_pts++;
    int *px = (int *)malloc((size_t)n_pts * sizeof(int));
    int *py = (int *)malloc((size_t)n_pts * sizeof(int));
    int *po = (int *)malloc((size_t)n_pts * sizeof(int));
    int p = 0;
    for (int x = -R; x <= R; x++)
        for (int y = -R; y <= R; y++)
            if (abs(x - y) <= R) { px[p] = x; py[p] = y; po[p] = orb_id[(x + R) * S + (y + R)]; p++; }

    int n_k = 0;
    int *k_orbs = (int *)malloc((size_t)n_orbs * sizeof(int));
    for (int id = 0; id < n_orbs; id++) if (orb_in_H1[id]) k_orbs[n_k++] = id;

    double *beta = (double *)calloc((size_t)n_orbs, sizeof(double));
    for (int id = 0; id < n_orbs; id++) if (orb_in_H1[id]) beta[id] = (double)orb_size[id] / (double)W_H1;
    if (pure_wild) {
        /* 20% baslangic cekirdek kutlesi: yakinsamayi hizlandir */
        for (int id = 0; id < n_orbs; id++) beta[id] *= 0.80;
        beta[0] += 0.20;
    }

    double pT = pure_wild ? 0.0 : 0.402;
    double *rho_grid = (double *)calloc((size_t)S * (size_t)S, sizeof(double));
    double *rW = (double *)calloc((size_t)n_orbs, sizeof(double));
    double *bn = (double *)malloc((size_t)n_orbs * sizeof(double));
    double *gk = (double *)malloc((size_t)n_k * sizeof(double));

    double lr = 2.0, J = 1e9, last_kkt = 1.0;

    for (int it = 0; it < 360; it++) {
        memset(rho_grid, 0, (size_t)S * (size_t)S * sizeof(double));
        for (int i = 0; i < n_pts; i++)
            rho_grid[(px[i] + R) * S + (py[i] + R)] = beta[po[i]] / (double)orb_size[po[i]];

        double pW = 1.0 - pT;
        double J_cur = 0.0, g_pT = 0.0;
        memset(rW, 0, (size_t)n_orbs * sizeof(double));

        for (int ki = 0; ki < n_k; ki++) {
            int kid = k_orbs[ki];
            int x = orb_cx[kid], y = orb_cy[kid];
            double rho_k = beta[kid] / (double)orb_size[kid];
            double tw = pure_wild ? 0.0 : (6.0 * rho_k);
            int shifts[5][2] = {{2*x, 2*y}, {x+y, 2*y-x}, {x-y, x}, {2*x-y, x+y}, {y, y-x}};
            double ww = 0.0;
            for (int s = 0; s < 5; s++) {
                int dx = shifts[s][0], dy = shifts[s][1];
                for (int i = 0; i < n_pts; i++) {
                    int qx = px[i] + dx, qy = py[i] + dy;
                    if (qx < -R || qx > R || qy < -R || qy > R || abs(qx - qy) > R) continue;
                    ww += rho_grid[(px[i] + R) * S + (py[i] + R)] * rho_grid[(qx + R) * S + (qy + R)];
                }
            }
            /* k = 0 haric tutmak gerekir mi? W_H1'de k = 0 1/W_H1 agirlikli, ihmal edilebilir ama gercekte k != 0. */
            double lam = (2.0 * pT * pW * tw + pW * pW * ww) * (double)W_H1;
            double qw = (double)orb_size[kid] / (double)W_H1;
            double term = qw * sqrt(M_PI / (2.0 * lam));
            J_cur += term;
            double gq = 0.5 * term / lam * (double)W_H1;
            gk[ki] = gq;
            if (!pure_wild) {
                g_pT += -gq * (2.0 * (1.0 - 2.0 * pT) * tw - 2.0 * pW * ww);
                rW[kid] += 2.0 * pT * pW * 6.0 * gq / (double)orb_size[kid];
            }
        }
        J = J_cur;

        for (int ki = 0; ki < n_k; ki++) {
            int kid = k_orbs[ki];
            int x = orb_cx[kid], y = orb_cy[kid];
            double fw = 2.0 * (1.0 - pT) * (1.0 - pT) * gk[ki];
            int shifts[5][2] = {{2*x, 2*y}, {x+y, 2*y-x}, {x-y, x}, {2*x-y, x+y}, {y, y-x}};
            for (int s = 0; s < 5; s++) {
                int dx = shifts[s][0], dy = shifts[s][1];
                for (int i = 0; i < n_pts; i++) {
                    int qx = px[i] + dx, qy = py[i] + dy;
                    if (qx < -R || qx > R || qy < -R || qy > R || abs(qx - qy) > R) continue;
                    int id1 = po[i], id2 = orb_id[(qx + R) * S + (qy + R)];
                    double r1 = rho_grid[(px[i] + R) * S + (py[i] + R)];
                    double r2 = rho_grid[(qx + R) * S + (qy + R)];
                    rW[id1] += 0.5 * fw * r2 / (double)orb_size[id1];
                    rW[id2] += 0.5 * fw * r1 / (double)orb_size[id2];
                }
            }
        }

        double dotW = 0.0, maxW = -1e9;
        for (int id = 0; id < n_orbs; id++) {
            dotW += beta[id] * rW[id];
            if (rW[id] > maxW) maxW = rW[id];
        }
        last_kkt = maxW - dotW;
        if (last_kkt < 1e-6 && fabs(g_pT) < 1e-6 && it > 25) break;

        double mW = -1e30;
        for (int id = 0; id < n_orbs; id++) {
            double v = lr * (rW[id] - dotW);
            if (v > mW) mW = v;
        }
        double sumB = 0.0;
        for (int id = 0; id < n_orbs; id++) {
            double base = (beta[id] > 1e-12) ? beta[id] : 1e-12;
            bn[id] = base * exp(lr * (rW[id] - dotW) - mW);
            sumB += bn[id];
        }
        for (int id = 0; id < n_orbs; id++) beta[id] = bn[id] / sumB;
        if (!pure_wild) {
            pT -= 0.15 * lr * g_pT;
            if (pT < 0.05) pT = 0.05;
            if (pT > 0.85) pT = 0.85;
        }
        lr *= 0.992;
    }

    /* Köşe (L, 0) vs Kenar ortası (L, L/2) yoğunluk oranı */
    int id_corner = orb_id[(L + R) * S + (0 + R)];
    int id_edge   = orb_id[(L + R) * S + (L / 2 + R)];
    double rho_corner = beta[id_corner] / (double)orb_size[id_corner];
    double rho_edge   = beta[id_edge]   / (double)orb_size[id_edge];

    *c_out = J;
    *pT_out = pT;
    *kkt_out = last_kkt;
    *center_mass_out = beta[0];
    *corner_edge_ratio_out = (rho_edge > 1e-15) ? (rho_corner / rho_edge) : 0.0;

    free(orb_id); free(orb_size); free(orb_in_H1); free(orb_cx); free(orb_cy);
    free(px); free(py); free(po); free(k_orbs);
    free(beta); free(rho_grid); free(rW); free(bn); free(gk);
}

static void print_json_array(const double *arr, int n) {
    printf("[");
    for (int i = 0; i < n; i++) printf("%.8f%s", arr[i], (i + 1 < n) ? "," : "");
    printf("]");
}

int main(void) {
    printf("{\n");

    /* 1) Sıfır-aliasing halka yakınsaması: Rmax = 1.25 = 5/4, K_in in {8, 16, 32} => K_tot in {10, 20, 40}, r = 1.00 TAM KENAR!
     *    Kuadratür ızgarası grid = 4 * K_in (32, 64, 128) -> HER halkanın içinde TAM 4 kuadratür şeridi (SIFIR aliasing!) */
    int Kins[3] = {8, 16, 32};
    printf("  \"shell_convergence\": [\n");
    for (int ki = 0; ki < 3; ki++) {
        int K_in = Kins[ki];
        int K = (K_in * 5) / 4; /* 10, 20, 40 -> Rmax = 1.25, r = 1.00 tam kenar! */
        int grid = (K_in <= 16) ? 64 : 128; /* 128 = 4 * 32 -> sıfır aliasing! */
        double *edges = (double *)malloc((size_t)(K + 1) * sizeof(double));
        for (int i = 0; i <= K; i++) edges[i] = (double)i / (double)K_in;

        ShellProblem P_dirac;
        build_shell_problem(&P_dirac, edges, K, grid, 1, 0);
        OptRes r_dirac = optimize_shell(&P_dirac, 1, 1500);

        /* Free coupled: K<=20 için grid=64, K=40 için grid=64 (hızlı ve tam 2 şerit/halka -> sıfır aliasing!) */
        int grid_fc = 64;
        ShellProblem P_free;
        build_shell_problem(&P_free, edges, K, grid_fc, 0, 0);
        OptRes r_free = optimize_shell(&P_free, 1, 1200);

        ShellProblem P_pw;
        build_shell_problem(&P_pw, edges, K, grid_fc, 0, 1);
        OptRes r_pw = optimize_shell(&P_pw, 1, 1500);

        printf("    {\n");
        printf("      \"K\": %d, \"K_in\": %d, \"grid_dirac\": %d, \"grid_coupled\": %d, \"Rmax\": 1.25,\n", K, K_in, grid, grid_fc);
        printf("      \"edges\": "); print_json_array(edges, K + 1); printf(",\n");
        printf("      \"dirac_tame\": {\"c\": %.8f, \"pT\": %.6f, \"kkt_W\": %.3e, \"grad_pT\": %.3e, \"wW\": ",
               r_dirac.J, r_dirac.pT, r_dirac.kkt_W, r_dirac.grad_pT);
        print_json_array(r_dirac.b, K); printf("},\n");
        printf("      \"free_coupled\": {\"c\": %.8f, \"pT\": %.6f, \"kkt_T\": %.3e, \"kkt_W\": %.3e, \"wT\": ",
               r_free.J, r_free.pT, r_free.kkt_T, r_free.kkt_W);
        print_json_array(r_free.a, K); printf(", \"wW\": "); print_json_array(r_free.b, K); printf("},\n");
        printf("      \"pure_wild\": {\"c\": %.8f, \"kkt_W\": %.3e, \"wW\": ", r_pw.J, r_pw.kkt_W);
        print_json_array(r_pw.b, K); printf("}\n");
        printf("    }%s\n", (ki + 1 < 3) ? "," : "");

        free(r_dirac.a); free(r_dirac.b); free_shell_problem(&P_dirac);
        free(r_free.a);  free(r_free.b);  free_shell_problem(&P_free);
        free(r_pw.a);    free(r_pw.b);    free_shell_problem(&P_pw);
        free(edges);
    }
    printf("  ],\n");

    /* 2) Sonlu-W Pareto Eğrisi (r_T sabit Unif(H_{r_T}), Wild K=25 halka [0, 1.25], r=1.00 tam kenar, grid=80 = 4*20!) */
    double rTs[9] = {0.0, 0.02, 0.05, 0.10, 0.15, 0.19, 0.25, 0.35, 0.50};
    int Kp = 25; /* K_in = 20, step = 0.05, grid = 80 -> 4 şerit/halka, sıfır aliasing! */
    double edges_p[26];
    for (int i = 0; i <= Kp; i++) edges_p[i] = 0.05 * (double)i;

    printf("  \"finite_rT_pareto\": [\n");
    for (int ri = 0; ri < 9; ri++) {
        double rT = rTs[ri];
        ShellProblem Pp;
        build_shell_problem(&Pp, edges_p, Kp, 80, 1, 0);
        if (rT > 0.0) {
            int grid = 80;
            double aT = 3.0 * rT * rT;
            int q = 0;
            for (int ix = 0; ix < grid; ix++) {
                for (int iy = 0; iy <= ix; iy++) {
                    double kx = (iy < ix) ? (ix + 0.5) / grid : (ix + 2.0 / 3.0) / grid;
                    double ky = (iy < ix) ? (iy + 0.5) / grid : (ix + 1.0 / 3.0) / grid;
                    for (int j = 0; j < Kp; j++) {
                        double ov = hex_overlap(rT, edges_p[j + 1], kx, ky) - hex_overlap(rT, edges_p[j], kx, ky);
                        if (ov < 0.0) ov = 0.0;
                        Pp.M[(size_t)q * Kp + j] = 6.0 * ov / (aT * Pp.areas[j]);
                    }
                    q++;
                }
            }
        }
        OptRes rr = optimize_shell(&Pp, 1, 1500);
        printf("    {\"rT\": %.2f, \"c\": %.8f, \"pT\": %.6f, \"kkt_W\": %.3e, \"wW\": ", rT, rr.J, rr.pT, rr.kkt_W);
        print_json_array(rr.b, Kp); printf("}%s\n", (ri + 1 < 9) ? "," : "");
        free(rr.a); free(rr.b); free_shell_problem(&Pp);
    }
    printf("  ],\n");

    /* 3) Tam 2D Açısal-Serbest D_12-invaryant Euler-Lagrange (L = 12, 18, 22) */
    double c12, p12, k12, cm12, ce12;
    double c18, p18, k18, cm18, ce18;
    double c22, p22, k22, cm22, ce22;
    double cpw18, ppw18, kpw18, cmpw18, cepw18;
    run_full_2d_euler_lagrange(12, 1.0, 0, &c12, &p12, &k12, &cm12, &ce12);
    run_full_2d_euler_lagrange(18, 1.0, 0, &c18, &p18, &k18, &cm18, &ce18);
    run_full_2d_euler_lagrange(22, 1.0, 0, &c22, &p22, &k22, &cm22, &ce22);
    run_full_2d_euler_lagrange(18, 1.0, 1, &cpw18, &ppw18, &kpw18, &cmpw18, &cepw18);
    printf("  \"full_2d_angular_free\": {\n");
    printf("    \"dirac_tame_L12\": {\"c\": %.8f, \"pT\": %.6f, \"kkt_W\": %.3e, \"corner_over_edge_rho\": %.4f},\n", c12, p12, k12, ce12);
    printf("    \"dirac_tame_L18\": {\"c\": %.8f, \"pT\": %.6f, \"kkt_W\": %.3e, \"corner_over_edge_rho\": %.4f},\n", c18, p18, k18, ce18);
    printf("    \"dirac_tame_L22\": {\"c\": %.8f, \"pT\": %.6f, \"kkt_W\": %.3e, \"corner_over_edge_rho\": %.4f},\n", c22, p22, k22, ce22);
    printf("    \"pure_wild_L18\":  {\"c\": %.8f, \"kkt_W\": %.3e, \"origin_core_mass\": %.4f, \"corner_over_edge_rho\": %.4f}\n",
           cpw18, kpw18, cmpw18, cepw18);
    printf("  }\n");
    printf("}\n");
    return 0;
}
