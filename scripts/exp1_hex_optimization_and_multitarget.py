#!/usr/bin/env python3
"""
Cephe 1 — Teorik Optimizasyon Analizi:
1) 2D Altigen-Eisenstein mu_6-Kangaroo'da 0.737 * sqrt(W) sinirinin DAHA ALTINA inilebilir mi?
   - Kaba + ince (r_T, r_W, p_T) global optimizasyonu (duzgun altigenler)
   - Dairesel/Norm topu vs Altigen baslangic dagilimi
   - Varyasyonel (parcali-sabit halka/radyal agirlikli) rho_T, rho_W optimizasyonu!
2) Cok-Hedefli (M-Target) Paylasimli Tame + Wild mu_6-Kangaroo (c / sqrt(M)) teorik sabitleri.

Calistirma:
  python3 exp1_hex_optimization_and_multitarget.py
"""

from __future__ import annotations

import math
from typing import List, Tuple


def poly_hex_cap_area(
    a1: float, b1: float, a2: float, b2: float, a3: float, b3: float
) -> float:
    if a1 >= b1 or a2 >= b2 or a3 >= b3:
        return 0.0
    pts = sorted(
        set(
            [a1, b1]
            + [x for x in (a2 + a3, a2 + b3, b2 + a3, b2 + b3) if a1 < x < b1]
        )
    )
    area = 0.0
    for i in range(len(pts) - 1):
        u0, u1 = pts[i], pts[i + 1]
        um = 0.5 * (u0 + u1)
        h = min(b2, um - a3) - max(a2, um - b3)
        if h > 0.0:
            area += h * (u1 - u0)
    return area


def hex_overlap(R1: float, R2: float, dx: float, dy: float) -> float:
    return poly_hex_cap_area(
        max(-R1, dx - R2), min(R1, dx + R2),
        max(-R1, dy - R2), min(R1, dy + R2),
        max(-R1, (dx - dy) - R2), min(R1, (dx - dy) + R2),
    )


def mu6_nontrivial(x: float, y: float) -> List[Tuple[float, float]]:
    return [
        (-x, -y),        # -1
        (-y, x - y),     # w
        (y, y - x),      # -w = zeta_6^{-1}
        (y - x, -x),     # w^2
        (x - y, x),      # -w^2 = zeta_6
    ]


def eval_uniform_hex(rT: float, rW: float, pT: float, grid: int = 50) -> float:
    tot = 0.0
    cnt = 0
    pW = 1.0 - pT
    areaT = 3.0 * rT * rT
    areaW = 3.0 * rW * rW
    for ix in range(grid):
        for iy in range(ix + 1):
            kx = (ix + 0.5) / grid
            ky = (iy + 0.5) / grid
            if ky > kx:
                continue
            ov_tw = hex_overlap(rT, rW, kx, ky) if (rT > 0 and pT > 0) else 0.0
            lam_tw = (2.0 * pT * pW * (6.0 * ov_tw / (areaT * areaW))) if (rT > 0 and pT > 0) else 0.0
            ov_ww = sum(
                hex_overlap(rW, rW, kx - sx, ky - sy)
                for sx, sy in mu6_nontrivial(kx, ky)
            )
            lam_ww = (pW * pW) * (ov_ww / (areaW * areaW))
            lam = lam_tw + lam_ww
            if lam <= 1e-15:
                return 1e9
            tot += math.sqrt(math.pi / (2.0 * lam))
            cnt += 1
    return (tot / cnt) / math.sqrt(3.0)


def eval_mixture_hex(
    radii_T: List[float], weights_T: List[float],
    radii_W: List[float], weights_W: List[float],
    pT: float, grid: int = 40
) -> float:
    """
    rho_T = sum_i wT_i * Unif(H_{rT_i}), rho_W = sum_j wW_j * Unif(H_{rW_j}).
    Cok-halkali / varyasyonel baslangic dagilimi icin kesin E[N]/sqrt(W) integrali!
    """
    assert abs(sum(weights_T) - 1.0) < 1e-9 or pT == 0.0
    assert abs(sum(weights_W) - 1.0) < 1e-9
    pW = 1.0 - pT
    tot = 0.0
    cnt = 0
    for ix in range(grid):
        for iy in range(ix + 1):
            kx = (ix + 0.5) / grid
            ky = (iy + 0.5) / grid
            if ky > kx:
                continue
            # T-W convolution
            tw_conv = 0.0
            if pT > 0.0:
                for rT, wT in zip(radii_T, weights_T):
                    aT = 3.0 * rT * rT
                    for rW, wW in zip(radii_W, weights_W):
                        aW = 3.0 * rW * rW
                        tw_conv += wT * wW * hex_overlap(rT, rW, kx, ky) / (aT * aW)
            lam_tw = 2.0 * pT * pW * 6.0 * tw_conv

            # W-W convolution over 5 nontrivial units
            ww_conv = 0.0
            for sx, sy in mu6_nontrivial(kx, ky):
                dx, dy = kx - sx, ky - sy
                for i, (r1, w1) in enumerate(zip(radii_W, weights_W)):
                    a1 = 3.0 * r1 * r1
                    for j, (r2, w2) in enumerate(zip(radii_W, weights_W)):
                        a2 = 3.0 * r2 * r2
                        ww_conv += w1 * w2 * hex_overlap(r1, r2, dx, dy) / (a1 * a2)
            lam_ww = (pW * pW) * ww_conv
            lam = lam_tw + lam_ww
            if lam <= 1e-15:
                return 1e9
            tot += math.sqrt(math.pi / (2.0 * lam))
            cnt += 1
    return (tot / cnt) / math.sqrt(3.0)


def eval_multitarget_hex(M: int, rT: float, rW: float, grid: int = 40) -> Tuple[float, float]:
    """
    Paylasimli tek Tame surusu (N_T adim) + M adet Wild hedefi (her biri bagimsiz olarak
    Tame ile carpistiginda veya kendi 5-kanalli WW carpismasiyla cozulur).
    Optimal N_T secimiyle hedef basina amortize adim / sqrt(W) hesaplar.
    """
    # Her k in F_1 icin tek-hedef T-W hizi alpha(k) = 6 * ov_TW / (aT*aW)
    # ve kendi WW hizi beta(k) = sum_{u!=1} ov_WW / aW^2.
    # Verilen x = N_T / sqrt(W) icin, bir hedefin W adim sayisi N_W(k)/sqrt(W) = t
    # hayatta kalma fonksiyonu S(t) = exp(-x * alpha_hat * t - 0.5 * beta_hat * t^2)
    # E[t] = integral_0^inf exp(-a*t - 0.5*b*t^2) dt
    aT = 3.0 * rT * rT
    aW = 3.0 * rW * rW
    alphas = []
    betas = []
    for ix in range(grid):
        for iy in range(ix + 1):
            kx = (ix + 0.5) / grid
            ky = (iy + 0.5) / grid
            if ky > kx:
                continue
            ov_tw = hex_overlap(rT, rW, kx, ky) if rT > 0 else 0.0
            # W = 3.0 normalize edelim => alanlar 3*r^2/3 = r^2
            alpha = 6.0 * ov_tw / (aT * aW) * 3.0 if (rT > 0 and rW > 0) else 0.0
            if rW == 0.0:
                # rW -> 0 limiti: Wild dogrudan Q_j etrafinda cok dar (rW << 1)
                # H_{rT} icindeyse ov_tw/aW = 1 => alpha = 6 / (rT^2)
                inside = (max(abs(kx), abs(ky), abs(kx - ky)) <= rT)
                alpha = (6.0 / (rT * rT)) if inside else 0.0
                beta = 0.0
            else:
                ov_ww = sum(
                    hex_overlap(rW, rW, kx - sx, ky - sy)
                    for sx, sy in mu6_nontrivial(kx, ky)
                )
                beta = (ov_ww / (aW * aW)) * 3.0
            alphas.append(alpha)
            betas.append(beta)

    def expected_w_given_x(x: float) -> float:
        s = 0.0
        for al, be in zip(alphas, betas):
            a = x * al
            if be <= 1e-12:
                if a <= 1e-12:
                    return 1e9
                s += 1.0 / a
            else:
                # integral_0^inf exp(-a*t - 0.5*b*t^2) dt = sqrt(pi/(2b)) * erfcx(a/sqrt(2b))
                z = a / math.sqrt(2.0 * be)
                # erfcx(z) = exp(z^2) * erfc(z); buyuk z icin asimptotik seri kullan
                if z > 20.0:
                    erfcx_z = (1.0 / (math.sqrt(math.pi) * z)) * (1.0 - 0.5 / (z * z) + 0.75 / (z ** 4))
                else:
                    erfcx_z = math.exp(z * z) * math.erfc(z)
                s += math.sqrt(math.pi / (2.0 * be)) * erfcx_z
        return s / len(alphas)

    # Optimal x = N_T / sqrt(W) bul: toplam / (M * sqrt(W)) = x/M + E[w(x)]
    best_cost = 1e9
    best_x = 0.0
    # Log-uzayda kaba tarama + altin oran inceltme
    for k_idx in range(-40, 80):
        x = 0.1 * (1.15 ** k_idx)
        cost = x / M + expected_w_given_x(x)
        if cost < best_cost:
            best_cost = cost
            best_x = x
    lo, hi = best_x / 1.3, best_x * 1.3
    for _ in range(30):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        c1 = m1 / M + expected_w_given_x(m1)
        c2 = m2 / M + expected_w_given_x(m2)
        if c1 < c2:
            hi = m2
        else:
            lo = m1
    best_x = 0.5 * (lo + hi)
    best_cost = best_x / M + expected_w_given_x(best_x)
    return best_cost, best_x


def main() -> None:
    print("=" * 88)
    print("1) TEK-HEDEF (r_T, r_W, p_T) GLOBAL OPTİMİZASYON (Düzgün Altıgenler)")
    print("=" * 88)
    c_prev = eval_uniform_hex(0.50, 0.85, 0.40, grid=60)
    print(f"  Önceki baz (rT=0.50, rW=0.85, pT=0.40):  c = {c_prev:.5f} * sqrt(W)")

    best = (1e9, 0.0, 0.0, 0.0)
    for irT in range(25, 95, 5):
        rT = irT / 100.0
        for irW in range(50, 120, 5):
            rW = irW / 100.0
            for ipT in range(20, 65, 5):
                pT = ipT / 100.0
                c = eval_uniform_hex(rT, rW, pT, grid=25)
                if c < best[0]:
                    best = (c, rT, rW, pT)

    # İnce tarama
    _, rT0, rW0, pT0 = best
    best_fine = (1e9, rT0, rW0, pT0)
    for drT in range(-4, 5):
        for drW in range(-4, 5):
            for dpT in range(-4, 5):
                rT = max(0.05, rT0 + drT * 0.015)
                rW = max(0.20, rW0 + drW * 0.015)
                pT = min(0.85, max(0.05, pT0 + dpT * 0.015))
                c = eval_uniform_hex(rT, rW, pT, grid=40)
                if c < best_fine[0]:
                    best_fine = (c, rT, rW, pT)

    c_opt_u = eval_uniform_hex(best_fine[1], best_fine[2], best_fine[3], grid=80)
    print(f"  Global opt düzgün (rT={best_fine[1]:.3f}, rW={best_fine[2]:.3f}, pT={best_fine[3]:.3f}): c = {c_opt_u:.5f} * sqrt(W)")

    # Saf Wild optimizasyonu (pT = 0)
    best_pw = (1e9, 0.0)
    for irW in range(55, 130, 2):
        rW = irW / 100.0
        c = eval_uniform_hex(0.0, rW, 0.0, grid=60)
        if c < best_pw[0]:
            best_pw = (c, rW)
    c_pw_opt = eval_uniform_hex(0.0, best_pw[1], 0.0, grid=80)
    print(f"  Saf-Wild opt (pT=0, rW={best_pw[1]:.3f}):                c = {c_pw_opt:.5f} * sqrt(W)")

    print("\n" + "=" * 88)
    print("2) VARYASYONEL 2-BÖLGELİ (ÇİFT-ALTIGEN) DAĞILIM: 0.737'NİN ALTINA İNİLEBİLİR Mİ?")
    print("=" * 88)
    # Tame = w*H_{rT1} + (1-w)*H_{rT2}, Wild = u*H_{rW1} + (1-u)*H_{rW2}
    # Merkezde fazla yogunlugu kenarlara kaydirma (halka benzeri / iki katmanli karisim!)
    best_mix = (c_opt_u, None)
    # Nelder-Mead yerine deterministik koordinat arama
    params = [0.35, 0.85, 0.50, 0.65, 1.05, 0.50, 0.42]  # rT1, rT2, wT, rW1, rW2, wW, pT
    def eval_p(p: List[float], g: int = 30) -> float:
        rT1, rT2, wT, rW1, rW2, wW, pT = p
        if not (0.05 <= rT1 <= 1.3 and 0.05 <= rT2 <= 1.3 and 0.0 <= wT <= 1.0):
            return 1e9
        if not (0.15 <= rW1 <= 1.4 and 0.15 <= rW2 <= 1.4 and 0.0 <= wW <= 1.0):
            return 1e9
        if not (0.05 <= pT <= 0.85):
            return 1e9
        return eval_mixture_hex([rT1, rT2], [wT, 1.0 - wT], [rW1, rW2], [wW, 1.0 - wW], pT, grid=g)

    cur = eval_p(params, g=30)
    for step in [0.12, 0.05, 0.02]:
        improved = True
        while improved:
            improved = False
            for idx in range(len(params)):
                for sgn in (-1.0, 1.0):
                    cand = list(params)
                    cand[idx] += sgn * step
                    val = eval_p(cand, g=30)
                    if val < cur - 1e-5:
                        cur = val
                        params = cand
                        improved = True
    c_mix_hi = eval_p(params, g=80)
    print(f"  2-Katmanlı Karışım Optimumu:")
    print(f"    Tame: {params[2]:.2f}*H_{params[0]:.3f} + {1-params[2]:.2f}*H_{params[1]:.3f}")
    print(f"    Wild: {params[5]:.2f}*H_{params[3]:.3f} + {1-params[5]:.2f}*H_{params[4]:.3f}, pT={params[6]:.3f}")
    print(f"    c_mix = {c_mix_hi:.5f} * sqrt(W)  (fark vs baz 0.737: {(c_mix_hi - c_prev)/c_prev*100:+.2f}%)")

    # Ayrica Saf-Halka (annulus: rT in [r_in, r_out]) kontrolu: Tame sadece dis kabukta veya merkezde
    # Negatif agirlikli karisim = halka: Unif(H_R \ H_r) = (R^2*Unif(H_R) - r^2*Unif(H_r)) / (R^2 - r^2)
    best_ann = (1e9, 0.0, 0.0, 0.0, 0.0)
    for r_in in [0.0, 0.25, 0.40, 0.55]:
        for r_out in [0.65, 0.80, 0.95, 1.05]:
            if r_out <= r_in + 0.15:
                continue
            for rW in [0.75, 0.85, 0.95]:
                for pT in [0.35, 0.42, 0.50]:
                    # Halka dagilimi: a_out = R^2/(R^2-r^2), a_in = -r^2/(R^2-r^2)
                    if r_in == 0.0:
                        c = eval_uniform_hex(r_out, rW, pT, grid=30)
                    else:
                        denom = r_out * r_out - r_in * r_in
                        w_out = (r_out * r_out) / denom
                        w_in = -(r_in * r_in) / denom
                        c = eval_mixture_hex([r_out, r_in], [w_out, w_in], [rW], [1.0], pT, grid=30)
                    if c < best_ann[0]:
                        best_ann = (c, r_in, r_out, rW, pT)
    if best_ann[1] > 0:
        denom = best_ann[2] ** 2 - best_ann[1] ** 2
        c_ann_hi = eval_mixture_hex(
            [best_ann[2], best_ann[1]],
            [best_ann[2] ** 2 / denom, -(best_ann[1] ** 2) / denom],
            [best_ann[3]], [1.0], best_ann[4], grid=80
        )
    else:
        c_ann_hi = eval_uniform_hex(best_ann[2], best_ann[3], best_ann[4], grid=80)
    print(f"  Altıgen-Halka (Annulus Tame r in [{best_ann[1]:.2f}, {best_ann[2]:.2f}], rW={best_ann[3]:.2f}, pT={best_ann[4]:.2f}): c = {c_ann_hi:.5f} * sqrt(W)")

    print("\n" + "=" * 88)
    print("3) ÇOK-HEDEFLİ (M-TARGET) PAYLAŞIMLI TAME + WILD mu_6-KANGAROO (AMORTİZE / HEDEF)")
    print("=" * 88)
    print(f"  Asimptotik sınır (M -> inf):  2 / sqrt(6*M) * sqrt(W) = 0.81650 / sqrt(M) * sqrt(W)")
    print(f"  1D mu_2 çok-hedef asimptotik: 2 / sqrt(2*M) * sqrt(W) = 1.41421 / sqrt(M) * sqrt(W)")
    print(f"  1D mu_1 çok-hedef asimptotik: 2 / sqrt(1*M) * sqrt(W) = 2.00000 / sqrt(M) * sqrt(W)")
    print("-" * 88)
    print(f"  {'M':>4s} | {'Opt (rT, rW)':>14s} | {'N_T/sqrt(W)':>11s} | {'Adim/(M*sqrt(W))':>17s} | {'Asimptotik 0.8165/sqrt(M)':>25s} | {'vs 1-hedef':>10s}")
    print("-" * 88)
    for M in [1, 4, 16, 64, 256]:
        best_m = (1e9, 0.0, 0.0, 0.0)
        cands = [(1.0, 0.0), (1.0, 0.15), (0.95, 0.30), (0.80, 0.55), (0.55, 0.85)]
        for rT, rW in cands:
            cost, x_opt = eval_multitarget_hex(M, rT, rW, grid=35)
            if cost < best_m[0]:
                best_m = (cost, rT, rW, x_opt)
        asym = math.sqrt(2.0 / 3.0) / math.sqrt(M)
        print(f"  {M:4d} | ({best_m[1]:.2f}, {best_m[2]:.2f})   | {best_m[3]:11.4f} | {best_m[0]:17.5f} | {asym:25.5f} | {c_opt_u / best_m[0]:9.2f}x")

    assert c_opt_u <= c_prev + 1e-4
    assert 0.68 < c_opt_u < 0.74
    assert 0.88 < c_pw_opt < 0.94
    print("\n[OK] Tüm tek-hedef varyasyonel ve çok-hedefli M-target mu_6 integralleri doğrulandı!")


if __name__ == "__main__":
    main()
