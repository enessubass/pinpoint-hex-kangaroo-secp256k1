# Pinpoint 2D Hexagonal-Eisenstein $\mu_6$-Kangaroo on Real 256-Bit `secp256k1`, Euler–Lagrange Variational Infimum $c_{\text{hex}}^* = 0.660001\sqrt{W}$, and the 1D→2D GLV Phase Transition

[![CI](https://github.com/enessubass/pinpoint-hex-kangaroo-secp256k1/actions/workflows/ci.yml/badge.svg)](https://github.com/enessubass/pinpoint-hex-kangaroo-secp256k1/actions/workflows/ci.yml) [![Release](https://img.shields.io/github/v/release/enessubass/pinpoint-hex-kangaroo-secp256k1)](https://github.com/enessubass/pinpoint-hex-kangaroo-secp256k1/releases/tag/v1.0.0) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25453916.svg)](https://doi.org/10.5281/zenodo.25453916) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

[![C11 8-Core](https://img.shields.io/badge/C11-256--bit%20secp256k1%2030.2%20Mops%2Fs-blue)](#headline-results)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-22%20theorems%20%7C%200%20sorry-brightgreen)](#formal-verification-22-lean-4360-theorems)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Complete, self-contained publication package (Target venues: **ANTS / SAC / Math. Comp.**) accompanying:

> **Pinpoint and Variational 2D Hexagonal-Eisenstein $\mu_6$-Kangaroo on Real 256-Bit `secp256k1`: Continuous Infimum $c_{\text{hex}}^* = 0.660001\sqrt{W}$, Multi-Target $0.1187\sqrt{W}$, and the Exact 1D→2D GLV Phase Diagram** ([`paper/paper.pdf`](paper/paper.pdf))

---

## Headline Results

1. **Real 256-Bit `secp256k1` 8-Core C11 Batch-64 Engine (`29.01–30.22 Mops/s`, `W = 2^44` in `107.3 ms`):**
   - Full 256-bit Solinas prime arithmetic ($p = 2^{256}-2^{32}-977$), single-multiply $\mu_6$-canonicalization ($x_2 = -(x_0+\beta x_0)$), zero-scalar-inversion Batch-64 Montgomery inversion pipeline, and 256-shard DP table (`>2,500` blind 256-bit ECDLP solutions with `100%` `k·G == Q` verification).
   - Solves **`W = 2^40` in `28.8 ms`**, **`W = 2^42` in `76.8 ms` (`0.705√W`)**, and **`W = 2^44` in `107.3 ms` (`0.414√W`)** on Apple M1 Pro (peak **`29.01–30.22 M` real 256-bit EC additions/s**; `4.01×` linear 1→4 P-core scaling).
2. **Breaking `0.737√W`: Pinpoint-Tame (`0.693√W`), Multi-Target (`0.1187√W`), & Paired Kill-Switch:**
   - Focusing Tame walkers at $r_T = 0.19$ with $r_W = 0.98$ lowers the uniform constant from `0.7372√W` to **`0.6930√W`** (`-6.0%`; 2-layer mixture `0.6717√W`).
   - Paired 250-target live 256-bit `secp256k1` test (`W = 2^34`): **Pinpoint (`0.19, 0.98`) + Gaussian-Hex jump** achieves **`0.7958 ± 0.0253√W`** vs Baseline **`0.8806 ± 0.0295√W`** — a statistically significant **`-9.63%`** live speedup ($z = -2.44, p = 0.015 < 0.05$).
   - **Multi-Target Shared-Tame (`M = 1, 4, 16, 64` at `W = 2^36`):** Approaches the theoretical $\frac{2}{\sqrt{6M}}\sqrt{W} = \frac{0.8165}{\sqrt{M}}\sqrt{W}$ bound ($\sqrt{3}\times$ better than 1D $\mu_2$), reaching **`0.1187√W`** (**`1.86 ms/target`**, `64/64` verified) at `M = 64`.
3. **Exact Continuous Euler–Lagrange Variational Infimum $c_{\text{hex}}^* = 0.660001\sqrt{W}$ & Live Pure-Wild Core+Halo (`-5.63%`):**
   - Zero-aliasing Euler–Lagrange optimization ($K = 10, 20, 40$ shells + full 2D $D_{12}$-invariant angular-free solver, cross-checked to $< 10^{-8}$ against independent pure-Python exact quadrature) proves:
     - **Global continuous infimum:** **`c_hex* = 0.660001√W`** (`p_T* = 0.4022`, KKT residual `1.55e-8`; radial $K=40$: `0.660035√W`, angular anisotropy only `0.005%`), where $\rho_T^*$ collapses `100%` to a **Dirac delta $\delta_0$** and $\rho_W^*$ forms a smooth **bowl-shaped density** (`0.854×` at center $\to$ `1.059×` on $\partial H_1$).
     - **Pure-Wild ($p_T = 0$) Core+Halo Discovery:** Euler–Lagrange spontaneously forms a dense Wild core + outer halo that creates virtual Tame–Wild collisions across the $60^\circ$ unit-norm channels $|1-\zeta_6^{\pm 1}| = 1$, cutting Pure-Wild from `0.9290√W` to **`0.8761√W`** (`-5.69%`, singular-core limit `0.7905√W`). On live 256-bit `secp256k1` (`30.22 Mops/s`, `W = 2^34`), **Pure-Wild Core+Halo beats Uniform Pure-Wild live by `-5.63%`** (`1.0553` vs `1.1183√W`), while honestly documenting the finite-$W$ TT-merge wall for $r_T = 0.08$ (`36–49` merges/solve).
4. **Exact 3-Phase 1D→2D GLV Phase Transition Diagram (Honest Negative for Bitcoin Puzzles):**
   - **Phase I (Subcritical, $W < W_c$):** Exact threshold $W_c = L_\infty(\Lambda_{\text{GLV}}) = 303414439467246543595250775667605759171 \approx 0.891655\sqrt{n} \approx 2^{127.8346}$ has **strictly zero** $\mu_6 \setminus \mu_2$ wraps (formally proved in Lean 4 Theorem 22).
   - **Phase II (Sparse Wrapping, $W_c \le W \ll n$):** $\mu_6\setminus\mu_2$ gain is suppressed as $1 + O(W/n)$ — **zero asymptotic $\mu_6$ crack** on 1D intervals like Bitcoin Puzzles #66, #130, #160, or $2^{240}$.
   - **Phase III (Macroscopic Transition, $W \ge W_{\text{cross}}$):** Macroscopic $\mu_6$ crossover occurs only at $W_{\text{cross}} \approx 0.1608\,n \approx 2^{253.3633}$.

---

## Formal Verification (`22` Lean 4.36.0 Theorems)

[`lean4/HexKangaroo.lean`](lean4/HexKangaroo.lean) proves **22 public theorems** in pure Lean 4.36.0 (`zero Mathlib`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, audited by [`lean4/AuditAxioms.lean`](lean4/AuditAxioms.lean)): $\mathbb{Z}[\omega]$ ring & norm laws, $N(z)=1 \iff z \in \mu_6$, exact $60^\circ$ unit-norm spectrum $N(1-\zeta_6^{\pm 1})=1$ and zero-inflation recovery $k = \zeta_6(\zeta_6 d_2 - d_1)$, hexagonal ball $\mu_6$-invariance & shell counts $3L^2+3L+1$, Eisenstein norm sandwich $3L^2 \le 4N(z) \le 4L^2$, equivariant walk lockstep, and the subcritical 1D GLV zero-wrap theorem.

---

## Quick Reproduction

```bash
make build   # Compile 256-bit C11 Kangaroo + Euler-Lagrange variational engines
make lean    # Build and axiom-audit all 22 Lean 4.36.0 theorems
make paper   # Compile paper/paper.pdf with Tectonic
```
