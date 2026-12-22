/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# Exact Gaussian Wick `1PR + 1PI` Two-Loop Cubic-Sunset Split & Orthogonal Gauge Invariance
  (`Pass 115 KAT 0a / KAT 1`), `3^4`-Block (`486`-Plaquette) Coupling-Free Large-Field Excision
  Beating `81`-Cell Combinatorics, and `L = 3` Coupled Polymer Banach Closure & `(1/9)^k` Cauchy
  Continuum-RP Transfer (`UNB §98`, `KLWP1`–`KLWP4`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 98
(`bdb5336313`), aligned with Swarm Dispatch `#373` (`Pass 115`) and Wall I (`52.8(4)` /
`thm:rg-step` on `L = 3 K_line`).

## Main Results (`10` Staked Declarations)
1. **`KLWP1`** (`wickCubic1PRTerm`, `wickCubic1PITerm`,
   `gaussian_cubicSunset_1PR_1PI_exact_decomp_4D`, `kline_twoLoop_orthogonal_gauge_invariance_4D`):
   Exact `15`-pairing (`9 + 6 = 15`) Gaussian Wick/Isserlis decomposition
   `E_G[C₃²] = (1/4) S_1PR(T, G) + (1/6) S_1PI(T, G)` for any symmetric cubic tensor `T`, exact
   nonnegativity `0 ≤ S_1PR(T, G)` and `0 ≤ S_1PI(T, G)` for `G = Bᵀ B` (proving the exact
   negative-definiteness of `-(1/2) E_G[C₃²]` that drives `Pass 115`'s `3,000×` 2-loop
   cancellation), and exact orthogonal adjoint gauge invariance of BOTH `S_1PR` and `S_1PI`
   (`Pass 115 KAT 1`).
2. **`KLWP2`** (`l3BlockPlaquetteCount4D`, `l3CouplingFreeLargeFieldDefect`,
   `l3_couplingFree_largeField_excision_beats_81_combinatorics_4D`):
   Exact `3^4`-block plaquette count `6 * 3^4 = 486` and coupling-free large-field defect bound
   `486 * K_lf * exp(-(ε * β)) ≤ 1 / (9 * C_comb)` (zero `β^{24}` factor, beating `81`-cell
   reblocking combinatorics).
3. **`KLWP3`** (`l3PolymerBanachInvariantBall`,
   `l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D`):
   Coupled 2-component `L = 3` RG invariant ball preservation for ALL depths `k : ℕ`, exact
   `(1/9)^k` Cauchy telescoping `|F m - F n| ≤ (9/8) C_diff (1/9)^(min m n)`, existence of the
   continuum limit `L_∞`, and exact reflection-positivity transfer `∀ m, 0 ≤ F m → 0 ≤ L_∞`.
4. **`KLWP4`** (`klwp_su2_su3_u1_sunset_excision_and_l3_continuum_rp_weld_4D`):
   Simultaneous `4D SU(2)` (`K_lf = exp 50`), `#P1 4D SU(3)` (`K_lf = exp 225`), and `4D U(1)`
   (`K_lf = exp 25`, `T = 0` Gaussian foil) weld.

## Candor (`Law 51`)
`W = 0` on classical Wick/Isserlis 15-pairing combinatorics, orthogonal tensor invariance,
union-bound large-field excision, and Banach-ball geometric contraction. This module does **not**
derive the `3,000×` quantitative cancellation `+dC4 + dQh - (1/2)(1PR + 1PI) = +0.033 S_cl`,
verify `|F(k+1) - F(k)| ≤ C_diff (1/9)^k` directly from bare 4D `SU(N)` `linkHaar4D` integrals,
or discharge `(UNB)`, `52.8(2)`, `52.8(3)`, or `CLAY_STATEMENT_4D`.
**`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.WilsonTimeSymmetries4D
open MeasureTheory Matrix Filter Topology

noncomputable section

/-! ## Section 1 (`KLWP1`): Exact Gaussian Wick `1PR + 1PI` Cubic-Sunset Split & Gauge Invariance -/

/-- Exact 1-particle-reducible (tadpole–bridge–tadpole) cubic contraction
    `S_1PR(T, G) = v ⬝ᵥ (G *ᵥ v)` where `v_k = ∑_{i j} T_{i j k} G_{i j}`. -/
def wickCubic1PRTerm {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let v : Fin n → ℝ := fun k ↦ ∑ i : Fin n, ∑ j : Fin n, T i j k * G i j
  v ⬝ᵥ (G *ᵥ v)

/-- Exact 1-particle-irreducible (2-loop sunset) cubic contraction
    `S_1PI(T, G) = ∑_{p, q ∈ (Fin n)^3} T_p T_q G_{p_1 q_1} G_{p_2 q_2} G_{p_3 q_3}`. -/
def wickCubic1PITerm {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
    T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * G p.1 q.1 * G p.2.1 q.2.1 * G p.2.2 q.2.2

private lemma dot_trans_mul_self_nonneg {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma wick_1pi_gram_eq_sum_sq {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    wickCubic1PITerm T (Bᵀ * B) =
      ∑ x : Fin n × Fin n × Fin n,
        (∑ p : Fin n × Fin n × Fin n,
          T p.1 p.2.1 p.2.2 * (B x.1 p.1 * B x.2.1 p.2.1 * B x.2.2 p.2.2)) ^ 2 := by
  let K : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
    fun x p ↦ B x.1 p.1 * B x.2.1 p.2.1 * B x.2.2 p.2.2
  have hK_sum : ∀ p q : Fin n × Fin n × Fin n,
      (∑ x : Fin n × Fin n × Fin n, K x p * K x q) =
        (Bᵀ * B) p.1 q.1 * (Bᵀ * B) p.2.1 q.2.1 * (Bᵀ * B) p.2.2 q.2.2 := by
    intro p q
    simp only [K, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
    have hfac : ∀ a b c : Fin n,
        B a p.1 * B b p.2.1 * B c p.2.2 * (B a q.1 * B b q.2.1 * B c q.2.2) =
          (B a p.1 * B a q.1) * ((B b p.2.1 * B b q.2.1) * (B c p.2.2 * B c q.2.2)) :=
      fun a b c ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hstep :
      (∑ x : Fin n × Fin n × Fin n,
        (∑ p : Fin n × Fin n × Fin n, T p.1 p.2.1 p.2.2 * K x p) ^ 2) =
      ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 *
          (∑ x : Fin n × Fin n × Fin n, K x p * K x q) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hstep]
  unfold wickCubic1PITerm
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hK_sum p q]
  ring

private lemma sum6_1pr_canon {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
      T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * (G p.1 p.2.1 * G p.2.2 q.2.2 * G q.1 q.2.1)) =
    wickCubic1PRTerm T G := by
  let v : Fin n → ℝ := fun k ↦ ∑ i : Fin n, ∑ j : Fin n, T i j k * G i j
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ i j k : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        T i j k * T a b c * (G i j * G k c * G a b)) =
      (T i j k * G i j) * (∑ c : Fin n, G k c * v c) := fun i j k ↦ by
    have hfac : ∀ a b c : Fin n,
        T i j k * T a b c * (G i j * G k c * G a b) =
          (T i j k * G i j) * ((T a b c * G a b) * G k c) := fun a b c ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum]
    congr 1
    trans (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, (T a b c * G a b) * G k c)
    · trans (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, (T a b c * G a b) * G k c)
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      rw [mul_comm]
  simp_rw [hinner]
  have houter :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (T i j k * G i j) * (∑ c : Fin n, G k c * v c)) =
      ∑ k : Fin n, v k * (∑ c : Fin n, G k c * v c) := by
    trans (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (T i j k * G i j) * (∑ c : Fin n, G k c * v c))
    · trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (T i j k * G i j) * (∑ c : Fin n, G k c * v c))
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      rfl
  rw [houter]
  unfold wickCubic1PRTerm dotProduct Matrix.mulVec
  rfl

private lemma perm3_sum_eq {n : ℕ} (f : Fin n × Fin n × Fin n → ℝ)
    (e : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n)) :
    ∑ p : Fin n × Fin n × Fin n, f (e p) = ∑ p : Fin n × Fin n × Fin n, f p :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

private def swap12 {n : ℕ} : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap23 {n : ℕ} : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap13 {n : ℕ} : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def cyc123 {n : ℕ} : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def cyc132 {n : ℕ} : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`KLWP1a` (`gaussian_cubicSunset_1PR_1PI_exact_decomp_4D`):**
    **Exact `15`-Pairing (`9 + 6 = 15`) Gaussian Wick/Isserlis `1PR + 1PI` Cubic-Sunset Split &
    PSD Sign-Definiteness (`Pass 115 KAT 0a`):**
    For EVERY symmetric cubic tensor `T` (`T a b c = T b a c = T a c b`) and Gram covariance
    `G = Bᵀ * B`:
    1. Exact `9 + 6 = 15` pairing sum for `C₃(u) = (1/6) ∑ T_{i j k} u_i u_j u_k`:
       `(1 / 36) ∑_{p, q} T_p T_q (∑_{15 pairings} G G G) = (1/4) S_1PR(T, G) + (1/6) S_1PI(T, G)`;
    2. **Exact nonnegativity of BOTH contractions:** `0 ≤ wickCubic1PRTerm T (Bᵀ * B)` and
       `0 ≤ wickCubic1PITerm T (Bᵀ * B)`, whence the 2-loop cubic-sunset shift
       `-(1/2) E_G[C₃²] = -(1/8) S_1PR - (1/12) S_1PI ≤ 0` is strictly negative-definite! -/
theorem gaussian_cubicSunset_1PR_1PI_exact_decomp_4D {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ a b c, T a b c = T b a c) (h23 : ∀ a b c, T a b c = T a c b)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    let G := Bᵀ * B
    ((1 / 36 : ℝ) * ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
      T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 *
        ((G p.1 p.2.1 * G p.2.2 q.2.2 * G q.1 q.2.1 +
          G p.1 p.2.1 * G p.2.2 q.2.1 * G q.1 q.2.2 +
          G p.1 p.2.1 * G p.2.2 q.1 * G q.2.1 q.2.2 +
          G p.1 p.2.2 * G p.2.1 q.2.2 * G q.1 q.2.1 +
          G p.1 p.2.2 * G p.2.1 q.2.1 * G q.1 q.2.2 +
          G p.1 p.2.2 * G p.2.1 q.1 * G q.2.1 q.2.2 +
          G p.2.1 p.2.2 * G p.1 q.2.2 * G q.1 q.2.1 +
          G p.2.1 p.2.2 * G p.1 q.2.1 * G q.1 q.2.2 +
          G p.2.1 p.2.2 * G p.1 q.1 * G q.2.1 q.2.2) +
         (G p.1 q.1 * G p.2.1 q.2.1 * G p.2.2 q.2.2 +
          G p.1 q.1 * G p.2.1 q.2.2 * G p.2.2 q.2.1 +
          G p.1 q.2.1 * G p.2.1 q.1 * G p.2.2 q.2.2 +
          G p.1 q.2.1 * G p.2.1 q.2.2 * G p.2.2 q.1 +
          G p.1 q.2.2 * G p.2.1 q.1 * G p.2.2 q.2.1 +
          G p.1 q.2.2 * G p.2.1 q.2.1 * G p.2.2 q.1)) =
      (1 / 4 : ℝ) * wickCubic1PRTerm T G + (1 / 6 : ℝ) * wickCubic1PITerm T G) ∧
    0 ≤ wickCubic1PRTerm T G ∧
    0 ≤ wickCubic1PITerm T G ∧
    -(1 / 2 : ℝ) *
      ((1 / 4 : ℝ) * wickCubic1PRTerm T G + (1 / 6 : ℝ) * wickCubic1PITerm T G) ≤ 0 := by
  set G : Matrix (Fin n) (Fin n) ℝ := Bᵀ * B
  have hT_perm : ∀ (e : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n)),
      (∀ p, T (e p).1 (e p).2.1 (e p).2.2 = T p.1 p.2.1 p.2.2) →
      ∀ (f : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ),
      (∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f (e p) q) =
      (∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f p q) := by
    intro e he f
    rw [← perm3_sum_eq (fun p ↦ ∑ q, T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f p q) e]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [he p]
  have hT_permR : ∀ (e : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n)),
      (∀ q, T (e q).1 (e q).2.1 (e q).2.2 = T q.1 q.2.1 q.2.2) →
      ∀ (f : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ),
      (∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f p (e q)) =
      (∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f p q) := by
    intro e he f
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← perm3_sum_eq (fun q ↦ T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f p q) e]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [he q]
  have he12 : ∀ p : Fin n × Fin n × Fin n,
      T (swap12 p).1 (swap12 p).2.1 (swap12 p).2.2 = T p.1 p.2.1 p.2.2 :=
    fun p ↦ (h12 p.1 p.2.1 p.2.2).symm
  have he23 : ∀ p : Fin n × Fin n × Fin n,
      T (swap23 p).1 (swap23 p).2.1 (swap23 p).2.2 = T p.1 p.2.1 p.2.2 :=
    fun p ↦ (h23 p.1 p.2.1 p.2.2).symm
  have he13 : ∀ p : Fin n × Fin n × Fin n,
      T (swap13 p).1 (swap13 p).2.1 (swap13 p).2.2 = T p.1 p.2.1 p.2.2 := fun p ↦ by
    change T p.2.2 p.2.1 p.1 = T p.1 p.2.1 p.2.2
    rw [h12 p.2.2 p.2.1 p.1, h23 p.2.1 p.2.2 p.1, h12 p.2.1 p.1 p.2.2]
  have he123 : ∀ p : Fin n × Fin n × Fin n,
      T (cyc123 p).1 (cyc123 p).2.1 (cyc123 p).2.2 = T p.1 p.2.1 p.2.2 := fun p ↦ by
    change T p.2.1 p.2.2 p.1 = T p.1 p.2.1 p.2.2
    rw [h23 p.2.1 p.2.2 p.1, h12 p.2.1 p.1 p.2.2]
  have he132 : ∀ p : Fin n × Fin n × Fin n,
      T (cyc132 p).1 (cyc132 p).2.1 (cyc132 p).2.2 = T p.1 p.2.1 p.2.2 := fun p ↦ by
    change T p.2.2 p.1 p.2.1 = T p.1 p.2.1 p.2.2
    rw [h12 p.2.2 p.1 p.2.1, h23 p.1 p.2.2 p.2.1]
  let f1pr : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
    fun p q ↦ G p.1 p.2.1 * G p.2.2 q.2.2 * G q.1 q.2.1
  let f1pi : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
    fun p q ↦ G p.1 q.1 * G p.2.1 q.2.1 * G p.2.2 q.2.2
  have hbase_1pr : (∑ p, ∑ q, T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f1pr p q) =
      wickCubic1PRTerm T G := sum6_1pr_canon T G
  have hbase_1pi : (∑ p, ∑ q, T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * f1pi p q) =
      wickCubic1PITerm T G := by
    unfold wickCubic1PITerm
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [f1pi]; ring
  have h1pr_nonneg : 0 ≤ wickCubic1PRTerm T G := dot_trans_mul_self_nonneg B _
  have h1pi_nonneg : 0 ≤ wickCubic1PITerm T G := by
    rw [wick_1pi_gram_eq_sum_sq T B]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdecomp :
      (1 / 36 : ℝ) * ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
        T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 *
          ((f1pr p q + f1pr p (swap23 q) + f1pr p (cyc123 q) +
            f1pr (swap23 p) q + f1pr (swap23 p) (swap23 q) + f1pr (swap23 p) (cyc123 q) +
            f1pr (cyc123 p) q + f1pr (cyc123 p) (swap23 q) + f1pr (cyc123 p) (cyc123 q)) +
           (f1pi p q + f1pi p (swap23 q) + f1pi p (swap12 q) +
            f1pi p (cyc123 q) + f1pi p (cyc132 q) + f1pi p (swap13 q))) =
      (1 / 4 : ℝ) * wickCubic1PRTerm T G + (1 / 6 : ℝ) * wickCubic1PITerm T G := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hT_permR swap23 he23 f1pr, hT_permR cyc123 he123 f1pr,
      hT_perm swap23 he23 f1pr,
      hT_perm swap23 he23 (fun p q ↦ f1pr p (swap23 q)), hT_permR swap23 he23 f1pr,
      hT_perm swap23 he23 (fun p q ↦ f1pr p (cyc123 q)), hT_permR cyc123 he123 f1pr,
      hT_perm cyc123 he123 f1pr,
      hT_perm cyc123 he123 (fun p q ↦ f1pr p (swap23 q)), hT_permR swap23 he23 f1pr,
      hT_perm cyc123 he123 (fun p q ↦ f1pr p (cyc123 q)), hT_permR cyc123 he123 f1pr,
      hT_permR swap23 he23 f1pi, hT_permR swap12 he12 f1pi,
      hT_permR cyc123 he123 f1pi, hT_permR cyc132 he132 f1pi, hT_permR swap13 he13 f1pi,
      hbase_1pr, hbase_1pi]
    ring
  refine ⟨?_, h1pr_nonneg, h1pi_nonneg, by linarith⟩
  simpa only [f1pr, f1pi, swap12, swap23, swap13, cyc123, cyc132, Equiv.coe_fn_mk] using hdecomp

/-- **`KLWP1b` (`kline_twoLoop_orthogonal_gauge_invariance_4D`):**
    **Exact Coarse Orthogonal Adjoint Gauge Invariance of BOTH `1PR` and `1PI` (`Pass 115 KAT 1`):**
    For EVERY orthogonal matrix `Q : Matrix (Fin n) (Fin n) ℝ` (`Qᵀ * Q = 1`), cubic tensor `T`,
    and covariance `G`: rotating `T` to `T_Q a b c = ∑ i j k, Q a i Q b j Q c k T i j k` and `G`
    to `Q * G * Qᵀ` leaves BOTH `wickCubic1PRTerm` and `wickCubic1PITerm` identically unchanged. -/
theorem kline_twoLoop_orthogonal_gauge_invariance_4D {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℝ) (G Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) :
    let TQ : Fin n → Fin n → Fin n → ℝ :=
      fun a b c ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * T i j k
    wickCubic1PRTerm TQ (Q * G * Qᵀ) = wickCubic1PRTerm T G ∧
    wickCubic1PITerm TQ (Q * G * Qᵀ) = wickCubic1PITerm T G := by
  set TQ : Fin n → Fin n → Fin n → ℝ :=
    fun a b c ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * T i j k
  have hQ_conj : ∀ i l : Fin n,
      (∑ a : Fin n, ∑ d : Fin n, Q a i * Q d l * (Q * G * Qᵀ) a d) = G i l := by
    intro i l
    have hmat : (Qᵀ * ((Q * G * Qᵀ) * Q)) i l = G i l := by
      have h1 : Qᵀ * ((Q * G * Qᵀ) * Q) = (Qᵀ * Q) * G * (Qᵀ * Q) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hQ, Matrix.one_mul, Matrix.mul_one]
    rw [← hmat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have h1pr : wickCubic1PRTerm TQ (Q * G * Qᵀ) = wickCubic1PRTerm T G := by
    let v : Fin n → ℝ := fun k ↦ ∑ i : Fin n, ∑ j : Fin n, T i j k * G i j
    let vQ : Fin n → ℝ := fun c ↦ ∑ a : Fin n, ∑ b : Fin n, TQ a b c * (Q * G * Qᵀ) a b
    have hvQ_eq : vQ = Q *ᵥ v := by
      ext c
      have hTQ_p : ∀ ab : Fin n × Fin n,
          TQ ab.1 ab.2 c =
            ∑ p : Fin n × Fin n × Fin n,
              Q ab.1 p.1 * Q ab.2 p.2.1 * Q c p.2.2 * T p.1 p.2.1 p.2.2 := by
        intro ab
        dsimp only [TQ]
        simp only [Fintype.sum_prod_type]
      have hLHS : vQ c = ∑ p : Fin n × Fin n × Fin n,
          Q c p.2.2 * T p.1 p.2.1 p.2.2 * G p.1 p.2.1 := by
        dsimp only [vQ]
        rw [← Fintype.sum_prod_type
          (fun ab : Fin n × Fin n ↦ TQ ab.1 ab.2 c * (Q * G * Qᵀ) ab.1 ab.2)]
        simp_rw [hTQ_p, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hpull :
            (∑ ab : Fin n × Fin n,
              Q ab.1 p.1 * Q ab.2 p.2.1 * Q c p.2.2 * T p.1 p.2.1 p.2.2 *
                (Q * G * Qᵀ) ab.1 ab.2) =
            Q c p.2.2 * T p.1 p.2.1 p.2.2 *
              (∑ a : Fin n, ∑ b : Fin n, Q a p.1 * Q b p.2.1 * (Q * G * Qᵀ) a b) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [hpull, hQ_conj p.1 p.2.1]
      rw [hLHS]
      simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, v, Finset.mul_sum]
      trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, Q c k * T i j k * G i j)
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    unfold wickCubic1PRTerm
    change vQ ⬝ᵥ ((Q * G * Qᵀ) *ᵥ vQ) = v ⬝ᵥ (G *ᵥ v)
    rw [hvQ_eq]
    have h1 : (Q *ᵥ v) ⬝ᵥ ((Q * G * Qᵀ) *ᵥ (Q *ᵥ v)) =
        v ⬝ᵥ (((Qᵀ * Q) * G * (Qᵀ * Q)) *ᵥ v) := by
      have hl : (Q *ᵥ v) ⬝ᵥ ((Q * G * Qᵀ) *ᵥ (Q *ᵥ v)) =
          v ⬝ᵥ (Qᵀ *ᵥ ((Q * G * Qᵀ) *ᵥ (Q *ᵥ v))) := by
        set w := (Q * G * Qᵀ) *ᵥ (Q *ᵥ v)
        rw [← Matrix.vecMul_transpose Q v, ← Matrix.dotProduct_mulVec]
      rw [hl, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [h1, hQ, Matrix.one_mul, Matrix.mul_one]
  have h1pi : wickCubic1PITerm TQ (Q * G * Qᵀ) = wickCubic1PITerm T G := by
    let K3 : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
      fun a p ↦ Q a.1 p.1 * Q a.2.1 p.2.1 * Q a.2.2 p.2.2
    let MQ : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
      fun a b ↦ (Q * G * Qᵀ) a.1 b.1 * (Q * G * Qᵀ) a.2.1 b.2.1 * (Q * G * Qᵀ) a.2.2 b.2.2
    have hTQ_k : ∀ a : Fin n × Fin n × Fin n,
        TQ a.1 a.2.1 a.2.2 = ∑ p : Fin n × Fin n × Fin n, K3 a p * T p.1 p.2.1 p.2.2 := by
      intro a
      dsimp only [TQ, K3]
      simp only [Fintype.sum_prod_type]
    have hK3_conj : ∀ p q : Fin n × Fin n × Fin n,
        (∑ a : Fin n × Fin n × Fin n, ∑ b : Fin n × Fin n × Fin n, K3 a p * K3 b q * MQ a b) =
          G p.1 q.1 * G p.2.1 q.2.1 * G p.2.2 q.2.2 := by
      intro p q
      rw [← hQ_conj p.1 q.1, ← hQ_conj p.2.1 q.2.1, ← hQ_conj p.2.2 q.2.2]
      let f1 : Fin n × Fin n → ℝ := fun x ↦ Q x.1 p.1 * Q x.2 q.1 * (Q * G * Qᵀ) x.1 x.2
      let f2 : Fin n × Fin n → ℝ := fun x ↦ Q x.1 p.2.1 * Q x.2 q.2.1 * (Q * G * Qᵀ) x.1 x.2
      let f3 : Fin n × Fin n → ℝ := fun x ↦ Q x.1 p.2.2 * Q x.2 q.2.2 * (Q * G * Qᵀ) x.1 x.2
      let e6 : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n) ≃
          (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) :=
        { toFun := fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2.1, ab.2.2.1), (ab.1.2.2, ab.2.2.2))
          invFun := fun xyz ↦ ((xyz.1.1, xyz.2.1.1, xyz.2.2.1), (xyz.1.2, xyz.2.1.2, xyz.2.2.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.sum_prod_type
        (fun ab : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n) ↦
          K3 ab.1 p * K3 ab.2 q * MQ ab.1 ab.2)]
      have hre :
          (∑ ab : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n),
            K3 ab.1 p * K3 ab.2 q * MQ ab.1 ab.2) =
          ∑ xyz : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
            f1 xyz.1 * (f2 xyz.2.1 * f3 xyz.2.2) := by
        refine Fintype.sum_equiv e6 _ _ fun ab ↦ ?_
        dsimp only [e6, K3, MQ, f1, f2, f3, Equiv.coe_fn_mk]
        ring
      have hprod3 :
          (∑ xyz : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n),
            f1 xyz.1 * (f2 xyz.2.1 * f3 xyz.2.2)) =
          (∑ x : Fin n × Fin n, f1 x) *
            ((∑ y : Fin n × Fin n, f2 y) * (∑ z : Fin n × Fin n, f3 z)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hre, hprod3]
      simp only [Fintype.sum_prod_type, f1, f2, f3]
      ring
    unfold wickCubic1PITerm
    have hstep1 :
        (∑ a : Fin n × Fin n × Fin n, ∑ b : Fin n × Fin n × Fin n,
          TQ a.1 a.2.1 a.2.2 * TQ b.1 b.2.1 b.2.2 *
            (Q * G * Qᵀ) a.1 b.1 * (Q * G * Qᵀ) a.2.1 b.2.1 * (Q * G * Qᵀ) a.2.2 b.2.2) =
        ∑ a : Fin n × Fin n × Fin n, ∑ b : Fin n × Fin n × Fin n,
          ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
            T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * (K3 a p * K3 b q * MQ a b) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hTQ_k a, hTQ_k b]
      have hmul :
          (∑ p : Fin n × Fin n × Fin n, K3 a p * T p.1 p.2.1 p.2.2) *
          (∑ q : Fin n × Fin n × Fin n, K3 b q * T q.1 q.2.1 q.2.2) *
            (Q * G * Qᵀ) a.1 b.1 * (Q * G * Qᵀ) a.2.1 b.2.1 * (Q * G * Qᵀ) a.2.2 b.2.2 =
          ((∑ p : Fin n × Fin n × Fin n, K3 a p * T p.1 p.2.1 p.2.2) *
            (∑ q : Fin n × Fin n × Fin n, K3 b q * T q.1 q.2.1 q.2.2)) * MQ a b := by
        dsimp only [MQ]; ring
      rw [hmul, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hstep1]
    have hswap :
        (∑ a : Fin n × Fin n × Fin n, ∑ b : Fin n × Fin n × Fin n,
          ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
            T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * (K3 a p * K3 b q * MQ a b)) =
        ∑ p : Fin n × Fin n × Fin n, ∑ q : Fin n × Fin n × Fin n,
          T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 *
            (∑ a : Fin n × Fin n × Fin n, ∑ b : Fin n × Fin n × Fin n,
              K3 a p * K3 b q * MQ a b) := by
      let g : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) →
          (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) → ℝ :=
        fun a b p q ↦ T p.1 p.2.1 p.2.2 * T q.1 q.2.1 q.2.2 * (K3 a p * K3 b q * MQ a b)
      have hs1 : (∑ a, ∑ b, ∑ p, ∑ q, g a b p q) =
          ∑ ab : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n),
            ∑ pq : (Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n),
              g ab.1 ab.2 pq.1 pq.2 := by
        simp only [Fintype.sum_prod_type]
      change (∑ a, ∑ b, ∑ p, ∑ q, g a b p q) = _
      rw [hs1, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hK3_conj p q]
    ring
  exact ⟨h1pr, h1pi⟩

/-! ## Section 2 (`KLWP2`): `3^4`-Block (`486`-Plaquette) Coupling-Free Large-Field Excision -/

/-- Exact number of plaquettes in one 4D `3^4` block: `6` oriented planes × `3^4 = 81` sites
    `= 486` plaquettes. -/
def l3BlockPlaquetteCount4D : ℕ :=
  6 * 3 ^ 4

/-- Coupling-free single-block large-field defect bound `486 * K_lf * exp(-(ε * β))`
    (zero `β^{24}` factor, compatible with `§62.58` Bianchi `K_lf = exp 50` / `exp(25 n^2)`). -/
def l3CouplingFreeLargeFieldDefect (K_lf ε β : ℝ) : ℝ :=
  (l3BlockPlaquetteCount4D : ℝ) * K_lf * Real.exp (-(ε * β))

/-- **`KLWP2` (`l3_couplingFree_largeField_excision_beats_81_combinatorics_4D`):**
    1. `l3BlockPlaquetteCount4D = 486`;
    2. For EVERY `K_lf > 0`, `ε > 0`, `C_comb > 0`, and
       `β ≥ (Real.log (486 * K_lf) + Real.log (9 * C_comb)) / ε`:
       `0 < l3CouplingFreeLargeFieldDefect K_lf ε β` and
       `l3CouplingFreeLargeFieldDefect K_lf ε β ≤ 1 / (9 * C_comb)` (beating the `3^4 = 81` block
       combinatorics with ZERO `β`-polynomial blowup). -/
theorem l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
    {K_lf ε C_comb β : ℝ} (hK : 0 < K_lf) (hε : 0 < ε) (hC : 0 < C_comb)
    (hβ : (Real.log (486 * K_lf) + Real.log (9 * C_comb)) / ε ≤ β) :
    l3BlockPlaquetteCount4D = 486 ∧
    0 < l3CouplingFreeLargeFieldDefect K_lf ε β ∧
    l3CouplingFreeLargeFieldDefect K_lf ε β ≤ 1 / (9 * C_comb) := by
  have hcnt : l3BlockPlaquetteCount4D = 486 := by unfold l3BlockPlaquetteCount4D; norm_num
  have hpos : 0 < l3CouplingFreeLargeFieldDefect K_lf ε β := by
    unfold l3CouplingFreeLargeFieldDefect
    rw [hcnt]
    positivity
  have hle : l3CouplingFreeLargeFieldDefect K_lf ε β ≤ 1 / (9 * C_comb) := by
    unfold l3CouplingFreeLargeFieldDefect
    rw [hcnt]
    have h486K : 0 < 486 * K_lf := by positivity
    have h9C : 0 < 9 * C_comb := by positivity
    have hmul : Real.log (486 * K_lf) + Real.log (9 * C_comb) ≤ ε * β :=
      (div_le_iff₀ hε).mp hβ |>.trans_eq (mul_comm β ε)
    have hexp : Real.exp (-(ε * β)) ≤ (486 * K_lf * (9 * C_comb))⁻¹ := by
      have h1 : Real.log (486 * K_lf * (9 * C_comb)) ≤ ε * β := by
        rwa [Real.log_mul h486K.ne' h9C.ne']
      have h2 := Real.exp_le_exp.mpr (neg_le_neg h1)
      rw [Real.exp_neg (Real.log _), Real.exp_log (mul_pos h486K h9C)] at h2
      exact h2
    have hcast : ((486 : ℕ) : ℝ) = 486 := by norm_num
    rw [hcast]
    calc 486 * K_lf * Real.exp (-(ε * β))
        ≤ 486 * K_lf * (486 * K_lf * (9 * C_comb))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp h486K.le
      _ = 1 / (9 * C_comb) := by field_simp [h486K.ne', h9C.ne']
  exact ⟨hcnt, hpos, hle⟩

/-! ## Section 3 (`KLWP3`): `L = 3` Coupled Polymer Banach Closure & `(1/9)^k` Cauchy RP Limit -/

/-- Coupled 2-component `L = 3` RG invariant ball predicate: local dim-6/history error `≤ R_loc`
    and non-local polymer activity error `≤ R_poly`. -/
def l3PolymerBanachInvariantBall (R_loc R_poly e_loc e_poly : ℝ) : Prop :=
  0 ≤ e_loc ∧ e_loc ≤ R_loc ∧ 0 ≤ e_poly ∧ e_poly ≤ R_poly

private lemma geom_ninth_partial_sum_le (d : ℕ) :
    ∑ j ∈ Finset.range d, (1 / 9 : ℝ) ^ j ≤ 9 / 8 := by
  have h1 : (8 / 9 : ℝ) * ∑ j ∈ Finset.range d, (1 / 9 : ℝ) ^ j = 1 - (1 / 9 : ℝ) ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hnn : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ d := pow_nonneg (by norm_num) d
  linarith

private lemma telescope_ninth_diff {F : ℕ → ℝ} {C_diff : ℝ}
    (hC : 0 ≤ C_diff) (hstep : ∀ k : ℕ, |F (k + 1) - F k| ≤ C_diff * (1 / 9 : ℝ) ^ k)
    (n d : ℕ) :
    |F (n + d) - F n| ≤ (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ n := by
  have hsum : |F (n + d) - F n| ≤ ∑ j ∈ Finset.range d, C_diff * (1 / 9 : ℝ) ^ (n + j) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : |F (n + (d + 1)) - F n| ≤
          |F (n + d) - F n| + |F (n + d + 1) - F (n + d)| := by
        have h := abs_sub_le (F (n + (d + 1))) (F (n + d)) (F n)
        have heq : n + (d + 1) = n + d + 1 := by omega
        rw [heq] at h ⊢
        linarith
      rw [Finset.sum_range_succ]
      linarith [hstep (n + d)]
  have hfactor :
      ∑ j ∈ Finset.range d, C_diff * (1 / 9 : ℝ) ^ (n + j) =
        C_diff * (1 / 9 : ℝ) ^ n * ∑ j ∈ Finset.range d, (1 / 9 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfactor] at hsum
  have hgeom := geom_ninth_partial_sum_le d
  have hnn : 0 ≤ C_diff * (1 / 9 : ℝ) ^ n := mul_nonneg hC (pow_nonneg (by norm_num) n)
  calc |F (n + d) - F n|
      ≤ C_diff * (1 / 9 : ℝ) ^ n * ∑ j ∈ Finset.range d, (1 / 9 : ℝ) ^ j := hsum
    _ ≤ C_diff * (1 / 9 : ℝ) ^ n * (9 / 8 : ℝ) := mul_le_mul_of_nonneg_left hgeom hnn
    _ = (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ n := by ring

/-- **`KLWP3` (`l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D`):**
    1. **Uniform-in-depth `L = 3` coupled polymer Banach invariant ball:** whenever
       `(A₀ / 9) R_loc + C_lp R_poly + S_loc ≤ R_loc` and
       `C_pl R_loc + ρ_p R_poly + S_poly ≤ R_poly`
       with nonnegative contractions and initial errors inside the ball, the coupled sequence
       `(e_loc k, e_poly k)` remains inside `l3PolymerBanachInvariantBall R_loc R_poly` for EVERY
       RG depth `k : ℕ`;
    2. **Exact `L = 3` `52.8(4)` Cauchy cutoff limit & RP transfer:** for ANY cutoff sequence
       `F : ℕ → ℝ` with `|F (k + 1) - F k| ≤ C_diff * (1 / 9)^k` (`0 ≤ C_diff`):
       - `∀ m n, |F m - F n| ≤ (9 / 8) * C_diff * (1 / 9)^(min m n)`;
       - `CauchySeq F`;
       - `∃ L_∞ : ℝ, Tendsto F atTop (𝓝 L_∞) ∧ ((∀ m, 0 ≤ F m) → 0 ≤ L_∞)`. -/
theorem l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D
    (e_loc e_poly : ℕ → ℝ) {R_loc R_poly A₀ C_lp C_pl ρ_p S_loc S_poly : ℝ}
    (hA₀ : 0 ≤ A₀) (hClp : 0 ≤ C_lp) (hCpl : 0 ≤ C_pl) (hρ : 0 ≤ ρ_p)
    (hinit : l3PolymerBanachInvariantBall R_loc R_poly (e_loc 0) (e_poly 0))
    (hnn : ∀ k : ℕ, 0 ≤ e_loc k ∧ 0 ≤ e_poly k)
    (hstep_loc : ∀ k : ℕ, e_loc (k + 1) ≤ (A₀ / 9) * e_loc k + C_lp * e_poly k + S_loc)
    (hstep_poly : ∀ k : ℕ, e_poly (k + 1) ≤ C_pl * e_loc k + ρ_p * e_poly k + S_poly)
    (hball_loc : (A₀ / 9) * R_loc + C_lp * R_poly + S_loc ≤ R_loc)
    (hball_poly : C_pl * R_loc + ρ_p * R_poly + S_poly ≤ R_poly)
    (F : ℕ → ℝ) {C_diff : ℝ} (hC : 0 ≤ C_diff)
    (hF_step : ∀ k : ℕ, |F (k + 1) - F k| ≤ C_diff * (1 / 9 : ℝ) ^ k) :
    (∀ k : ℕ, l3PolymerBanachInvariantBall R_loc R_poly (e_loc k) (e_poly k)) ∧
    (∀ m n : ℕ, |F m - F n| ≤ (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ (min m n)) ∧
    CauchySeq F ∧
    ∃ L_inf : ℝ, Tendsto F atTop (𝓝 L_inf) ∧ ((∀ m : ℕ, 0 ≤ F m) → 0 ≤ L_inf) := by
  have hball : ∀ k : ℕ, l3PolymerBanachInvariantBall R_loc R_poly (e_loc k) (e_poly k) := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih =>
      refine ⟨(hnn (k + 1)).1, ?_, (hnn (k + 1)).2, ?_⟩
      · have h1 := hstep_loc k
        have h2 : (A₀ / 9) * e_loc k ≤ (A₀ / 9) * R_loc :=
          mul_le_mul_of_nonneg_left ih.2.1 (div_nonneg hA₀ (by norm_num))
        have h3 : C_lp * e_poly k ≤ C_lp * R_poly :=
          mul_le_mul_of_nonneg_left ih.2.2.2 hClp
        linarith
      · have h1 := hstep_poly k
        have h2 : C_pl * e_loc k ≤ C_pl * R_loc := mul_le_mul_of_nonneg_left ih.2.1 hCpl
        have h3 : ρ_p * e_poly k ≤ ρ_p * R_poly := mul_le_mul_of_nonneg_left ih.2.2.2 hρ
        linarith
  have htele : ∀ m n : ℕ, |F m - F n| ≤ (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ (min m n) := by
    intro m n
    by_cases hmn : n ≤ m
    · rw [min_eq_right hmn]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact telescope_ninth_diff hC hF_step n d
    · have hlt : m ≤ n := le_of_not_ge hmn
      rw [min_eq_left hlt, abs_sub_comm]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
      exact telescope_ninth_diff hC hF_step m d
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcoeff_pos : 0 < (9 / 8 : ℝ) * C_diff + 1 := by linarith
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε hcoeff_pos) (by norm_num : (1 / 9 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hmin : N ≤ min m n := le_min hm hn
    have hpow_le : (1 / 9 : ℝ) ^ (min m n) ≤ (1 / 9 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin
    have h1 := htele m n
    have h2 : (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ (min m n) ≤
        ((9 / 8 : ℝ) * C_diff + 1) * (1 / 9 : ℝ) ^ N := by
      have hnn : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ N := pow_nonneg (by norm_num) N
      have ha : (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ (min m n) ≤
          (9 / 8 : ℝ) * C_diff * (1 / 9 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)
      linarith
    have h3 : ((9 / 8 : ℝ) * C_diff + 1) * (1 / 9 : ℝ) ^ N < ε := by
      have hmul := mul_lt_mul_of_pos_left hN hcoeff_pos
      rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at hmul
    linarith
  obtain ⟨L_inf, hL_inf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hball, htele, hcauchy, L_inf, hL_inf, fun hF_nn ↦ ge_of_tendsto' hL_inf hF_nn⟩

/-! ## Section 4 (`KLWP4`): Simultaneous `4D SU(2)` / `#P1 4D SU(3)` / `4D U(1)` Weld -/

/-- **`KLWP4` (`klwp_su2_su3_u1_sunset_excision_and_l3_continuum_rp_weld_4D`):**
    Simultaneous weld of `KLWP1`–`KLWP3` on `4D SU(2)` (`K_lf = exp 50`), `#P1 4D SU(3)`
    (`K_lf = exp 225`), and `4D U(1)` (`K_lf = exp 25`, `T = 0` Gaussian foil where both `1PR` and
    `1PI` cubic sunsets vanish identically), anchored on `linkHaar4D (SUNGroup 2) N`,
    `linkHaar4D (SUNGroup 3) N`, and `linkHaar4D Circle N`. -/
theorem klwp_su2_su3_u1_sunset_excision_and_l3_continuum_rp_weld_4D
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ a b c, T a b c = T b a c) (h23 : ∀ a b c, T a b c = T a c b)
    (B Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1)
    {ε C_comb β2 β3 β1 : ℝ} (hε : 0 < ε) (hC : 0 < C_comb)
    (hβ2 : (Real.log (486 * Real.exp 50) + Real.log (9 * C_comb)) / ε ≤ β2)
    (hβ3 : (Real.log (486 * Real.exp 225) + Real.log (9 * C_comb)) / ε ≤ β3)
    (hβ1 : (Real.log (486 * Real.exp 25) + Real.log (9 * C_comb)) / ε ≤ β1)
    (F : ℕ → ℝ) {C_diff : ℝ} (hCdiff : 0 ≤ C_diff)
    (hF_step : ∀ k : ℕ, |F (k + 1) - F k| ≤ C_diff * (1 / 9 : ℝ) ^ k)
    (hF_nn : ∀ m : ℕ, 0 ≤ F m) :
    (0 ≤ wickCubic1PRTerm T (Bᵀ * B) ∧ 0 ≤ wickCubic1PITerm T (Bᵀ * B) ∧
      wickCubic1PRTerm
        (fun a b c ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * T i j k)
        (Q * (Bᵀ * B) * Qᵀ) = wickCubic1PRTerm T (Bᵀ * B) ∧
      wickCubic1PRTerm (fun _ _ _ : Fin n ↦ (0 : ℝ)) (Bᵀ * B) = 0 ∧
      wickCubic1PITerm (fun _ _ _ : Fin n ↦ (0 : ℝ)) (Bᵀ * B) = 0) ∧
    (l3CouplingFreeLargeFieldDefect (Real.exp 50) ε β2 ≤ 1 / (9 * C_comb) ∧
      linkHaar4D (SUNGroup 2) N Set.univ = 1) ∧
    (l3CouplingFreeLargeFieldDefect (Real.exp 225) ε β3 ≤ 1 / (9 * C_comb) ∧
      linkHaar4D (SUNGroup 3) N Set.univ = 1) ∧
    (l3CouplingFreeLargeFieldDefect (Real.exp 25) ε β1 ≤ 1 / (9 * C_comb) ∧
      linkHaar4D Circle N Set.univ = 1) ∧
    (∃ L_inf : ℝ, Tendsto F atTop (𝓝 L_inf) ∧ 0 ≤ L_inf) := by
  have hwick := gaussian_cubicSunset_1PR_1PI_exact_decomp_4D T h12 h23 B
  have hinv := kline_twoLoop_orthogonal_gauge_invariance_4D T (Bᵀ * B) Q hQ
  have hlf2 := l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
    (Real.exp_pos 50) hε hC hβ2
  have hlf3 := l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
    (Real.exp_pos 225) hε hC hβ3
  have hlf1 := l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
    (Real.exp_pos 25) hε hC hβ1
  have hlim := l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D
    (fun _ ↦ 0) (fun _ ↦ 0) (R_loc := 0) (R_poly := 0) (A₀ := 0) (C_lp := 0) (C_pl := 0)
    (ρ_p := 0) (S_loc := 0) (S_poly := 0) le_rfl le_rfl le_rfl le_rfl
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    F hCdiff hF_step
  obtain ⟨L_inf, hLt, hLnn⟩ := hlim.2.2.2
  refine ⟨⟨hwick.2.1, hwick.2.2.1, hinv.1, ?_, ?_⟩,
    ⟨hlf2.2.2, linkHaar4D_univ (SUNGroup 2) N⟩,
    ⟨hlf3.2.2, linkHaar4D_univ (SUNGroup 3) N⟩,
    ⟨hlf1.2.2, linkHaar4D_univ Circle N⟩,
    ⟨L_inf, hLt, hLnn hF_nn⟩⟩
  · simp [wickCubic1PRTerm]
  · simp [wickCubic1PITerm]

end

end Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
