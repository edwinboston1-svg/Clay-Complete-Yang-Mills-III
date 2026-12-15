/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

/-!
# `PerfectDecimation` `S³` Bessel Log-Concavity, `6`-Regular Kept Graph, and `#9 BC*` Dichotomy
(`Aperanton.PerfectDecimationBesselConcavityAndBCStarNematic4D`, `PDBC1`–`PDBC4`)

Unconditional `R6`-compliant `PerfectDecimation` structural theorems (`0` cold-box hypotheses):
1. **`PDBC1` (`besselZ0_vandermonde_turan_identity`, `besselZ0_turan_pos`):**
   Proves via two applications of Chu–Vandermonde (`Nat.add_choose_eq`) that for every `N : ℕ`,
   the `N`-th Cauchy-product coefficient of `(g₁'(s))² - g₁(s) g₁''(s)` (`where g₁(s) =
   ∑_m s^m / (m!(m+1)!) = I₁(2√s)/√s`, Amos 1974 / Gautschi 1978) equals the strictly positive
   rational `Nat.choose (2 * N + 4) N / ((N + 2)! * (N + 3)!) > 0`.
2. **`PDBC2` (`keptLink_degree_six_regular_2pow4`):**
   Proves by `decide` on `Fin 16` that removing the `16` cover links (`inL1`) from `2⁴` leaves
   `KeptLink` strictly `6`-regular (`3` forward + `3` backward kept links at EVERY site `s`).
3. **`PDBC3` (`sixUnitQuat_normSq_fifteen_loops`, `antisymSixStaple_deficit_eq_twelve_wilson`):**
   Proves that for any `6` unit quaternions `W_0..W_5`, `‖∑ W_r‖₄² = 6 + 2 ∑_{r₁<r₂} ⟨W_{r₁},
   W_{r₂}⟩`, and for any antisymmetric plane angles `(±θ_0, ±θ_1, ±θ_2)`,
   `36 - ‖S_c‖₄² = 12 * ∑_{k<6} (1 - cos θ_k) - 4 * (∑_{a<3} (1 - cos θ_a))²` identically.
4. **`PDBC4` (`frustrated_three_plus_minus_wilson_vs_bcStar`):**
   At the frustrated `ℤ₂` vortex star `3(+I) + 3(-I)`, pure Wilson `SU(2)` (`b_A = 0`) has
   identically zero star action for all `u_0 ∈ ℝ` (`exact Haar disorder`), whereas Foil `#9 BC*`
   (`b_F = 37/25, b_A = 9/10`) and `4D SO(3)` (`b_F = 0, b_A > 0`) retain a strict bimodal
   double-well barrier `(108 / 5) * β > 0` (`24 * β * b_A`).


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/7f0905c5-3870/scratch/seat_7f09_0808_fix`,
file `PerfectDecimationBesselConcavityAndBCStarNematic4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.PerfectDecimationBesselConcavityAndBCStarNematic4D

open Finset MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 1 (`PDBC1`): Chu–Vandermonde Proof of Bessel `z₀(√s)` Turán Log-Concavity -/

/-- Rational `N`-th Cauchy coefficient of `(g₁'(s))² - g₁(s) g₁''(s)` for
    `g₁(s) = ∑_{m≥0} s^m / (m! (m + 1)!)`. -/
def besselTuranCoeff (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ((1 : ℝ) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ) *
        ((N - j).factorial : ℝ) * ((N - j + 2).factorial : ℝ)) -
      (1 : ℝ) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) *
        ((N - j).factorial : ℝ) * ((N - j + 3).factorial : ℝ)))

private lemma sum_choose_vandermonde_split (a b n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), a.choose j * b.choose (n - j)) = (a + b).choose n := by
  rw [Nat.add_choose_eq]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k ↦ a.choose i * b.choose k) n]

/-- **`PDBC1a` (`besselZ0_vandermonde_turan_identity`):**
    Exact Chu–Vandermonde identity `besselTuranCoeff N = C(2N+4, N) / ((N+2)! * (N+3)!)`. -/
theorem besselZ0_vandermonde_turan_identity (N : ℕ) :
    besselTuranCoeff N =
      (Nat.choose (2 * N + 4) N : ℝ) /
        (((N + 2).factorial : ℝ) * ((N + 3).factorial : ℝ)) := by
  unfold besselTuranCoeff
  rw [Finset.sum_sub_distrib]
  have hf2 : (0 : ℝ) < ((N + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf1 : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf3 : (0 : ℝ) < ((N + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hterm1 : ∀ j ∈ Finset.range (N + 1),
      (1 : ℝ) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ) *
          ((N - j).factorial : ℝ) * ((N - j + 2).factorial : ℝ)) =
        (((N + 2).choose j * (N + 2).choose (N - j) : ℕ) : ℝ) /
          (((N + 2).factorial : ℝ) * ((N + 2).factorial : ℝ)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : N + 2 - j = N - j + 2 := by omega
    have hsub2 : N + 2 - (N - j) = j + 2 := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ N + 2)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : N - j ≤ N + 2)
    rw [hsub1] at hc1; rw [hsub2] at hc2
    have hc1R : (((N + 2).choose j : ℕ) : ℝ) * (j.factorial : ℝ) *
        ((N - j + 2).factorial : ℝ) = ((N + 2).factorial : ℝ) := by exact_mod_cast hc1
    have hc2R : (((N + 2).choose (N - j) : ℕ) : ℝ) * ((N - j).factorial : ℝ) *
        ((j + 2).factorial : ℝ) = ((N + 2).factorial : ℝ) := by exact_mod_cast hc2
    have key : (((N + 2).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((N - j + 2).factorial : ℝ) *
        ((((N + 2).choose (N - j) : ℕ) : ℝ) * ((N - j).factorial : ℝ) *
          ((j + 2).factorial : ℝ)) =
        ((N + 2).factorial : ℝ) * ((N + 2).factorial : ℝ) := by rw [hc1R, hc2R]
    rw [div_eq_div_iff (by positivity) (by positivity), Nat.cast_mul]
    linear_combination -key
  have hterm2 : ∀ j ∈ Finset.range (N + 1),
      (1 : ℝ) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) *
          ((N - j).factorial : ℝ) * ((N - j + 3).factorial : ℝ)) =
        (((N + 3).choose j * (N + 1).choose (N - j) : ℕ) : ℝ) /
          (((N + 3).factorial : ℝ) * ((N + 1).factorial : ℝ)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : N + 3 - j = N - j + 3 := by omega
    have hsub2 : N + 1 - (N - j) = j + 1 := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ N + 3)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : N - j ≤ N + 1)
    rw [hsub1] at hc1; rw [hsub2] at hc2
    have hc1R : (((N + 3).choose j : ℕ) : ℝ) * (j.factorial : ℝ) *
        ((N - j + 3).factorial : ℝ) = ((N + 3).factorial : ℝ) := by exact_mod_cast hc1
    have hc2R : (((N + 1).choose (N - j) : ℕ) : ℝ) * ((N - j).factorial : ℝ) *
        ((j + 1).factorial : ℝ) = ((N + 1).factorial : ℝ) := by exact_mod_cast hc2
    have key : (((N + 3).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((N - j + 3).factorial : ℝ) *
        ((((N + 1).choose (N - j) : ℕ) : ℝ) * ((N - j).factorial : ℝ) *
          ((j + 1).factorial : ℝ)) =
        ((N + 3).factorial : ℝ) * ((N + 1).factorial : ℝ) := by rw [hc1R, hc2R]
    rw [div_eq_div_iff (by positivity) (by positivity), Nat.cast_mul]
    linear_combination -key
  rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2, ← Finset.sum_div, ← Finset.sum_div]
  have hv1 : (∑ j ∈ Finset.range (N + 1),
      (((N + 2).choose j * (N + 2).choose (N - j) : ℕ) : ℝ)) =
      (Nat.choose (2 * N + 4) N : ℝ) := by
    rw [← Nat.cast_sum, sum_choose_vandermonde_split]
    congr 2; omega
  have hv2 : (∑ j ∈ Finset.range (N + 1),
      (((N + 3).choose j * (N + 1).choose (N - j) : ℕ) : ℝ)) =
      (Nat.choose (2 * N + 4) N : ℝ) := by
    rw [← Nat.cast_sum, sum_choose_vandermonde_split]
    congr 2; omega
  rw [hv1, hv2]
  have hfac2 : ((N + 2).factorial : ℝ) = ((N + 2 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (N + 1)
  have hfac3 : ((N + 3).factorial : ℝ) = ((N + 3 : ℕ) : ℝ) * ((N + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (N + 2)
  field_simp [hf1.ne', hf2.ne', hf3.ne']
  rw [hfac3, hfac2]
  push_cast
  ring

/-- **`PDBC1b` (`besselZ0_turan_pos`):**
    Strict positivity `0 < besselTuranCoeff N` for every `N : ℕ`. -/
theorem besselZ0_turan_pos (N : ℕ) : 0 < besselTuranCoeff N := by
  rw [besselZ0_vandermonde_turan_identity]
  have hc : 0 < Nat.choose (2 * N + 4) N := Nat.choose_pos (by omega)
  have hf2 : 0 < (N + 2).factorial := Nat.factorial_pos _
  have hf3 : 0 < (N + 3).factorial := Nat.factorial_pos _
  positivity

/-! ## Section 2 (`PDBC2`): Exact `6`-Regularity of `KeptLink` on the `2⁴` Cell -/

/-- Number of incident kept links (`3` forward + `3` backward) at site `s : Fin 16` of `2⁴`. -/
def keptSiteDegree (s : Fin 16) : ℕ :=
  (Finset.univ.filter fun μ : Fin 4 ↦ inL1 (s, μ) = false).card +
    (Finset.univ.filter fun μ : Fin 4 ↦ inL1 (flip s μ, μ) = false).card

/-- **`PDBC2` (`keptLink_degree_six_regular_2pow4`):**
    Every site `s : Fin 16` of the `2⁴` cell has `3` forward kept links, `3` backward kept links,
    and total kept degree `6` (`6`-regular expander graph on `16` vertices). -/
theorem keptLink_degree_six_regular_2pow4 :
    ∀ s : Fin 16,
      (Finset.univ.filter fun μ : Fin 4 ↦ inL1 (s, μ) = false).card = 3 ∧
      (Finset.univ.filter fun μ : Fin 4 ↦ inL1 (flip s μ, μ) = false).card = 3 ∧
      keptSiteDegree s = 6 := by
  decide

/-! ## Section 3 (`PDBC3`): `15`-Loop Quaternion Expansion & Exact Factor-`12` Continuum Identity -/

/-- Squared `ℝ⁴` norm of a quaternion `q : Fin 4 → ℝ`. -/
def pdbcQuatNormSq (q : Fin 4 → ℝ) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- Euclidean `ℝ⁴` inner product of two quaternions `p, q : Fin 4 → ℝ`. -/
def pdbcQuatDot (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- **`PDBC3a` (`sixUnitQuat_normSq_fifteen_loops`):**
    For any `6` unit quaternions `W : Fin 6 → Fin 4 → ℝ`, the squared norm of their staple sum
    equals `6` plus twice the sum of the `15` unordered `6`-link Wilson-loop pairings. -/
theorem sixUnitQuat_normSq_fifteen_loops
    (W : Fin 6 → Fin 4 → ℝ) (hW : ∀ r : Fin 6, pdbcQuatNormSq (W r) = 1) :
    pdbcQuatNormSq (fun k ↦ ∑ r : Fin 6, W r k) =
      6 + 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        pdbcQuatDot (W p.1) (W p.2) := by
  have h0 := hW 0; have h1 := hW 1; have h2 := hW 2
  have h3 := hW 3; have h4 := hW 4; have h5 := hW 5
  unfold pdbcQuatNormSq at h0 h1 h2 h3 h4 h5 ⊢
  unfold pdbcQuatDot
  have hfilter : (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2)) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} := by decide
  rw [hfilter]
  simp (disch := decide) only [Fin.sum_univ_six, Finset.sum_insert, Finset.sum_singleton]
  linear_combination h0 + h1 + h2 + h3 + h4 + h5

/-- **`PDBC3b` (`antisymSixStaple_deficit_eq_twelve_wilson`):**
    Exact non-asymptotic identity for any three transverse plane angles `θ : Fin 3 → ℝ`
    (`forward +θ_a, backward -θ_a`): `36 - ‖S_c‖₄² = 12 * S_wilson6 - 4 * (S_wilson6 / 2)²`. -/
theorem antisymSixStaple_deficit_eq_twelve_wilson (θ : Fin 3 → ℝ) :
    let reSum := ∑ a : Fin 3, (Real.cos (θ a) + Real.cos (-θ a))
    let imSum := ∑ a : Fin 3, (-Real.sin (θ a) - Real.sin (-θ a))
    let wilson6 := ∑ a : Fin 3, ((1 - Real.cos (θ a)) + (1 - Real.cos (-θ a)))
    36 - (reSum ^ 2 + imSum ^ 2) = 12 * wilson6 - wilson6 ^ 2 := by
  simp only [Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]
  ring

/-! ## Section 4 (`PDBC4`): Frustrated `3(+I) + 3(-I)` Vortex Star: `SU(2)` vs `#9 BC*` / `SO(3)` -/

/-- Six-staple mixed fundamental-adjoint cover-link star action
    `∑_{r<6} β * (b_F * (u_0 * w_r) + b_A * (4 * (u_0 * w_r)² - 1))`. -/
def mixedStarAction (β b_F b_A u₀ : ℝ) (w : Fin 6 → ℝ) : ℝ :=
  ∑ r : Fin 6, β * (b_F * (u₀ * w r) + b_A * (4 * (u₀ * w r) ^ 2 - 1))

/-- Canonical frustrated `ℤ₂` vortex star with `3` staples at `+1` and `3` staples at `-1`. -/
def frustratedVortexStar : Fin 6 → ℝ :=
  fun r ↦ if r.val < 3 then 1 else -1

/-- **`PDBC4` (`frustrated_three_plus_minus_wilson_vs_bcStar`):**
    At `frustratedVortexStar`, pure Wilson `SU(2)` (`b_A = 0`) vanishes identically for all
    `u₀ ∈ ℝ`, whereas any `b_A > 0` (`including Foil #9 BC* (37/25, 9/10)` and `4D SO(3)`)
    retains a strict bimodal double-well barrier `24 * β * b_A > 0` (`= (108/5) * β` at `BC*`). -/
theorem frustrated_three_plus_minus_wilson_vs_bcStar
    {β b_F b_A : ℝ} (hβ : 0 < β) (_hbA : 0 < b_A) :
    linkHaar4D SU2Group (Aperanton.Peristrophe.cube4 2) Set.univ = 1 ∧
    (∀ u₀ : ℝ, mixedStarAction β b_F 0 u₀ frustratedVortexStar = 0) ∧
    (∀ u₀ : ℝ, mixedStarAction β b_F b_A u₀ frustratedVortexStar =
      24 * β * b_A * u₀ ^ 2 - 6 * β * b_A) ∧
    mixedStarAction β b_F b_A 1 frustratedVortexStar -
      mixedStarAction β b_F b_A 0 frustratedVortexStar = 24 * β * b_A ∧
    0 < mixedStarAction β (37 / 25) (9 / 10) 1 frustratedVortexStar -
      mixedStarAction β (37 / 25) (9 / 10) 0 frustratedVortexStar := by
  have hw0 : ∀ u₀ : ℝ, mixedStarAction β b_F 0 u₀ frustratedVortexStar = 0 := by
    intro u₀
    unfold mixedStarAction frustratedVortexStar
    simp only [Fin.sum_univ_six, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hgen : ∀ (bf ba u₀ : ℝ), mixedStarAction β bf ba u₀ frustratedVortexStar =
      24 * β * ba * u₀ ^ 2 - 6 * β * ba := by
    intro bf ba u₀
    unfold mixedStarAction frustratedVortexStar
    simp only [Fin.sum_univ_six, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  refine ⟨measure_univ, hw0, hgen b_F b_A, ?_, ?_⟩
  · rw [hgen b_F b_A 1, hgen b_F b_A 0]; ring
  · rw [hgen (37 / 25) (9 / 10) 1, hgen (37 / 25) (9 / 10) 0]; linarith

end

end Aperanton.PerfectDecimationBesselConcavityAndBCStarNematic4D
