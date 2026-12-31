/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D

/-!
# Known answers `K1`–`K7` for `Aperanton.IntraBlockHessianDecay4D`

Staked on the page `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
section 14.6, before this file was written.

1. `K1` (`k1_cyclic_distance_values_and_cell_pseudometric`): three values of `cyclicCoordDist`
   and the three laws of `cellInfDist_pseudometric` on a general torus.
2. `K2` (`k2_constants_at_unit_sharpness`): the coercivity constant, the upper constant and the
   off-diagonal cap at `a = 1`, and a positive rate.
3. `K3` (`k3_degenerate_at_zero_and_decay_at_one_two`): the determinant of `nonTreeHessMat Nc 0`
   is zero; at `a = 1`, `β = 2` the determinant is a unit and the entries of the inverse are at
   most `46208` times the exponential of the distance.
4. `K4` (`k4_two_point_of_the_identity_on_fin_two`): on `Fin 2` with `Q = 1`, the two-point
   function at two different indices is zero.
5. `K5` (`k5_variance_of_x_on_the_unit_interval`, `k5_anharmonic_variance_on_the_unit_interval`):
   on `[0, 1]` with `u x = x ^ 2 / 2`, `f x = x`, `c_bl = 1`, the normalisation is positive and
   the variance of `x` is at most `1`, the mean of `1`; with `R x = sin x` and `ε_anh = 1` the
   variance under `exp (-u - R)` is at most `exp 2`.
6. `K6` (`k6_swap_defect_bound_at_its_hypotheses`): the bound on `swapDefect4D` of
   `concrete_nonTree_smallField_and_peierls_swapDefect_le` on general data, with every
   hypothesis it takes written out.
7. `K7` (`k7_stapled_step_bound_at_its_hypotheses`): `StapledStepBound` from
   `stapledStepBound_of_concrete_nonTreeHess_decomp` on general data, with every hypothesis it
   takes written out.

The controls `Forged1`–`Forged4` repeat `K6`, the decay of `K3`, the variance bound of `K5` and
the cap of `K2` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PerturbativeUVDriftCone4D (lieDimOf)
open Aperanton.IntraBlockHessianDecay4D

/-- **K1:** the cyclic distance on `ZMod 5` between `0` and `4` is `1`, on `ZMod 6` between `1`
    and `4` it is `3`, on `ZMod 7` between `2` and `2` it is `0`; and on every torus `Nc` the
    cell distance vanishes on the diagonal, is symmetric and obeys the triangle inequality. -/
theorem k1_cyclic_distance_values_and_cell_pseudometric
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    cyclicCoordDist 5 0 4 = 1 ∧ cyclicCoordDist 6 1 4 = 3 ∧ cyclicCoordDist 7 2 2 = 0 ∧
    (∀ i : Site4D Nc × CellNonTreeIdx, cellInfDist Nc i i = 0) ∧
    (∀ i j : Site4D Nc × CellNonTreeIdx, cellInfDist Nc i j = cellInfDist Nc j i) ∧
    (∀ i j k : Site4D Nc × CellNonTreeIdx,
      cellInfDist Nc i k ≤ cellInfDist Nc i j + cellInfDist Nc j k) :=
  ⟨by decide, by decide, by decide, cellInfDist_pseudometric⟩

/-- **K2:** at `a = 1` the coercivity constant is `1 / 46208`, the upper constant is `3472`, the
    off-diagonal cap is `13780368`, and the decay rate is positive. -/
theorem k2_constants_at_unit_sharpness :
    nonTreeCoercivityConst 1 = 1 / 46208 ∧ nonTreeUpperConst 1 = 3472 ∧
      nonTreeOffDiagCap 1 = 13780368 ∧ 0 < nonTreeCTRate 1 := by
  obtain ⟨h1, h2, h3, -⟩ := su2_and_e8_nonTreeHess_landmarks (L_c := 3) le_rfl one_pos
  exact ⟨h1, h2, h3, nonTreeCTRate_pos one_pos⟩

/-- **K3:** on every torus `Nc`, the matrix `nonTreeHessMat Nc 0` has determinant zero; and
    `2 • nonTreeHessMat Nc 1` has a unit determinant, with every entry of its inverse at most
    `46208 * exp (-nonTreeCTRate 1 * cellInfDist Nc x y)` in absolute value. -/
theorem k3_degenerate_at_zero_and_decay_at_one_two
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (nonTreeHessMat Nc 0).det = 0 ∧
    IsUnit ((2 : ℝ) • nonTreeHessMat Nc 1).det ∧
    ∀ x y : Site4D Nc × CellNonTreeIdx,
      |((2 : ℝ) • nonTreeHessMat Nc 1)⁻¹ x y| ≤
        46208 * Real.exp (-nonTreeCTRate 1 * cellInfDist Nc x y) := by
  obtain ⟨hunit, hdec⟩ :=
    nonTreeHessMat_inv_exp_decay (Nc := Nc) (a := 1) (β := 2) one_pos two_pos
  have hk : (2 : ℝ) / (2 * nonTreeCoercivityConst 1) = 46208 := by
    rw [k2_constants_at_unit_sharpness.1]
    norm_num
  refine ⟨(exists_toron_zero_mode_at_a_zero Nc).2.2, hunit, fun x y ↦ ?_⟩
  have h := hdec x y
  rwa [hk] at h

/-- **K4:** on `Fin 2`, for the identity matrix, the Gaussian two-point function at the two
    different indices `0` and `1` is zero: it is the off-diagonal entry of the inverse of the
    identity times the normalisation. -/
theorem k4_two_point_of_the_identity_on_fin_two :
    ∫ v : Fin 2 → ℝ, v 0 * v 1 *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat (1 : Matrix (Fin 2) (Fin 2) ℝ) v) = 0 := by
  have hq : ∀ v : Fin 2 → ℝ,
      quadFormMat (1 : Matrix (Fin 2) (Fin 2) ℝ) v = ∑ i, v i ^ 2 := by
    intro v
    unfold quadFormMat
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Matrix.one_apply_ne' hji, mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.one_apply_eq, mul_one, sq]
  rw [gaussian_multidim_two_point_eq_inv (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one
      one_pos (fun v ↦ le_of_eq (by rw [hq, one_mul])) 0 1, inv_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul]

/-- **K5 (first part):** on `[0, 1]` with the weight `exp (-x ^ 2 / 2)`, the normalisation is
    positive and the variance of `x` is at most `1`, which is `1 / c_bl` with `c_bl = 1` times
    the mean of `f' ^ 2 = 1`. -/
theorem k5_variance_of_x_on_the_unit_interval :
    let Z := ∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2 / 2))
    let μ := (∫ x in (0 : ℝ)..1, x * Real.exp (-(x ^ 2 / 2))) / Z
    0 < Z ∧ (∫ x in (0 : ℝ)..1, (x - μ) ^ 2 * Real.exp (-(x ^ 2 / 2))) / Z ≤ 1 := by
  intro Z μ
  obtain ⟨hZ, hvar⟩ := brascampLieb_interval_var_le (a_lo := 0) (b_hi := 1) (c_bl := 1)
    zero_lt_one one_pos (u := fun x ↦ x ^ 2 / 2) (u' := fun x ↦ x) (u'' := fun _ ↦ 1)
    (f := fun x ↦ x) (f' := fun _ ↦ 1) (by fun_prop) continuous_id' continuous_const
    continuous_id' continuous_const
    (fun x ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num))
    (fun x ↦ hasDerivAt_id' x) (fun x ↦ hasDerivAt_id' x) (fun _ ↦ le_rfl)
  refine ⟨hZ, hvar.trans (le_of_eq ?_)⟩
  change (1 / 1 : ℝ) * ((∫ x in (0 : ℝ)..1, (1 : ℝ) ^ 2 * Real.exp (-(x ^ 2 / 2))) / Z) = 1
  rw [div_one, one_mul]
  simp only [one_pow, one_mul]
  exact div_self hZ.ne'

/-- **K5 (second part):** the same data with the perturbation `R x = sin x`, `|sin x| ≤ 1`: on
    `(0, 1]` the normalisation of `exp (-x ^ 2 / 2 - sin x)` is positive and the variance of `x`
    under it is at most `exp 2`. -/
theorem k5_anharmonic_variance_on_the_unit_interval :
    let μ_int := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let w₂ := fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2) - Real.sin x)
    let Z₂ := ∫ x, w₂ x ∂μ_int
    let m₂ := (∫ x, x * w₂ x ∂μ_int) / Z₂
    0 < Z₂ ∧ (∫ x, (x - m₂) ^ 2 * w₂ x ∂μ_int) / Z₂ ≤ Real.exp 2 := by
  intro μ_int w₂ Z₂ m₂
  have hZ₁ : 0 < ∫ x, Real.exp (-(x ^ 2 / 2)) ∂μ_int := by
    have h0 := k5_variance_of_x_on_the_unit_interval.1
    rwa [intervalIntegral.integral_of_le zero_le_one] at h0
  obtain ⟨hZ₂, hvar⟩ := anharmonic_interval_brascampLieb_var_le (a_lo := 0) (b_hi := 1)
    (c_bl := 1) (ε_anh := 1) zero_lt_one one_pos (u := fun x ↦ x ^ 2 / 2) (u' := fun x ↦ x)
    (u'' := fun _ ↦ 1) (R := Real.sin) (f := fun x ↦ x) (f' := fun _ ↦ 1) (by fun_prop)
    continuous_id' continuous_const Real.continuous_sin continuous_id' continuous_const
    (fun x ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num))
    (fun x ↦ hasDerivAt_id' x) (fun x ↦ hasDerivAt_id' x) (fun _ ↦ le_rfl)
    (fun x ↦ Real.abs_sin_le_one x)
  refine ⟨hZ₂, hvar.trans (le_of_eq ?_)⟩
  change Real.exp (2 * 1) * ((1 / 1 : ℝ) *
    ((∫ x, (1 : ℝ) ^ 2 * Real.exp (-(x ^ 2 / 2)) ∂μ_int) /
      ∫ x, Real.exp (-(x ^ 2 / 2)) ∂μ_int)) = Real.exp 2
  rw [mul_one, div_one, one_mul]
  simp only [one_pow, one_mul]
  rw [div_self hZ₁.ne', mul_one]

/-- **K6:** the bound on `swapDefect4D` of the module, for every compact connected simple Lie
    group, at its hypotheses on general data: once the two identities for the logarithms of the
    half-box and full-box small-field integrals against `linkHaar4D` hold, there is a positive
    constant with which `swapDefect4D` is bounded by the determinant term, the remainder term and
    the Peierls term. -/
theorem k6_swap_defect_bound_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ)
    {L_c : ℕ} (hLc : 3 ≤ L_c) {a β m : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) (hm : 0 ≤ m)
    {short_h short_f long_h long_f C_rem κ : ℝ}
    (hlift : 2 * short_h = short_f)
    (hlong_h : |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)))
    (hlong_f : |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)))
    (hZ_h :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
        coarseBoltzmannSmallField G
          (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
          L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxHalf4D L_c))) =
        -(lieDimOf G L : ℝ) * (1 / 2 : ℝ) *
          Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det +
          short_h + long_h)
    (hZ_f :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      Real.log (∫ V : Link4D (boxFull4D L_c) → G,
        coarseBoltzmannSmallField G
          (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
          L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxFull4D L_c))) =
        -(lieDimOf G L : ℝ) * (1 / 2 : ℝ) *
          Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det +
          short_f + long_f) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      (8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          784 * (lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
              (1 - nonTreeContractionFactor a) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β)) := by
  obtain ⟨C, hC, hb⟩ := concrete_nonTree_smallField_and_peierls_swapDefect_le G L hδ
  exact ⟨C, hC, fun hhalf ↦ hb hLc ha hβ hm hhalf hlift hlong_h hlong_f hZ_h hZ_f⟩

/-- **K7:** `stapledStepBound_of_concrete_nonTreeHess_decomp` at its hypotheses on general data:
    from the decomposition of `polymerRem` on the two boxes, the shift covariance of the local
    terms, the bound `ε_loc` on the difference of their tilted expectations and the bound
    `ε_wind` on the two remainders, `StapledStepBound` holds at sharpness `a₀ * β`. -/
theorem k7_stapled_step_bound_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L_c : ℕ} (hLc : 3 ≤ L_c) (d_G : ℕ)
    {s : G → ℝ} (hs : Continuous s)
    {a₀ b β m c₀ ε_loc ε_wind : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) (hm : 0 ≤ m)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ V,
        polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            s (a₀ * β)) s β b V =
          (8 * (L_c : ℝ) ^ 4) * c₀ +
            (-(d_G : ℝ) * (1 / 2 : ℝ) *
              Real.log (β • nonTreeHessMat (boxHalf4D L_c) a₀ + m • 1).det) +
            (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ V,
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            s (a₀ * β)) s β b V =
          (16 * (L_c : ℝ) ^ 4) * c₀ +
            (-(d_G : ℝ) * (1 / 2 : ℝ) *
              Real.log (β • nonTreeHessMat (boxFull4D L_c) a₀ + m • 1).det) +
            (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_f x V)
    (hloc_diff :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
              s (a₀ * β)) s β b) t (r_h 0) -
          tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
              s (a₀ * β)) s β b) t (r_f 0) ≤
          ε_loc)
    (hwind_h : ∀ V, |R_wind_h V| ≤ ε_wind)
    (hwind_f : ∀ V, |R_wind_f V| ≤ ε_wind) :
    haveI : NeZero L_c := ⟨by omega⟩
    Aperanton.GradedBridgeReduction4D.StapledStepBound G s (a₀ * β) b β
      (16 * (L_c : ℝ) ^ 4 * ε_loc +
        3 * (ε_wind + 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a₀) ^ L_c /
          (1 - nonTreeContractionFactor a₀))) L_c :=
  stapledStepBound_of_concrete_nonTreeHess_decomp G hLc d_G hs ha₀ hβ hm r_h r_f R_wind_h
    R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont hRh_decomp hRf_decomp hrh_cov hrf_cov hloc_diff
    hwind_h hwind_f

end Aperanton.IntraBlockHessianDecay4DProbe
