/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D
import Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
import Aperanton.CarrierSmallBallRate4D
import Aperanton.PlaquetteClassJointLargeFieldBound4D

/-!
# The two cut-off parts of the comparison step for cut-offs of an energy

Namespace `Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D`.

The step with cut-offs (`comparison_step_le_of_cutoffs`) asks that the cut-off of each lattice
keep a fixed part of the total of that lattice. Here the cut-off is `max 0 (1 - E / t)` for an
energy `E` and a level `t`, and the part it keeps is read from the mean of the energy: a weight
`P ≥ 0` with `∫ E P ≤ m ∫ P` has `(1 - m / t) ∫ P ≤ ∫ max 0 (1 - E / t) P`. For Wilson's weight
the energy is the total deficit `∑_p (s₁ - s (U_p))` and its mean is read from the exponential
moment of the deficit of one square, the large-field bound of the library: the mean is at most
the number of squares times `log B / θ`.

* `energyCut`, `energyCut_nonneg`, `energyCut_le_one`, `sub_div_le_energyCut`,
  `lt_of_energyCut_ne_zero`, `continuous_energyCut`: the cut-off `max 0 (1 - e / t)`.
* `one_sub_mul_integral_le_integral_energyCut`, `integral_le_mul_integral_energyCut`: the part
  the cut-off keeps, from the mean of the energy.
* `ymExpect4D_le_log_div_of_exp_moment`: a mean is at most `log B / θ` when the exponential
  moment at `θ` is at most `B`.
* `totalDeficit`, `continuous_totalDeficit`, `totalDeficit_nonneg`,
  `integral_totalDeficit_mul_wilson_le`: the total deficit and its mean.
* `wilson_energyCut_part`: the part of the total of Wilson's weight that the cut-off of the
  total deficit keeps.
* `simple_wilson_energyCut_part`: the same for every compact connected simple Lie group with
  its plaquette function, on every box of four even sides at every `β ≥ 1`, with
  `B = carrierRateConst d * β ^ (d * d * 16)` and `θ = β`.
* `comparison_step_le_of_energy_cutoffs`: the step of the comparison with the two cut-off
  parts in place: an energy of the coarse configurations of the half box with mean `m_h` under
  the coarse weight of the side `2N` at `y'`, the total deficit on the full box at `y`, and the
  bound of the two decorations asked only where the energy is below `t_h` and the total deficit
  below `t_f`.
* `expCut`, `expCut_nonneg`, `expCut_le_one`, `one_sub_exp_le_expCut`,
  `lt_of_expCut_ne_zero`, `continuous_expCut`: the cut-off `max 0 (1 - exp (θ (e - t)))`.
* `one_sub_mul_integral_le_integral_expCut`: a weight `P ≥ 0` with `∫ exp (θ E) P ≤ M ∫ P` has
  `(1 - M exp (-(θ t))) ∫ P ≤ ∫ max 0 (1 - exp (θ (E - t))) P`.
* `one_sub_sum_le_prod_of_mem`, `one_sub_sum_mul_integral_le_integral_prod`: a finite product
  of cut-offs with values in `[0, 1]` keeps the part `1 - ∑ ε_i` when each keeps `1 - ε_i`.
* `classDeficit`, `continuous_classDeficit`, `integral_exp_classDeficit_mul_wilson_le`,
  `wilson_class_expCut_part`: for one class of squares (a plane and the parities of the two
  other coordinates) on a box whose four half sides are even, the exponential cut-off of the
  deficit of the class at the level `t` keeps the part `1 - K ^ (number of sites) * exp (-(θ t))`
  of the total of Wilson's weight, `K` the one-square constant of the joint large-field bound.
* `wilson_classes_expCut_part`: the product of the cut-offs of finitely many classes keeps the
  part `1 - ∑_i K ^ (number of sites of the class i) * exp (-(θ t_i))`.
-/

set_option autoImplicit false

namespace Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D
open Aperanton.ClayYangMillsDefs Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteClassJointLargeFieldBound4D

noncomputable section

/-! ## Section 1. The cut-off of an energy -/

/-- The cut-off of an energy `e` at the level `t`: `max 0 (1 - e / t)`. -/
def energyCut (t e : ℝ) : ℝ := max 0 (1 - e / t)

theorem energyCut_nonneg (t e : ℝ) : 0 ≤ energyCut t e := le_max_left _ _

theorem sub_div_le_energyCut (t e : ℝ) : 1 - e / t ≤ energyCut t e := le_max_right _ _

theorem energyCut_le_one {t e : ℝ} (ht : 0 < t) (he : 0 ≤ e) : energyCut t e ≤ 1 := by
  unfold energyCut
  have h : 0 ≤ e / t := div_nonneg he ht.le
  exact max_le zero_le_one (by linarith)

/-- Where the cut-off does not vanish the energy is below the level. -/
theorem lt_of_energyCut_ne_zero {t e : ℝ} (ht : 0 < t) (h : energyCut t e ≠ 0) : e < t := by
  by_contra hlt
  have hte : t ≤ e := not_lt.mp hlt
  have h1 : 1 ≤ e / t := by
    rw [le_div_iff₀ ht]
    linarith
  apply h
  unfold energyCut
  exact max_eq_left (by linarith)

theorem continuous_energyCut (t : ℝ) : Continuous (energyCut t) := by
  change Continuous fun e : ℝ ↦ max (0 : ℝ) (1 - e / t)
  exact continuous_const.max (continuous_const.sub (continuous_id.div_const t))

/-- The exponential cut-off of an energy `e` at the level `t` with the rate `θ`:
    `max 0 (1 - exp (θ (e - t)))`. -/
def expCut (θ t e : ℝ) : ℝ := max 0 (1 - Real.exp (θ * (e - t)))

theorem expCut_nonneg (θ t e : ℝ) : 0 ≤ expCut θ t e := le_max_left _ _

theorem one_sub_exp_le_expCut (θ t e : ℝ) : 1 - Real.exp (θ * (e - t)) ≤ expCut θ t e :=
  le_max_right _ _

theorem expCut_le_one (θ t e : ℝ) : expCut θ t e ≤ 1 := by
  unfold expCut
  have h : 0 < Real.exp (θ * (e - t)) := Real.exp_pos _
  exact max_le zero_le_one (by linarith)

/-- Where the exponential cut-off does not vanish the energy is below the level. -/
theorem lt_of_expCut_ne_zero {θ t e : ℝ} (hθ : 0 < θ) (h : expCut θ t e ≠ 0) : e < t := by
  by_contra hlt
  have hte : t ≤ e := not_lt.mp hlt
  have h1 : 1 ≤ Real.exp (θ * (e - t)) :=
    Real.one_le_exp (mul_nonneg hθ.le (sub_nonneg.mpr hte))
  apply h
  unfold expCut
  exact max_eq_left (by linarith)

theorem continuous_expCut (θ t : ℝ) : Continuous (expCut θ t) := by
  change Continuous fun e : ℝ ↦ max (0 : ℝ) (1 - Real.exp (θ * (e - t)))
  exact continuous_const.max (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))

/-! ## Section 2. The part a cut-off of an energy keeps -/

section Mean

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **The part a cut-off of an energy keeps.** For a weight `P ≥ 0` and an energy `E` with
    `∫ E P ≤ m ∫ P`: `(1 - m / t) ∫ P ≤ ∫ max 0 (1 - E / t) P`. -/
theorem one_sub_mul_integral_le_integral_energyCut (μ : Measure Ξ) {P E : Ξ → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hPi : Integrable P μ) (hEP : Integrable (fun x ↦ E x * P x) μ)
    {t m : ℝ} (ht : 0 < t) (hχP : Integrable (fun x ↦ energyCut t (E x) * P x) μ)
    (hmean : ∫ x, E x * P x ∂μ ≤ m * ∫ x, P x ∂μ) :
    (1 - m / t) * ∫ x, P x ∂μ ≤ ∫ x, energyCut t (E x) * P x ∂μ := by
  have hpt : ∀ x, P x - E x * P x / t ≤ energyCut t (E x) * P x := by
    intro x
    have h := mul_le_mul_of_nonneg_right (sub_div_le_energyCut t (E x)) (hP x)
    calc P x - E x * P x / t = (1 - E x / t) * P x := by ring
      _ ≤ energyCut t (E x) * P x := h
  have h1 : ∫ x, (P x - E x * P x / t) ∂μ ≤ ∫ x, energyCut t (E x) * P x ∂μ :=
    integral_mono (hPi.sub (hEP.div_const t)) hχP hpt
  rw [integral_sub hPi (hEP.div_const t), integral_div] at h1
  have h2 : t⁻¹ * ∫ x, E x * P x ∂μ ≤ t⁻¹ * (m * ∫ x, P x ∂μ) :=
    mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr ht.le)
  have e3 : (∫ x, E x * P x ∂μ) / t = t⁻¹ * ∫ x, E x * P x ∂μ := div_eq_inv_mul _ _
  have e4 : (1 - m / t) * ∫ x, P x ∂μ = ∫ x, P x ∂μ - t⁻¹ * (m * ∫ x, P x ∂μ) := by ring
  rw [e4]
  linarith

/-- The same with the constant on the other side: for `m < t`,
    `∫ P ≤ t / (t - m) * ∫ max 0 (1 - E / t) P`. -/
theorem integral_le_mul_integral_energyCut (μ : Measure Ξ) {P E : Ξ → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hPi : Integrable P μ) (hEP : Integrable (fun x ↦ E x * P x) μ)
    {t m : ℝ} (ht : 0 < t) (hmt : m < t)
    (hχP : Integrable (fun x ↦ energyCut t (E x) * P x) μ)
    (hmean : ∫ x, E x * P x ∂μ ≤ m * ∫ x, P x ∂μ) :
    ∫ x, P x ∂μ ≤ t / (t - m) * ∫ x, energyCut t (E x) * P x ∂μ := by
  have h := one_sub_mul_integral_le_integral_energyCut μ hP hPi hEP ht hχP hmean
  have hpos : 0 < t - m := by linarith
  have ht' : t ≠ 0 := ht.ne'
  have hpos' : t - m ≠ 0 := hpos.ne'
  have e0 : 1 - m / t = (t - m) / t := by rw [sub_div, div_self ht']
  have e1 : t / (t - m) * (1 - m / t) = 1 := by
    rw [e0, div_mul_div_comm, mul_comm t (t - m), div_self (mul_ne_zero hpos' ht')]
  have h2 := mul_le_mul_of_nonneg_left h (div_pos ht hpos).le
  calc ∫ x, P x ∂μ = t / (t - m) * (1 - m / t) * ∫ x, P x ∂μ := by rw [e1, one_mul]
    _ = t / (t - m) * ((1 - m / t) * ∫ x, P x ∂μ) := mul_assoc _ _ _
    _ ≤ t / (t - m) * ∫ x, energyCut t (E x) * P x ∂μ := h2

/-- **The part an exponential cut-off keeps.** For a weight `P ≥ 0` and an energy `E` with
    `∫ exp (θ E) P ≤ M ∫ P`: `(1 - M exp (-(θ t))) ∫ P ≤ ∫ max 0 (1 - exp (θ (E - t))) P`. -/
theorem one_sub_mul_integral_le_integral_expCut (μ : Measure Ξ) {P E : Ξ → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hPi : Integrable P μ) {θ t M : ℝ}
    (hXP : Integrable (fun x ↦ Real.exp (θ * E x) * P x) μ)
    (hχP : Integrable (fun x ↦ expCut θ t (E x) * P x) μ)
    (hmom : ∫ x, Real.exp (θ * E x) * P x ∂μ ≤ M * ∫ x, P x ∂μ) :
    (1 - M * Real.exp (-(θ * t))) * ∫ x, P x ∂μ ≤ ∫ x, expCut θ t (E x) * P x ∂μ := by
  have hpt : ∀ x, P x - Real.exp (-(θ * t)) * (Real.exp (θ * E x) * P x) ≤
      expCut θ t (E x) * P x := by
    intro x
    have h := mul_le_mul_of_nonneg_right (one_sub_exp_le_expCut θ t (E x)) (hP x)
    have e : Real.exp (θ * (E x - t)) = Real.exp (-(θ * t)) * Real.exp (θ * E x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc P x - Real.exp (-(θ * t)) * (Real.exp (θ * E x) * P x)
        = (1 - Real.exp (θ * (E x - t))) * P x := by
          rw [e]
          ring
      _ ≤ expCut θ t (E x) * P x := h
  have h1 : ∫ x, (P x - Real.exp (-(θ * t)) * (Real.exp (θ * E x) * P x)) ∂μ ≤
      ∫ x, expCut θ t (E x) * P x ∂μ :=
    integral_mono (hPi.sub (hXP.const_mul _)) hχP hpt
  rw [integral_sub hPi (hXP.const_mul _), integral_const_mul] at h1
  have h2 : Real.exp (-(θ * t)) * ∫ x, Real.exp (θ * E x) * P x ∂μ ≤
      Real.exp (-(θ * t)) * (M * ∫ x, P x ∂μ) :=
    mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
  have e4 : (1 - M * Real.exp (-(θ * t))) * ∫ x, P x ∂μ =
      ∫ x, P x ∂μ - Real.exp (-(θ * t)) * (M * ∫ x, P x ∂μ) := by ring
  rw [e4]
  linarith

/-- For numbers `c_i` in `[0, 1]`: `1 - ∑ (1 - c_i) ≤ ∏ c_i`. -/
theorem one_sub_sum_le_prod_of_mem {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ c i) (h1 : ∀ i ∈ S, c i ≤ 1) :
    1 - ∑ i ∈ S, (1 - c i) ≤ ∏ i ∈ S, c i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hc0 : 0 ≤ c a := h0 a (Finset.mem_insert_self a S)
    have hc1 : c a ≤ 1 := h1 a (Finset.mem_insert_self a S)
    have ih' := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hσ : 0 ≤ ∑ i ∈ S, (1 - c i) :=
      Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi))
    have h3 := mul_le_mul_of_nonneg_left ih' hc0
    have h4 := mul_nonneg hσ (sub_nonneg.mpr hc1)
    nlinarith [h3, h4]

/-- **A finite product of cut-offs.** If each cut-off `χ_i`, with values in `[0, 1]`, keeps the
    part `1 - ε_i` of the integral of a weight `P ≥ 0`, the product keeps the part
    `1 - ∑ ε_i`. -/
theorem one_sub_sum_mul_integral_le_integral_prod (μ : Measure Ξ) {ι : Type*} (S : Finset ι)
    {P : Ξ → ℝ} {χ : ι → Ξ → ℝ} {ε : ι → ℝ} (hP : ∀ x, 0 ≤ P x) (hPi : Integrable P μ)
    (hχ0 : ∀ i ∈ S, ∀ x, 0 ≤ χ i x) (hχ1 : ∀ i ∈ S, ∀ x, χ i x ≤ 1)
    (hχi : ∀ i ∈ S, Integrable (fun x ↦ χ i x * P x) μ)
    (hprod : Integrable (fun x ↦ (∏ i ∈ S, χ i x) * P x) μ)
    (hpart : ∀ i ∈ S, (1 - ε i) * ∫ x, P x ∂μ ≤ ∫ x, χ i x * P x ∂μ) :
    (1 - ∑ i ∈ S, ε i) * ∫ x, P x ∂μ ≤ ∫ x, (∏ i ∈ S, χ i x) * P x ∂μ := by
  have hpt : ∀ x, P x - ∑ i ∈ S, (P x - χ i x * P x) ≤ (∏ i ∈ S, χ i x) * P x := by
    intro x
    have h := mul_le_mul_of_nonneg_right
      (one_sub_sum_le_prod_of_mem S (fun i ↦ χ i x) (fun i hi ↦ hχ0 i hi x)
        (fun i hi ↦ hχ1 i hi x)) (hP x)
    have e : P x - ∑ i ∈ S, (P x - χ i x * P x) = (1 - ∑ i ∈ S, (1 - χ i x)) * P x := by
      rw [sub_mul, one_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    exact h
  have hsub : ∀ i ∈ S, Integrable (fun x ↦ P x - χ i x * P x) μ :=
    fun i hi ↦ hPi.sub (hχi i hi)
  have h1 : ∫ x, (P x - ∑ i ∈ S, (P x - χ i x * P x)) ∂μ ≤
      ∫ x, (∏ i ∈ S, χ i x) * P x ∂μ :=
    integral_mono (hPi.sub (integrable_finsetSum S hsub)) hprod hpt
  rw [integral_sub hPi (integrable_finsetSum S hsub), integral_finsetSum S hsub] at h1
  have h2 : ∑ i ∈ S, ∫ x, (P x - χ i x * P x) ∂μ ≤ ∑ i ∈ S, ε i * ∫ x, P x ∂μ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [integral_sub hPi (hχi i hi)]
    have h5 := hpart i hi
    have e5 : (1 - ε i) * ∫ x, P x ∂μ = ∫ x, P x ∂μ - ε i * ∫ x, P x ∂μ := by ring
    rw [e5] at h5
    linarith
  have e4 : (1 - ∑ i ∈ S, ε i) * ∫ x, P x ∂μ = ∫ x, P x ∂μ - ∑ i ∈ S, ε i * ∫ x, P x ∂μ := by
    rw [sub_mul, one_mul, Finset.sum_mul]
  rw [e4]
  linarith

end Mean

/-! ## Section 3. Wilson's weight -/

section Wilson

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A mean from an exponential moment.** If the mean of `exp (θ F)` under Wilson's weight is
    at most `B`, for a `θ > 0`, the mean of `F` is at most `log B / θ`. -/
theorem ymExpect4D_le_log_div_of_exp_moment {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    {θ B : ℝ} (hθ : 0 < θ)
    (hmom : ymExpect4D G s β N (fun U ↦ Real.exp (θ * F U)) ≤ B) :
    ymExpect4D G s β N F ≤ Real.log B / θ := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ymExpect4D G s β N F := ⟨_, rfl⟩
  have hWF : ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N) =
      m * wilsonPartition4D G s β N := by
    rw [hm]
    unfold ymExpect4D
    rw [div_mul_cancel₀ _ hZ.ne']
  have hi1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U)
      (linkHaar4D G N) :=
    (hcW.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * Real.exp (θ * F U))
      (linkHaar4D G N) :=
    (hcW.mul (Real.continuous_exp.comp (continuous_const.mul hF))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Link4D N → G, Real.exp (θ * m) * ((1 - θ * m) * wilsonBoltzmann4D s β U +
      θ * (wilsonBoltzmann4D s β U * F U)) ≤ wilsonBoltzmann4D s β U * Real.exp (θ * F U) := by
    intro U
    have hW : 0 ≤ wilsonBoltzmann4D s β U := (wilsonBoltzmann4D_pos s β U).le
    have h1 : θ * F U - θ * m + 1 ≤ Real.exp (θ * F U - θ * m) := Real.add_one_le_exp _
    have h2 : Real.exp (θ * F U) = Real.exp (θ * m) * Real.exp (θ * F U - θ * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hW (Real.exp_pos (θ * m)).le)
    rw [h2]
    calc Real.exp (θ * m) * ((1 - θ * m) * wilsonBoltzmann4D s β U +
          θ * (wilsonBoltzmann4D s β U * F U))
        = wilsonBoltzmann4D s β U * Real.exp (θ * m) * (θ * F U - θ * m + 1) := by ring
      _ ≤ wilsonBoltzmann4D s β U * Real.exp (θ * m) * Real.exp (θ * F U - θ * m) := h3
      _ = wilsonBoltzmann4D s β U * (Real.exp (θ * m) * Real.exp (θ * F U - θ * m)) := by ring
  have hint : ∫ U, Real.exp (θ * m) * ((1 - θ * m) * wilsonBoltzmann4D s β U +
        θ * (wilsonBoltzmann4D s β U * F U)) ∂(linkHaar4D G N) ≤
      ∫ U, wilsonBoltzmann4D s β U * Real.exp (θ * F U) ∂(linkHaar4D G N) :=
    integral_mono (((hi1.const_mul (1 - θ * m)).add (hi2.const_mul θ)).const_mul
      (Real.exp (θ * m))) hi3 hpt
  have hZdef : ∫ U, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) = wilsonPartition4D G s β N := rfl
  rw [integral_const_mul, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul, hWF, hZdef] at hint
  have hint' : Real.exp (θ * m) * wilsonPartition4D G s β N ≤
      ∫ U, wilsonBoltzmann4D s β U * Real.exp (θ * F U) ∂(linkHaar4D G N) :=
    calc Real.exp (θ * m) * wilsonPartition4D G s β N
        = Real.exp (θ * m) * ((1 - θ * m) * wilsonPartition4D G s β N +
            θ * (m * wilsonPartition4D G s β N)) := by ring
      _ ≤ ∫ U, wilsonBoltzmann4D s β U * Real.exp (θ * F U) ∂(linkHaar4D G N) := hint
  have hE : Real.exp (θ * m) ≤ ymExpect4D G s β N (fun U ↦ Real.exp (θ * F U)) := by
    unfold ymExpect4D
    rw [le_div_iff₀ hZ]
    exact hint'
  have hB : Real.exp (θ * m) ≤ B := hE.trans hmom
  have hlog : θ * m ≤ Real.log B := by
    have h := Real.log_le_log (Real.exp_pos (θ * m)) hB
    rwa [Real.log_exp] at h
  rw [← hm, le_div_iff₀ hθ, mul_comm]
  exact hlog

/-- The total deficit of a configuration at the level `s₁`: the sum over the squares of
    `s₁ - s (U_p)`. -/
def totalDeficit {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (s₁ : ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, (s₁ - s (plaquetteHolonomy4D U p))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_totalDeficit {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (s₁ : ℝ) :
    Continuous (totalDeficit s s₁ : (Link4D N → G) → ℝ) := by
  unfold totalDeficit
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem totalDeficit_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} {s₁ : ℝ}
    (hmax : ∀ g, s g ≤ s₁) (U : Link4D N → G) : 0 ≤ totalDeficit s s₁ U := by
  unfold totalDeficit
  exact Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hmax _)

/-- **The mean of the total deficit.** If the exponential moment at `θ > 0` of the deficit of
    every square is at most `B`, the integral of the total deficit against Wilson's weight is
    at most the number of squares times `log B / θ` times the total. -/
theorem integral_totalDeficit_mul_wilson_le {s : G → ℝ} (hs : Continuous s) (s₁ β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {θ B : ℝ} (hθ : 0 < θ)
    (hmom : ∀ p : Plaquette4D N, ymExpect4D G s β N
      (fun U ↦ Real.exp (θ * (s₁ - s (plaquetteHolonomy4D U p)))) ≤ B) :
    ∫ U, totalDeficit s s₁ U * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) ≤
      (Fintype.card (Plaquette4D N) : ℝ) * (Real.log B / θ) * wilsonPartition4D G s β N := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hcF : ∀ p : Plaquette4D N,
      Continuous (fun U : Link4D N → G ↦ s₁ - s (plaquetteHolonomy4D U p)) :=
    fun p ↦ continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hip : ∀ p : Plaquette4D N, Integrable (fun U : Link4D N → G ↦
      (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    fun p ↦ ((hcF p).mul hcW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ p : Plaquette4D N,
      ∫ U, (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) ≤
        Real.log B / θ * wilsonPartition4D G s β N := by
    intro p
    have h := ymExpect4D_le_log_div_of_exp_moment hs β (hcF p) hθ (hmom p)
    unfold ymExpect4D at h
    rw [div_le_iff₀ hZ] at h
    calc ∫ U, (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U ∂(linkHaar4D G N)
        = ∫ U, wilsonBoltzmann4D s β U * (s₁ - s (plaquetteHolonomy4D U p))
            ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_comm _ _)
      _ ≤ Real.log B / θ * wilsonPartition4D G s β N := h
  have e : (fun U : Link4D N → G ↦ totalDeficit s s₁ U * wilsonBoltzmann4D s β U) =
      fun U ↦ ∑ p : Plaquette4D N,
        (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U := by
    funext U
    unfold totalDeficit
    rw [Finset.sum_mul]
  have hsum : ∫ U, totalDeficit s s₁ U * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) =
      ∑ p : Plaquette4D N, ∫ U, (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G N) := by
    rw [e]
    exact integral_finsetSum _ fun p _ ↦ hip p
  rw [hsum]
  calc ∑ p : Plaquette4D N, ∫ U, (s₁ - s (plaquetteHolonomy4D U p)) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G N)
      ≤ ∑ _p : Plaquette4D N, Real.log B / θ * wilsonPartition4D G s β N :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (Fintype.card (Plaquette4D N) : ℝ) * (Real.log B / θ) * wilsonPartition4D G s β N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The part of the total of Wilson's weight that the cut-off of the total deficit keeps.**
    If the exponential moment at `θ > 0` of the deficit of every square is at most `B`, then
    for every level `t > 0`, with `m = (number of squares) * log B / θ`:
    `(1 - m / t) * Z ≤ ∫ max 0 (1 - D / t) * W`, `D` the total deficit. -/
theorem wilson_energyCut_part {s : G → ℝ} (hs : Continuous s) (s₁ β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {θ B t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hmom : ∀ p : Plaquette4D N, ymExpect4D G s β N
      (fun U ↦ Real.exp (θ * (s₁ - s (plaquetteHolonomy4D U p)))) ≤ B) :
    (1 - (Fintype.card (Plaquette4D N) : ℝ) * (Real.log B / θ) / t) *
        wilsonPartition4D G s β N ≤
      ∫ U, energyCut t (totalDeficit s s₁ U) * wilsonBoltzmann4D s β U ∂(linkHaar4D G N) := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hcD : Continuous (totalDeficit s s₁ : (Link4D N → G) → ℝ) :=
    continuous_totalDeficit hs s₁
  have hi1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U : Link4D N → G ↦ totalDeficit s s₁ U * wilsonBoltzmann4D s β U)
      (linkHaar4D G N) :=
    (hcD.mul hcW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun U : Link4D N → G ↦
      energyCut t (totalDeficit s s₁ U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    (((continuous_energyCut t).comp hcD).mul hcW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact one_sub_mul_integral_le_integral_energyCut (linkHaar4D G N)
    (P := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (E := totalDeficit s s₁)
    (fun U ↦ (wilsonBoltzmann4D_pos s β U).le) hi1 hi2 ht hi3
    (integral_totalDeficit_mul_wilson_le hs s₁ β hθ hmom)

/-- **The same for every compact connected simple Lie group**, with its plaquette function, on
    every box of four even sides at every `β ≥ 1`: the exponential moment of the deficit of one
    square at `θ = β` is at most `carrierRateConst d * β ^ (d * d * 16)`, `d` the dimension of
    the representation. -/
theorem simple_wilson_energyCut_part (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β t : ℝ} (hβ : 1 ≤ β) (ht : 0 < t) :
    (1 - (Fintype.card (Plaquette4D N) : ℝ) *
          (Real.log (carrierRateConst L.repDim * β ^ (L.repDim * L.repDim * 16)) / β) / t) *
        wilsonPartition4D G L.carrier.wilsonPlaq β N ≤
      ∫ U, energyCut t (totalDeficit L.carrier.wilsonPlaq (L.repDim : ℝ) U) *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U ∂(linkHaar4D G N) :=
  wilson_energyCut_part L.carrier.continuous_wilsonPlaq (L.repDim : ℝ) β
    (lt_of_lt_of_le one_pos hβ) ht
    (fun p ↦ simple_exp_plaquette_deficit_le_evenBox L n hN hβ
      (le_trans zero_le_one hβ) le_rfl p)

/-! ## Section 4. The step with the two cut-off parts in place -/

/-- **The step of the comparison with cut-offs of two energies.** Let `K_h, K_f` be continuous
    block kernels `≥ 0` of unit integral from the two boxes of the side `2N` to those of the
    side `N`. Let `E_h ≥ 0` be a continuous energy of the configurations of the half box
    whose integral against the coarse weight of the side `2N` at `y'` is at most `m_h` times
    the total, and let the exponential moment at `θ > 0` of the deficit of every square of the
    full box of the side `N` at `y` be at most `B`. If, for levels `t_h > m_h` and
    `t_f > (number of squares) * log B / θ`, the bound
    `decoration_h V ^ 2 ≤ exp c * decoration_f V'` holds wherever `E_h V < t_h` and the total
    deficit of `V'` is below `t_f`, then the comparison of the side `2N` at `y'` is at most the
    comparison of the side `N` at `y` plus
    `c + 2 log (t_h / (t_h - m_h)) - log (1 - (number of squares) * (log B / θ) / t_f)`. -/
theorem comparison_step_le_of_energy_cutoffs {s : G → ℝ} (hs : Continuous s) {s₁ : ℝ}
    (hmax : ∀ g, s g ≤ s₁) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V) (hKf0 : ∀ U V, 0 ≤ Kf U V)
    {Eh : (Link4D (boxHalf4D N) → G) → ℝ} (hEhc : Continuous Eh) (hEh0 : ∀ V, 0 ≤ Eh V)
    {mh th tf θ B c : ℝ} (hth : 0 < th) (hmh : mh < th)
    (hmeanh : ∫ V, Eh V * coarseBoltzmann4D G Kh s y' V ∂(linkHaar4D G (boxHalf4D N)) ≤
      mh * wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hθ : 0 < θ)
    (hmom : ∀ p : Plaquette4D (boxFull4D N), ymExpect4D G s y (boxFull4D N)
      (fun U ↦ Real.exp (θ * (s₁ - s (plaquetteHolonomy4D U p)))) ≤ B)
    (htf : 0 < tf)
    (hmf : (Fintype.card (Plaquette4D (boxFull4D N)) : ℝ) * (Real.log B / θ) < tf)
    (hP : ∀ V V', Eh V < th → totalDeficit s s₁ V' < tf →
      decoration G Kh s y' y V ^ 2 ≤ Real.exp c * decoration G Kf s y' y V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (c + 2 * Real.log (th / (th - mh)) -
        Real.log (1 - (Fintype.card (Plaquette4D (boxFull4D N)) : ℝ) *
          (Real.log B / θ) / tf)) := by
  have hcWh : Continuous (wilsonBoltzmann4D s y : (Link4D (boxHalf4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hcWf : Continuous (wilsonBoltzmann4D s y : (Link4D (boxFull4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hCh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hcDf : Continuous (totalDeficit s s₁ : (Link4D (boxFull4D N) → G) → ℝ) :=
    continuous_totalDeficit hs s₁
  have hχh : Continuous fun V : Link4D (boxHalf4D N) → G ↦ energyCut th (Eh V) :=
    (continuous_energyCut th).comp hEhc
  have hχf : Continuous fun V : Link4D (boxFull4D N) → G ↦
      energyCut tf (totalDeficit s s₁ V) := (continuous_energyCut tf).comp hcDf
  have ePh : (fun V : Link4D (boxHalf4D N) → G ↦
      wilsonBoltzmann4D s y V * decoration G Kh s y' y V) = coarseBoltzmann4D G Kh s y' := by
    funext V
    exact wilson_mul_decoration G Kh s y' y V
  have ePf : (fun V : Link4D (boxFull4D N) → G ↦
      wilsonBoltzmann4D s y V * decoration G Kf s y' y V) = coarseBoltzmann4D G Kf s y' := by
    funext V
    exact wilson_mul_decoration G Kf s y' y V
  have hIh : ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V
      ∂(linkHaar4D G (boxHalf4D N)) = wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    integral_wilson_mul_decoration hKh hKhn hs y' y
  have hIf : ∫ V, wilsonBoltzmann4D s y V * decoration G Kf s y' y V
      ∂(linkHaar4D G (boxFull4D N)) = wilsonPartition4D G s y' (boxFull4D (2 * N)) :=
    integral_wilson_mul_decoration hKf hKfn hs y' y
  have hρf0 : ∀ V, 0 ≤ decoration G Kf s y' y V := by
    intro V
    unfold decoration
    exact div_nonneg (coarseBoltzmann4D_nonneg hKf0 s y' V) (wilsonBoltzmann4D_pos s y V).le
  have hi1 : Integrable (fun V : Link4D (boxHalf4D N) → G ↦
      energyCut th (Eh V) * wilsonBoltzmann4D s y V) (linkHaar4D G (boxHalf4D N)) :=
    (hχh.mul hcWh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link4D (boxHalf4D N) → G ↦ energyCut th (Eh V) *
      (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) (linkHaar4D G (boxHalf4D N)) := by
    have h : (fun V : Link4D (boxHalf4D N) → G ↦ energyCut th (Eh V) *
        (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) =
        fun V ↦ energyCut th (Eh V) * coarseBoltzmann4D G Kh s y' V := by
      funext V
      rw [wilson_mul_decoration G Kh s y' y V]
    rw [h]
    exact (hχh.mul hCh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun V : Link4D (boxFull4D N) → G ↦
      energyCut tf (totalDeficit s s₁ V) * wilsonBoltzmann4D s y V)
      (linkHaar4D G (boxFull4D N)) :=
    (hχf.mul hcWf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun V : Link4D (boxFull4D N) → G ↦ energyCut tf (totalDeficit s s₁ V) *
      (wilsonBoltzmann4D s y V * decoration G Kf s y' y V)) (linkHaar4D G (boxFull4D N)) := by
    have h : (fun V : Link4D (boxFull4D N) → G ↦ energyCut tf (totalDeficit s s₁ V) *
        (wilsonBoltzmann4D s y V * decoration G Kf s y' y V)) =
        fun V ↦ energyCut tf (totalDeficit s s₁ V) * coarseBoltzmann4D G Kf s y' V := by
      funext V
      rw [wilson_mul_decoration G Kf s y' y V]
    rw [h]
    exact (hχf.mul hCf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiPh : Integrable (fun V : Link4D (boxHalf4D N) → G ↦
      wilsonBoltzmann4D s y V * decoration G Kh s y' y V) (linkHaar4D G (boxHalf4D N)) := by
    rw [ePh]
    exact hCh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiEPh : Integrable (fun V : Link4D (boxHalf4D N) → G ↦
      Eh V * (wilsonBoltzmann4D s y V * decoration G Kh s y' y V))
      (linkHaar4D G (boxHalf4D N)) := by
    have h : (fun V : Link4D (boxHalf4D N) → G ↦
        Eh V * (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) =
        fun V ↦ Eh V * coarseBoltzmann4D G Kh s y' V := by
      funext V
      rw [wilson_mul_decoration G Kh s y' y V]
    rw [h]
    exact (hEhc.mul hCh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeanh' : ∫ V, Eh V * (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)
      ∂(linkHaar4D G (boxHalf4D N)) ≤
      mh * ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V
        ∂(linkHaar4D G (boxHalf4D N)) := by
    rw [hIh]
    have h : (fun V : Link4D (boxHalf4D N) → G ↦
        Eh V * (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) =
        fun V ↦ Eh V * coarseBoltzmann4D G Kh s y' V := by
      funext V
      rw [wilson_mul_decoration G Kh s y' y V]
    rw [h]
    exact hmeanh
  have hbadh := integral_le_mul_integral_energyCut (linkHaar4D G (boxHalf4D N))
    (P := fun V : Link4D (boxHalf4D N) → G ↦
      wilsonBoltzmann4D s y V * decoration G Kh s y' y V) (E := Eh)
    (fun V ↦ by
      rw [wilson_mul_decoration G Kh s y' y V]
      exact coarseBoltzmann4D_nonneg hKh0 s y' V)
    hiPh hiEPh hth hmh hi2 hmeanh'
  have hbadf := wilson_energyCut_part hs s₁ y (N := boxFull4D N) hθ htf hmom
  have hεf : (Fintype.card (Plaquette4D (boxFull4D N)) : ℝ) * (Real.log B / θ) / tf < 1 :=
    (div_lt_one htf).mpr hmf
  have hch : 0 < th / (th - mh) := div_pos hth (by linarith)
  exact comparison_step_le_of_cutoffs hs hy hy' N (linkHaar4D G (boxHalf4D N))
    (linkHaar4D G (boxFull4D N))
    (fun V ↦ (wilsonBoltzmann4D_pos s y V).le) (fun V ↦ (wilsonBoltzmann4D_pos s y V).le)
    hρf0
    (fun V ↦ energyCut_nonneg th (Eh V)) (fun V ↦ energyCut_le_one hth (hEh0 V))
    (fun V ↦ energyCut_nonneg tf (totalDeficit s s₁ V))
    (fun V ↦ energyCut_le_one htf (totalDeficit_nonneg hmax V))
    rfl rfl hIh hIf hi1 hi2 hi3 hi4 hch hεf hbadh hbadf
    (fun V V' hV hV' ↦ hP V V' (lt_of_energyCut_ne_zero hth hV)
      (lt_of_energyCut_ne_zero htf hV'))

/-! ## Section 5. The exponential cut-off of the deficit of a class of squares -/

/-- The deficit of a class of squares: the sum over the sites of `Y` of `s 1 - s (U_p)` at the
    squares of the plane `(a, b)`. -/
def classDeficit {N : Fin 4 → ℕ} (s : G → ℝ) (a b : Fin 4) (hab : a < b)
    (Y : Finset (Site4D N)) (U : Link4D N → G) : ℝ :=
  ∑ y ∈ Y, (s 1 - plaqVal s a b hab U y)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_classDeficit {N : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a b : Fin 4)
    (hab : a < b) (Y : Finset (Site4D N)) :
    Continuous (classDeficit s a b hab Y : (Link4D N → G) → ℝ) := by
  unfold classDeficit plaqVal
  exact continuous_finsetSum _ fun y _ ↦
    continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G (y, ⟨(a, b), hab⟩)))

/-- **The exponential moment of the deficit of a class of squares.** On a box whose four half
    sides are even, for a plane `(a, b)`, a permutation `σ` of the axes with `σ 1 = a`,
    `σ 0 = b`, and a set `Y` of sites whose coordinates `σ 2`, `σ 3` have the parities `e₂`,
    `e₃`: the integral of `exp (θ D_Y)` against Wilson's weight, `0 ≤ θ ≤ β`, is at most the
    one-square constant to the power of the number of sites of `Y`, times the total. -/
theorem integral_exp_classDeficit_mul_wilson_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂ ∧ (y (σ 3)).val % 2 = e₃) :
    ∫ U, Real.exp (θ * classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G N) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
        wilsonPartition4D G s β N := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have h := ymExpect4D_planeClass_set_exp_deficit_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W
    hm hθ0 hθβ hab σ hσ1 hσ0 he₂ he₃ Y hY
  unfold ymExpect4D at h
  rw [div_le_iff₀ hZ] at h
  calc ∫ U, Real.exp (θ * classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G N)
      = ∫ U, wilsonBoltzmann4D s β U * ∏ y ∈ Y, Real.exp (θ * (s 1 - plaqVal s a b hab U y))
          ∂(linkHaar4D G N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
          change Real.exp (θ * classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U =
            wilsonBoltzmann4D s β U * ∏ y ∈ Y, Real.exp (θ * (s 1 - plaqVal s a b hab U y))
          unfold classDeficit
          rw [Finset.mul_sum, Real.exp_sum, mul_comm])
    _ ≤ ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
          wilsonPartition4D G s β N := h

/-- **The part of the total of Wilson's weight that the exponential cut-off of the deficit of a
    class of squares keeps.** With the hypotheses before and a level `t`:
    `(1 - K ^ (number of sites of Y) * exp (-(θ t))) * Z ≤ ∫ max 0 (1 - exp (θ (D_Y - t))) * W`,
    `K` the one-square constant. -/
theorem wilson_class_expCut_part {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂ ∧ (y (σ 3)).val % 2 = e₃) (t : ℝ) :
    (1 - ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^ Y.card *
        Real.exp (-(θ * t))) * wilsonPartition4D G s β N ≤
      ∫ U, expCut θ t (classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U
        ∂(linkHaar4D G N) := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hcD : Continuous (classDeficit s a b hab Y : (Link4D N → G) → ℝ) :=
    continuous_classDeficit hs a b hab Y
  have hi1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U : Link4D N → G ↦
      Real.exp (θ * classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    ((Real.continuous_exp.comp (continuous_const.mul hcD)).mul
      hcW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun U : Link4D N → G ↦
      expCut θ t (classDeficit s a b hab Y U) * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    (((continuous_expCut θ t).comp hcD).mul hcW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact one_sub_mul_integral_le_integral_expCut (linkHaar4D G N)
    (P := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (E := classDeficit s a b hab Y)
    (fun U ↦ (wilsonBoltzmann4D_pos s β U).le) hi1 hi2 hi3
    (integral_exp_classDeficit_mul_wilson_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm
      hθ0 hθβ hab σ hσ1 hσ0 he₂ he₃ Y hY)

/-- **The product of the exponential cut-offs of finitely many classes of squares.** For
    classes `i` of a finite index type, each a plane `(a_i, b_i)` with its permutation, its two
    parities and its set `Y_i` of sites, and levels `t_i`: the product of the cut-offs keeps the
    part `1 - ∑_i K ^ (number of sites of Y_i) * exp (-(θ t_i))` of the total of Wilson's
    weight. -/
theorem wilson_classes_expCut_part {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) {ι : Type*} [Fintype ι]
    (a b : ι → Fin 4) (hab : ∀ i, a i < b i) (σ : ι → Equiv.Perm (Fin 4))
    (hσ1 : ∀ i, σ i 1 = a i) (hσ0 : ∀ i, σ i 0 = b i) (e₂ e₃ : ι → ℕ)
    (he₂ : ∀ i, e₂ i < 2) (he₃ : ∀ i, e₃ i < 2) (Y : ι → Finset (Site4D N))
    (hY : ∀ i, ∀ y ∈ Y i, (y (σ i 2)).val % 2 = e₂ i ∧ (y (σ i 3)).val % 2 = e₃ i)
    (t : ι → ℝ) :
    (1 - ∑ i, ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^
        (Y i).card * Real.exp (-(θ * t i))) * wilsonPartition4D G s β N ≤
      ∫ U, (∏ i, expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) U)) *
        wilsonBoltzmann4D s β U ∂(linkHaar4D G N) := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hcχ : ∀ i, Continuous fun U : Link4D N → G ↦
      expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) U) :=
    fun i ↦ (continuous_expCut θ (t i)).comp (continuous_classDeficit hs (a i) (b i) (hab i) (Y i))
  have hi1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod : Integrable (fun U : Link4D N → G ↦
      (∏ i, expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) U)) *
        wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    ((continuous_finsetProd _ fun i _ ↦ hcχ i).mul hcW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact one_sub_sum_mul_integral_le_integral_prod (linkHaar4D G N) Finset.univ
    (P := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U)
    (χ := fun i U ↦ expCut θ (t i) (classDeficit s (a i) (b i) (hab i) (Y i) U))
    (fun U ↦ (wilsonBoltzmann4D_pos s β U).le) hi1
    (fun i _ U ↦ expCut_nonneg _ _ _) (fun i _ U ↦ expCut_le_one _ _ _)
    (fun i _ ↦ ((hcχ i).mul hcW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hprod
    (fun i _ ↦ wilson_class_expCut_part n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hθ0 hθβ
      (hab i) (σ i) (hσ1 i) (hσ0 i) (he₂ i) (he₃ i) (Y i) (hY i) (t i))

end Wilson

end

end Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D
