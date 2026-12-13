/-
  Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
  Part (d1) of the rung tool at EVERY rung, second half: the ladder's weight is unchanged by
  the translations; the kernel of the Hessian form with a weight is invariant under the
  translations of the coarse torus; on the profiles of one direction the second derivative of
  the integrated slice is the total of the kernel times the squared norm minus half the
  kernel-weighted squared increments, at every rung of the ladder.
-/
import Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

set_option linter.style.header false

/-!
# The profile form of the integrated slice at every rung of the ladder

* `PFE0` (`stepStapledWeight_shiftConfig`, `iterStapledWeight_shiftConfig`,
  `iterStapledBoltzmann4D_shiftConfig`). THE LADDER'S WEIGHT IS UNCHANGED BY THE TRANSLATIONS,
  after any number of rungs.
* `PFE1` (`softFibreMean_weight_unit_shiftConfig`, `hessKernelW_translation`). With a weight
  that is unchanged by the doubled shifts of the fine field, the kernel of the Hessian form
  is invariant under the translations of the coarse torus.
* `PFE2` (`hessFormW_profileField`,
  `hessFormW_profileField_eq_total_sub_half_increments`,
  `abs_hessKernelW_total_mul_circleSecondMoment_le`,
  `hasDerivAt_ray_force_mean_weight_profileField`). THE SECOND DERIVATIVE OF THE INTEGRATED
  SLICE ON A PROFILE OF ONE DIRECTION, WITH A WEIGHT, and the bound of the coefficient of the
  squared norm by the second moment of the kernel.
* `PFE3` (`hessFormW_profileField_ladder`, `abs_hessKernelW_total_ladder`,
  `hasDerivAt_ray_force_mean_profileField_ladder`). AT EVERY RUNG OF THE LADDER, with the
  ladder's effective weight after `r` rungs, with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

noncomputable section

/-! ## Section 0 (`PFE0`). The ladder's weight is unchanged by the translations -/

/-- **`PFE0` (`stepStapledWeight_shiftConfig`).** One rung carries a weight that is unchanged
    by the translations of the fine torus to a weight that is unchanged by the translations
    of the coarse torus. -/
theorem stepStapledWeight_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ}
    (hW_shift : ∀ (u : Site4D Nf) (U : Link4D Nf → G), W (shiftConfig u U) = W U)
    (v : Site4D Nc) (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W (shiftConfig v V) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  unfold stepStapledWeight
  have hmp := Peristrophe.measurePreserving_shiftConfig (G := G) (N := Nf)
    (dblSite4D (Nf := Nf) v)
  conv_lhs =>
    rw [← hmp.map_eq,
      (Peristrophe.shiftConfig (G := G)
        (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [stapledBlockKer_shift_covariant G hNf s a v U V, hW_shift]

/-- **`PFE0` (`iterStapledWeight_shiftConfig`).** After any number of rungs. -/
theorem iterStapledWeight_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ},
      (∀ (u : Site4D (scaleBox4D r Nc)) (U : Link4D (scaleBox4D r Nc) → G),
        W (shiftConfig u U) = W U) →
      ∀ (v : Site4D Nc) (V : Link4D Nc → G),
        iterStapledWeight G s aSeq Nc r W (shiftConfig v V) =
          iterStapledWeight G s aSeq Nc r W V
  | 0, _, hW, v, V => hW v V
  | r + 1, _, hW, v, V =>
    iterStapledWeight_shiftConfig G s aSeq Nc r
      (fun u_m V_m ↦ stepStapledWeight_shiftConfig G (fun _ ↦ rfl) s (aSeq r) hW u_m V_m)
      v V

/-- **`PFE0` (`iterStapledBoltzmann4D_shiftConfig`).** THE LADDER'S EFFECTIVE WEIGHT IS
    UNCHANGED BY THE TRANSLATIONS of its torus, after any number of rungs. -/
theorem iterStapledBoltzmann4D_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (v : Site4D Nc) (V : Link4D Nc → G) :
    iterStapledBoltzmann4D G s aSeq β₀ Nc r (shiftConfig v V) =
      iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
  iterStapledWeight_shiftConfig G s aSeq Nc r
    (fun u U ↦ Peristrophe.wilsonBoltzmann4D_shiftConfig s β₀ u U) v V

/-! ## Section 1 (`PFE1`). The translations of the kernel with a weight -/

/-- **`PFE1` (`softFibreMean_weight_unit_shiftConfig`).** With a weight that is unchanged by
    the doubled shifts, the fibre at the unit coarse field is invariant under the doubled
    shifts of the fine field. -/
theorem softFibreMean_weight_unit_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ}
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (v : Site4D Nc) (F : (Link4D Nf → G) → ℝ) :
    softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦ F (shiftConfig (dblSite4D (Nf := Nf) v) U)) =
      softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) F := by
  have hκ : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (shiftConfig (dblSite4D (Nf := Nf) v) U) (fun _ ↦ 1) =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) := fun U ↦ by
    have h := stapledBlockKer_shift_covariant G hNf s a v U (fun _ : Link4D Nc ↦ (1 : G))
    rw [shiftConfig_const_one] at h
    exact h
  have hnum : ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          F (shiftConfig (dblSite4D (Nf := Nf) v) U)) =
      ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U) := by
    have h := Peristrophe.ymExpect4D_shiftConfig (G := G) s β (dblSite4D (Nf := Nf) v)
      (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U)
    rw [← h]
    congr 1
    funext U
    change ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        F (shiftConfig (dblSite4D (Nf := Nf) v) U) =
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (shiftConfig (dblSite4D (Nf := Nf) v) U) (fun _ ↦ 1) *
        F (shiftConfig (dblSite4D (Nf := Nf) v) U)
    rw [hκ U, hω_shift v U]
  change ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          F (shiftConfig (dblSite4D (Nf := Nf) v) U)) /
      ymExpect4D G s β Nf
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) =
    ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U) /
      ymExpect4D G s β Nf
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
  rw [hnum]

/-- **`PFE1` (`hessKernelW_translation`).** THE KERNEL OF THE HESSIAN FORM WITH A WEIGHT IS
    INVARIANT UNDER THE TRANSLATIONS of the coarse torus, for a weight that is unchanged by
    the doubled shifts. -/
theorem hessKernelW_translation (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ}
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (v x y : Site4D Nc) (μ ν : Fin 4) :
    hessKernelW G a β Nf ω R (x + v, μ) (y + v, ν) =
      hessKernelW G a β Nf ω R (x, μ) (y, ν) := by
  rw [hessKernelW_eq, hessKernelW_eq]
  have h11 := softFibreMean_weight_unit_shiftConfig G (Nf := Nf) hNf s a β hω_shift v
    (fun U ↦ stapledLinkAct R.s₁ a U (x + v, μ) 1 * stapledLinkAct R.s₁ a U (y + v, ν) 1)
  have h1x := softFibreMean_weight_unit_shiftConfig G (Nf := Nf) hNf s a β hω_shift v
    (fun U ↦ stapledLinkAct R.s₁ a U (x + v, μ) 1)
  have h1y := softFibreMean_weight_unit_shiftConfig G (Nf := Nf) hNf s a β hω_shift v
    (fun U ↦ stapledLinkAct R.s₁ a U (y + v, ν) 1)
  have h2y := softFibreMean_weight_unit_shiftConfig G (Nf := Nf) hNf s a β hω_shift v
    (fun U ↦ stapledLinkAct R.s₂ a U (y + v, ν) 1)
  simp only [stapledLinkAct_shiftConfig hNf] at h11 h1x h1y h2y
  have hiff : ((y + v, ν) : Link4D Nc) = (x + v, μ) ↔ ((y, ν) : Link4D Nc) = (x, μ) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
  rw [← h11, ← h1x, ← h1y, ← h2y]
  simp only [hiff]

/-! ## Section 2 (`PFE2`). The second derivative on the profiles of one direction -/

/-- **`PFE2` (`hessFormW_profileField`).** On a profile of one direction the Hessian form with
    a weight is the form of its kernel on the links of that direction. -/
theorem hessFormW_profileField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (R : OneParamRegular G s)
    (μ : Fin 4) (u : Site4D Nc → ℝ) :
    hessFormW G a β Nf ω R (profileField μ u) (profileField μ u) =
      dirForm (hessKernelW G a β Nf ω R) μ u := by
  have hBμ : ∀ x : Site4D Nc, profileField μ u (x, μ) = u x := fun x ↦ by
    simp [profileField]
  have hBν : ∀ (x : Site4D Nc) (ν : Fin 4), ν ≠ μ → profileField μ u (x, ν) = 0 :=
    fun x ν hν ↦ by simp [profileField, hν]
  rw [hessFormW_eq_sum_hessKernelW G hs a β hω R]
  unfold dirForm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · rw [hBμ x, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · rw [hBμ y]
      ring
    · intro ν _ hν
      rw [hBν y ν hν, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  · intro ν _ hν
    rw [hBν x ν hν, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ μ) h

/-- **`PFE2` (`hessFormW_profileField_eq_total_sub_half_increments`).** THE SECOND DERIVATIVE
    OF THE INTEGRATED SLICE ON A PROFILE OF ONE DIRECTION, WITH A WEIGHT: the total of the
    kernel of that direction times the squared norm of the profile, minus half the
    kernel-weighted squared increments of the profile. -/
theorem hessFormW_profileField_eq_total_sub_half_increments (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) (u : Site4D Nc → ℝ) :
    hessFormW G a β Nf ω R (profileField μ u) (profileField μ u) =
      (∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 := by
  rw [hessFormW_profileField G hs a β hω R μ u]
  exact dirForm_eq_total_mul_sq_sub_half_increments (hessKernelW G a β Nf ω R)
    (fun z x y μ ν ↦ hessKernelW_translation G hNf a β hω_shift R z x y μ ν) μ u

/-- **`PFE2` (`abs_hessKernelW_total_mul_circleSecondMoment_le`).** THE BOUND OF THE
    COEFFICIENT OF THE SQUARED NORM, WITH A WEIGHT: the total of the kernel of one direction,
    times the second moment of the centred coordinate on the circle, is at most the side
    times the second moment of the absolute kernel along its direction. -/
theorem abs_hessKernelW_total_mul_circleSecondMoment_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) :
    |∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z| *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2 ≤
      (Nc μ : ℝ) * ∑ z : Site4D Nc,
        |dirKernel (hessKernelW G a β Nf ω R) μ z| * centredCoord (z μ) ^ 2 :=
  abs_total_mul_circleSecondMoment_le (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e') μ

/-- **`PFE2` (`hasDerivAt_ray_force_mean_weight_profileField`).** Along the ray of a profile of
    one direction, the first derivative of the integrated slice with a weight has at `0` the
    derivative given by the total of the kernel and the kernel-weighted squared increments. -/
theorem hasDerivAt_ray_force_mean_weight_profileField (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) (u : Site4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) (profileField μ u) τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) (profileField μ u)
          (profileField μ u) τ U))
      ((∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2) 0 :=
  (hasDerivAt_ray_force_mean_weight G (Nf := Nf) hs a β hω hωpos R
    (profileField μ u)).congr_deriv
    (hessFormW_profileField_eq_total_sub_half_increments G hNf hs a β hω hω_shift R μ u)

/-! ## Section 3 (`PFE3`). At every rung of the ladder -/

/-- **`PFE3` (`hessFormW_profileField_ladder`).** PART (d1) ON THE PROFILES AT EVERY RUNG: with
    the ladder's effective weight after `r` rungs as the weight of the fine field, the Hessian
    form of the next integrated slice on a profile of one direction is the total of the
    kernel times the squared norm minus half the kernel-weighted squared increments. -/
theorem hessFormW_profileField_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (μ : Fin 4) (u : Site4D Nc → ℝ) :
    hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R (profileField μ u)
        (profileField μ u) =
      (∑ z : Site4D Nc, dirKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 := by
  obtain ⟨hc, _, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessFormW_profileField_eq_total_sub_half_increments G hNf hs a β hc
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r
      (dblSite4D (Nf := Nf) v) U) R μ u

/-- **`PFE3` (`abs_hessKernelW_total_ladder`).** THE COEFFICIENT OF THE SQUARED NORM AT EVERY
    RUNG is at most the side times the second moment of the absolute kernel along its
    direction, over the second moment of the centred coordinate. -/
theorem abs_hessKernelW_total_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (μ : Fin 4) :
    |∑ z : Site4D Nc, dirKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z| *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2 ≤
      (Nc μ : ℝ) * ∑ z : Site4D Nc,
        |dirKernel (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z| *
          centredCoord (z μ) ^ 2 := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact abs_hessKernelW_total_mul_circleSecondMoment_le G hNf hs hs_conj a β hc hpos hinv R μ

/-- **`PFE3` (`hasDerivAt_ray_force_mean_profileField_ladder`).** THE SECOND DERIVATIVE OF THE
    INTEGRATED SLICE ON A PROFILE, AT EVERY RUNG. -/
theorem hasDerivAt_ray_force_mean_profileField_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ : Fin 4)
    (u : Site4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) (profileField μ u) τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) (profileField μ u)
          (profileField μ u) τ U))
      ((∑ z : Site4D Nc, dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2) 0 := by
  obtain ⟨hc, hpos, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hasDerivAt_ray_force_mean_weight_profileField G hNf hs a β hc hpos
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r
      (dblSite4D (Nf := Nf) v) U) R μ u

end

end Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
