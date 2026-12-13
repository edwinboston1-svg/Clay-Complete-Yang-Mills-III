/-
  Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
  Part (d1) of the rung tool at EVERY rung: the Ward identity, the Gauss law of the fibre, the
  Hessian form and its kernel, with a continuous positive gauge-invariant weight of the fine
  field beside Wilson's weight; read on the ladder's own weight after any number of rungs.
-/
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
import Aperanton.UVMultiscalePolymerDescent4D

set_option linter.style.header false

/-!
# The Hessian of the integrated slice under any gauge-invariant fine weight

Roots 1046, 1048 and 1050 are typed on Wilson's weight of the fine field, the first rung of the
ladder. Below the first rung the fine weight is the ladder's effective weight
`iterStapledBoltzmann4D`, continuous, positive and gauge invariant
(`iterStapledBoltzmann4D_gauge_inv`). Here the same statements hold with any such weight `ω`
beside Wilson's.

* `HEW0` (`ymExpect4D_weight_mul_stapledBlockKer_gaugeTransform4D`,
  `…_oneParamField_sub_gradient`). THE WARD IDENTITY WITH A WEIGHT.
* `HEW1` (`ymExpect4D_weight_mul_stapledBlockKer_mul_gradientForce_eq_zero`). THE GAUSS LAW OF
  THE FIBRE WITH A WEIGHT.
* `HEW2` (`hessFormW`, `hessFormW_gradient_left`, `hasDerivAt_neg_log_ymExpect4D_weight_ray`,
  `hasDerivAt_ray_force_mean_weight`). THE HESSIAN FORM WITH A WEIGHT: gauge-null, and the
  second derivative of the integrated slice along every ray.
* `HEW3` (`hessKernelW`, `hessFormW_eq_sum_hessKernelW`, `hessKernelW_eq`,
  `hessKernelW_gaugeNull`). ITS KERNEL: minus the fibre covariance of two kernel forces, minus
  the fibre mean of the second force on the diagonal; gauge-null.
* `HEW4` (`ymExpect4D_zero_weight_mul_stapledBlockKer_eq_stepStapledWeight`,
  `hessKernelW_gaugeNull_iterStapledBoltzmann4D`). ON THE LADDER: at the coupling `0` the
  weighted mean of the kernel is the ladder's step `stepStapledWeight`, and the kernel of the
  Hessian form is gauge-null with the ladder's weight after ANY number of rungs.
-/

set_option autoImplicit false

namespace Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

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

noncomputable section

/-! ## Section 0 (`HEW0`). The Ward identity with a weight -/

/-- **`HEW0` (`ymExpect4D_weight_mul_stapledBlockKer_gaugeTransform4D`).** THE WARD IDENTITY
    WITH A WEIGHT: Wilson's mean of a gauge-invariant weight of the fine field times the
    stapled kernel at a gauge image of a coarse field is its mean at the field. -/
theorem ymExpect4D_weight_mul_stapledBlockKer_gaugeTransform4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ}
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D g_c V)) =
      ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
  set g : Site4D Nf → G := fineLiftGauge g_c
  have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
  unfold ymExpect4D
  congr 1
  set me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    measurePreserving_gaugeTransform4D G (N := Nf) g
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β (gaugeTransform4D g U) *
      (ω (gaugeTransform4D g U) *
        stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D g_c V)) = _
  rw [← hgc, stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
    wilsonBoltzmann4D_gauge_invariant s hs_conj β g U, hω_inv g U]

/-- **`HEW0` (`ymExpect4D_weight_mul_stapledBlockKer_oneParamField_sub_gradient`).** THE WARD
    IDENTITY WITH A WEIGHT ALONG A ONE-PARAMETER SUBGROUP: the weighted mean of the kernel does
    not change when the lattice gradient of a real site field is subtracted from the real link
    field. -/
theorem ymExpect4D_weight_mul_stapledBlockKer_oneParamField_sub_gradient (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ}
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (φ : Multiplicative ℝ →* G) (lam : Site4D Nc → ℝ) (A : Link4D Nc → ℝ) :
    ymExpect4D G s β Nf (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (oneParamField φ (fun e ↦ A e - (lam (shiftSite4D e.1 e.2) - lam e.1)))) =
      ymExpect4D G s β Nf
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField φ A)) := by
  rw [← gaugeTransform4D_oneParamGauge_oneParamField φ lam A]
  exact ymExpect4D_weight_mul_stapledBlockKer_gaugeTransform4D G hNf hs hs_conj a β hω_inv
    (oneParamGauge φ lam) (oneParamField φ A)

/-! ## Section 1 (`HEW1`). The Gauss law of the fibre with a weight -/

/-- **`HEW1` (`ymExpect4D_weight_mul_stapledBlockKer_mul_gradientForce_eq_zero`).** THE GAUSS
    LAW OF THE FIBRE WITH A WEIGHT: at every real link field `A` and every real site field
    `lam`, the weighted mean of the kernel at the field of `A`, times the sum over the coarse
    links of the lattice gradient of `lam` times the kernel force at that field, is zero. -/
theorem ymExpect4D_weight_mul_stapledBlockKer_mul_gradientForce_eq_zero (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (A : Link4D Nc → ℝ) (lam : Site4D Nc → ℝ) :
    ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A) *
          ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
            stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ)))) = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  -- the direction of the ray: minus the lattice gradient of `lam`
  set B : Link4D Nc → ℝ := fun ℓ ↦ -(lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) with hB
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hD := hasDerivAt_fibreWeight (N := Nf) hs β 1 hκ
    (f := fun τ U ↦ rayExp s a R.φ A B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ A B B τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ A B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ A B B τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ A B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ A B B τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a A B U t) 0
  -- the function is constant: the Ward identity along the subgroup
  have hconst : (fun τ : ℝ ↦ ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ A B τ U))) =
      fun _ ↦ ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A)) := by
    funext τ
    have hfield : (fun ℓ : Link4D Nc ↦ A ℓ + B ℓ * τ) =
        fun e ↦ A e - ((fun x ↦ τ * lam x) (shiftSite4D e.1 e.2) -
          (fun x ↦ τ * lam x) e.1) := by
      funext ℓ
      simp only [hB]
      ring
    have hfun : (fun U : Link4D Nf → G ↦
          ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
            Real.exp (1 * rayExp s a R.φ A B τ U)) =
        fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ A ℓ + B ℓ * τ)) := by
      funext U
      rw [stapledBlockKer_oneParamField_ray G hs a R.φ A B τ U, mul_assoc]
    rw [hfun, hfield]
    exact ymExpect4D_weight_mul_stapledBlockKer_oneParamField_sub_gradient G hNf hs hs_conj a β
      hω_inv R.φ (fun x ↦ τ * lam x) A
  rw [hconst] at hD
  have hzero := (hasDerivAt_const (0 : ℝ) (ymExpect4D G s β Nf (fun U ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A)))).unique hD
  -- read the derivative at `0`
  have hfun0 : (fun U : Link4D Nf → G ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          (Real.exp (1 * rayExp s a R.φ A B 0 U) *
            (1 * weightedForce R.s₁ a R.φ A B B 0 U))) =
      fun U ↦ -(ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A) *
        ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
          stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ)))) := by
    funext U
    have hk := stapledBlockKer_oneParamField_ray G hs a R.φ A B 0 U
    have hfield0 : (fun ℓ : Link4D Nc ↦ A ℓ + B ℓ * 0) = A := by
      funext ℓ
      rw [mul_zero, add_zero]
    rw [hfield0] at hk
    have hforce : weightedForce R.s₁ a R.φ A B B 0 U =
        -∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
          stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ))) := by
      unfold weightedForce
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_zero, add_zero]
      simp only [hB]
      ring
    rw [hk, hforce]
    ring
  rw [hfun0, WilsonTimeSymmetries4D.ymExpect4D_neg] at hzero
  linarith

/-! ## Section 2 (`HEW2`). The Hessian form with a weight -/

/-- **`HEW2` (`hessFormW`).** THE HESSIAN FORM of the integrated slice at the unit coarse
    field, along the subgroup, with the weight `ω` of the fine field beside Wilson's: minus
    the fibre covariance of the kernel forces summed with the weights `X` and `Y`, minus the
    fibre mean of the second forces summed with the weights `X Y`. -/
def hessFormW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) : ℝ :=
  -(softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦ forceSum R.s₁ a X U * forceSum R.s₁ a Y U) -
      softFibreMean G s β
          (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (forceSum (Nf := Nf) R.s₁ a X) *
        softFibreMean G s β
          (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (forceSum (Nf := Nf) R.s₁ a Y)) -
    softFibreMean G s β
      (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))

/-- **`HEW2` (`hessFormW_one`).** With the weight `1` the form is root 1048's. -/
theorem hessFormW_one (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (a β : ℝ) (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    hessFormW G a β Nf (fun _ ↦ 1) R X Y = hessForm G a β Nf R X Y := by
  unfold hessFormW hessForm
  simp only [one_mul]

/-- **`HEW2` (`unitWeightW_ray_zero`).** At `τ = 0` on the ray from the zero field the weight
    of the fibre is `ω` times the block kernel at the unit field. -/
theorem unitWeightW_ray_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (ω : (Link4D Nf → G) → ℝ) (φ : Multiplicative ℝ →* G) (B : Link4D Nc → ℝ) :
    (fun U : Link4D Nf → G ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a φ (fun _ ↦ 0) B 0 U)) =
      fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) := by
  funext U
  rw [rayExp_zero_zero, mul_zero, Real.exp_zero, mul_one]

/-- **`HEW2` (`hessFormW_gradient_left`).** THE HESSIAN FORM WITH A WEIGHT IS GAUGE-NULL:
    against the lattice gradient of every real site field it vanishes, for every real link
    field in the other slot. -/
theorem hessFormW_gradient_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (lam : Site4D Nc → ℝ) (B : Link4D Nc → ℝ) :
    hessFormW G a β Nf ω R (fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) B = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous R.cont_s₂
  set X : Link4D Nc → ℝ := fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1 with hX
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → G,
      0 < ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockKer_pos G hs a U _)
  have hM := hasDerivAt_softFibreMean_moving_observable (N := Nf) hs β 1 hκ hκpos
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U)
    (g1 := fun τ U ↦ weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ X ℓ * B ℓ) τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B X τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₂ a R.φ _ B _ τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B X τ U)
    (fun τ U ↦ abs_weightedForce_le hC2 a R.φ _ B _ τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t)
    (fun t U ↦ hasDerivAt_weightedForce R.φ R.deriv₂ a _ B X U t) 0
  -- the fibre mean is zero at every `τ`: the Gauss law at the field of `τ B`
  have hgauss : (fun τ : ℝ ↦ softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U)) = fun _ ↦ (0 : ℝ) := by
    funext τ
    have hG := ymExpect4D_weight_mul_stapledBlockKer_mul_gradientForce_eq_zero G (Nf := Nf)
      hNf hs hs_conj a β hω hω_inv R (fun ℓ ↦ (0 : ℝ) + B ℓ * τ) lam
    have hfun : (fun U : Link4D Nf → G ↦
          ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
              Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U) *
            weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U) =
        fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)) *
          ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
            stapledLinkAct R.s₁ a U ℓ
              (R.φ (Multiplicative.ofAdd ((0 : ℝ) + B ℓ * τ))) := by
      funext U
      rw [stapledBlockKer_oneParamField_ray G hs a R.φ (fun _ ↦ 0) B τ U,
        ← mul_assoc (ω U)]
      rfl
    change ymExpect4D G s β Nf (fun U ↦
          ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
              Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U) *
            weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U) /
        ymExpect4D G s β Nf (fun U ↦
          ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
            Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U)) = 0
    rw [hfun, hG, zero_div]
  rw [hgauss] at hM
  have hzero := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hM
  -- read the derivative at `0` in the words of the unit fibre
  rw [unitWeightW_ray_zero G s a ω R.φ B] at hzero
  have hf1 : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      forceSum (Nf := Nf) R.s₁ a B :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B B U
  have hg : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X 0 U) =
      forceSum (Nf := Nf) R.s₁ a X :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B X U
  have hg1 : (fun U : Link4D Nf → G ↦
        weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ X ℓ * B ℓ) 0 U) =
      forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * B ℓ) :=
    funext fun U ↦ weightedForce_zero_zero R.s₂ a R.φ B _ U
  have hgf : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X 0 U *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      fun U ↦ forceSum R.s₁ a X U * forceSum R.s₁ a B U := by
    funext U
    rw [weightedForce_zero_zero, weightedForce_zero_zero]
  rw [hf1, hg, hg1, hgf] at hzero
  unfold hessFormW
  linarith

/-- **`HEW2` (`hasDerivAt_neg_log_ymExpect4D_weight_ray`).** THE FIRST DERIVATIVE OF THE
    INTEGRATED SLICE ALONG A RAY, WITH A WEIGHT: `τ ↦ −log` of the weighted mean of the kernel
    at the field of `τ B` has at every `t` the derivative minus the fibre mean, under the
    weight times the kernel at the field of `t B`, of the force along `B`. -/
theorem hasDerivAt_neg_log_ymExpect4D_weight_ray (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (R : OneParamRegular G s) (B : Link4D Nc → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)))))
      (-softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U)) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hD := hasDerivAt_fibreWeight (N := Nf) hs β 1 hκ
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t) t
  have hfun : (fun τ : ℝ ↦ ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)))) =
      fun τ ↦ ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U)) := by
    funext τ
    congr 1
    funext U
    rw [stapledBlockKer_oneParamField_ray G hs a R.φ (fun _ ↦ 0) B τ U, mul_assoc]
  have hZpos : 0 < ymExpect4D G s β Nf (fun U ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U)) :=
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_rayExp hs a R.φ _ B t))))
      (fun U ↦ mul_pos (mul_pos (hωpos U) (stapledBlockKer_pos G hs a U _)) (Real.exp_pos _))
  have hlog := (hD.log hZpos.ne').neg
  have hfun2 : (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ))))) =
      fun τ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))) := by
    funext τ
    rw [congrFun hfun τ]
  rw [hfun2]
  refine hlog.congr_deriv ?_
  have hnum : (fun U : Link4D Nf → G ↦
        ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          (Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U) *
            (1 * weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U))) =
      fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U) *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U := by
    funext U
    ring
  rw [hnum]
  rfl

/-- **`HEW2` (`hasDerivAt_ray_force_mean_weight`).** THE SECOND DERIVATIVE OF THE INTEGRATED
    SLICE ALONG A RAY IS THE HESSIAN FORM, WITH A WEIGHT: the first derivative of
    `hasDerivAt_neg_log_ymExpect4D_weight_ray` has at `0` the derivative `H_ω(B, B)`. -/
theorem hasDerivAt_ray_force_mean_weight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (R : OneParamRegular G s) (B : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U))
      (hessFormW G a β Nf ω R B B) 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous R.cont_s₂
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → G,
      0 < ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockKer_pos G hs a U _)
  have hM := hasDerivAt_softFibreMean_moving_observable (N := Nf) hs β 1 hκ hκpos
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g1 := fun τ U ↦ weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ B ℓ * B ℓ) τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₂ a R.φ _ B _ τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC2 a R.φ _ B _ τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t)
    (fun t U ↦ hasDerivAt_weightedForce R.φ R.deriv₂ a _ B B U t) 0
  refine hM.neg.congr_deriv ?_
  rw [unitWeightW_ray_zero G s a ω R.φ B]
  have hf1 : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      forceSum (Nf := Nf) R.s₁ a B :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B B U
  have hg1 : (fun U : Link4D Nf → G ↦
        weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ B ℓ * B ℓ) 0 U) =
      forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ B ℓ * B ℓ) :=
    funext fun U ↦ weightedForce_zero_zero R.s₂ a R.φ B _ U
  have hgf : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      fun U ↦ forceSum R.s₁ a B U * forceSum R.s₁ a B U := by
    funext U
    rw [weightedForce_zero_zero]
  rw [hf1, hg1, hgf]
  unfold hessFormW
  ring

/-! ## Section 3 (`HEW3`). The kernel of the Hessian form with a weight -/

/-- **`HEW3` (`hessKernelW`).** THE KERNEL OF THE HESSIAN FORM on the pairs of coarse links: the
    form at the two link fields of one link each. -/
def hessKernelW (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (e e' : Link4D Nc) : ℝ :=
  hessFormW G a β Nf ω R (linkDelta e) (linkDelta e')

/-- **`HEW3` (`hessFormW_comm`).** The Hessian form is symmetric. -/
theorem hessFormW_comm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    hessFormW G a β Nf ω R X Y = hessFormW G a β Nf ω R Y X := by
  unfold hessFormW
  have h1 : (fun U : Link4D Nf → G ↦ forceSum R.s₁ a X U * forceSum R.s₁ a Y U) =
      fun U ↦ forceSum R.s₁ a Y U * forceSum R.s₁ a X U := by
    funext U
    ring
  have h2 : (fun ℓ : Link4D Nc ↦ X ℓ * Y ℓ) = fun ℓ ↦ Y ℓ * X ℓ := by
    funext ℓ
    ring
  rw [h1, h2]
  ring

/-- **`HEW3` (`hessFormW_linkDelta_right`).** The Hessian form against the field of one link,
    in the fibre's words. -/
theorem hessFormW_linkDelta_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s)
    (X : Link4D Nc → ℝ) (e' : Link4D Nc) :
    hessFormW G a β Nf ω R X (linkDelta e') =
      -(softFibreMean G s β
            (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦ forceSum R.s₁ a X U * stapledLinkAct R.s₁ a U e' 1) -
          softFibreMean G s β
              (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (forceSum (Nf := Nf) R.s₁ a X) *
            softFibreMean G s β
              (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e' 1)) -
        X e' * softFibreMean G s β
          (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (fun U ↦ stapledLinkAct R.s₂ a U e' 1) := by
  unfold hessFormW
  have h1 : (fun U : Link4D Nf → G ↦
        forceSum R.s₁ a X U * forceSum R.s₁ a (linkDelta e') U) =
      fun U ↦ forceSum R.s₁ a X U * stapledLinkAct R.s₁ a U e' 1 := by
    funext U
    rw [forceSum_linkDelta]
  have h2 : forceSum (Nf := Nf) R.s₁ a (linkDelta e') =
      fun U ↦ stapledLinkAct R.s₁ a U e' 1 :=
    funext fun U ↦ forceSum_linkDelta R.s₁ a e' U
  have h3 : forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * linkDelta e' ℓ) =
      fun U ↦ X e' * stapledLinkAct R.s₂ a U e' 1 :=
    funext fun U ↦ forceSum_mul_linkDelta R.s₂ a X e' U
  rw [h1, h2, h3, softFibreMean_const_mul]

/-- **`HEW3` (`hessFormW_eq_sum_right`).** THE HESSIAN FORM IS LINEAR IN ITS SECOND SLOT: it is
    the sum over the coarse links of the form against the field of one link, times the value
    of the second field at that link. -/
theorem hessFormW_eq_sum_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) :
    hessFormW G a β Nf ω R X Y =
      ∑ e' : Link4D Nc, hessFormW G a β Nf ω R X (linkDelta e') * Y e' := by
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hA1 := softFibreMean_mul_forceSum (Nf := Nf) hs β hκ
    (continuous_forceSum R.cont_s₁ a X) R.cont_s₁ a Y
  have hA2 := softFibreMean_forceSum (Nf := Nf) hs β hκ R.cont_s₁ a Y
  have hA3 := softFibreMean_forceSum (Nf := Nf) hs β hκ R.cont_s₂ a (fun ℓ ↦ X ℓ * Y ℓ)
  rw [Finset.sum_congr rfl fun e' _ ↦
    congrArg (· * Y e') (hessFormW_linkDelta_right G a β ω R X e')]
  unfold hessFormW
  rw [hA1, hA2, hA3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  ring

/-- **`HEW3` (`hessFormW_eq_sum_hessKernelW`).** THE HESSIAN FORM IS THE FORM OF ITS KERNEL:
    `H(X, Y) = Σ_{e'} (Σ_e K(e', e) X_e) Y_{e'}`. -/
theorem hessFormW_eq_sum_hessKernelW (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) :
    hessFormW G a β Nf ω R X Y =
      ∑ e' : Link4D Nc, (∑ e : Link4D Nc, hessKernelW G a β Nf ω R e' e * X e) * Y e' := by
  rw [hessFormW_eq_sum_right G hs a β hω R X Y]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [hessFormW_comm G a β ω R X (linkDelta e'),
    hessFormW_eq_sum_right G hs a β hω R (linkDelta e') X]
  rfl

/-- **`HEW3` (`hessKernelW_eq`).** THE KERNEL IN THE FIBRE'S WORDS: minus the fibre covariance of
    the two kernel forces, minus the fibre mean of the second force on the diagonal. -/
theorem hessKernelW_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (e e' : Link4D Nc) :
    hessKernelW G a β Nf ω R e e' =
      -(softFibreMean G s β
            (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦ stapledLinkAct R.s₁ a U e 1 * stapledLinkAct R.s₁ a U e' 1) -
          softFibreMean G s β
              (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e 1) *
            softFibreMean G s β
              (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e' 1)) -
        (if e' = e then 1 else 0) * softFibreMean G s β
          (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (fun U ↦ stapledLinkAct R.s₂ a U e' 1) := by
  unfold hessKernelW
  rw [hessFormW_linkDelta_right G a β ω R (linkDelta e) e']
  have h1 : (fun U : Link4D Nf → G ↦
        forceSum R.s₁ a (linkDelta e) U * stapledLinkAct R.s₁ a U e' 1) =
      fun U ↦ stapledLinkAct R.s₁ a U e 1 * stapledLinkAct R.s₁ a U e' 1 := by
    funext U
    rw [forceSum_linkDelta]
  have h2 : forceSum (Nf := Nf) R.s₁ a (linkDelta e) =
      fun U ↦ stapledLinkAct R.s₁ a U e 1 :=
    funext fun U ↦ forceSum_linkDelta R.s₁ a e U
  rw [h1, h2]
  rfl

/-- **`HEW3` (`hessKernelW_gaugeNull`).** THE KERNEL OF THE HESSIAN FORM IS GAUGE-NULL: for every
    real site field `φ` and every coarse link `e'`, the sum over the coarse links `e` of
    `K(e', e)` times the lattice gradient of `φ` at `e` is zero. -/
theorem hessKernelW_gaugeNull (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s)
    (φ : Site4D Nc → ℝ) (e' : Link4D Nc) :
    ∑ e : Link4D Nc, hessKernelW G a β Nf ω R e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 := by
  have h1 := hessFormW_eq_sum_right G (Nf := Nf) hs a β hω R (linkDelta e')
    (fun e ↦ φ (shiftSite4D e.1 e.2) - φ e.1)
  have h2 := hessFormW_gradient_left G (Nf := Nf) hNf hs hs_conj a β hω hωpos hω_inv R φ
    (linkDelta e')
  rw [hessFormW_comm G a β ω R] at h2
  rw [h2] at h1
  exact h1.symm

/-! ## Section 4 (`HEW4`). On the ladder: the weight after any number of rungs -/

/-- **`HEW4` (`ymExpect4D_zero_weight_mul_stapledBlockKer_eq_stepStapledWeight`).** AT THE
    COUPLING `0` THE WEIGHTED MEAN OF THE KERNEL IS THE LADDER'S STEP: Wilson's weight is `1`
    there, and the mean of `W` times the kernel at the coarse field `V` is
    `stepStapledWeight W V`. -/
theorem ymExpect4D_zero_weight_mul_stapledBlockKer_eq_stepStapledWeight (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (a : ℝ)
    (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    ymExpect4D G s 0 Nf (fun U ↦ W U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  unfold ymExpect4D stepStapledWeight
  rw [wilsonPartition4D_beta_zero, div_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have hw : wilsonBoltzmann4D s 0 U = 1 := by
    simp [wilsonBoltzmann4D, wilsonAction4D]
  change wilsonBoltzmann4D s 0 U * (W U * stapledBlockKer G s a U V) =
    stapledBlockKer G s a U V * W U
  rw [hw, one_mul, mul_comm]

/-- **`HEW4` (`hessKernelW_gaugeNull_iterStapledBoltzmann4D`).** PART (d1)'S NO-MASS LAW AT
    EVERY RUNG: with the ladder's effective weight after `r` rungs as the weight of the fine
    field, the kernel of the Hessian form of the next integrated slice is gauge-null, for
    every depth `r`, every sharpness sequence and every base coupling. -/
theorem hessKernelW_gaugeNull_iterStapledBoltzmann4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s)
    (φ : Site4D Nc → ℝ) (e' : Link4D Nc) :
    ∑ e : Link4D Nc,
        hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R e' e *
          (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessKernelW_gaugeNull G hNf hs hs_conj a β hc hpos hinv R φ e'

/-- **`HEW4` (`hasDerivAt_ray_force_mean_iterStapledBoltzmann4D`).** THE SECOND DERIVATIVE OF
    THE INTEGRATED SLICE AT EVERY RUNG: with the ladder's effective weight after `r` rungs as
    the weight of the fine field, the first derivative of the integrated slice along the ray
    of `B` has at `0` the derivative `H_ω(B, B)`. -/
theorem hasDerivAt_ray_force_mean_iterStapledBoltzmann4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (B : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U))
      (hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R B B) 0 := by
  obtain ⟨hc, hpos, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hasDerivAt_ray_force_mean_weight G hs a β hc hpos R B

end

end Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
