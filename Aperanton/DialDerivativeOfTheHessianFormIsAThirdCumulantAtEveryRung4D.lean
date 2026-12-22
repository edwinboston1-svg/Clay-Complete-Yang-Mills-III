/-
  Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D
  Part (d3) of the rung tool, its exact first lemma, at EVERY rung: the derivative of the
  Hessian form of the integrated slice in a dial of the fine weight is minus the third joint
  cumulant of the two kernel forces and the dial's observable, minus the covariance of the
  second force with the dial's observable.
-/
import Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D

set_option linter.style.header false

/-!
# The dial derivative of the Hessian form is a third cumulant, at every rung

A dial of the fine weight multiplies it by `exp (lam * D)`, `D` a continuous observable of the
fine field (the action of a region, for the regional dial of the plan's part (d3)).

* `DHC0` (`hasDerivAt_softFibreMean_sinDial`). Under the weight `κ₀ exp (sin τ D)` the fibre
  mean of a continuous observable `g` has at `τ = 0` the derivative `E[g D] − E[g] E[D]`.
* `DHC1` (`dialCumulantForm`, `dialCumulantForm_eq`, `hasDerivAt_covForm_sinDial`). The
  derivative of `−(E[f₁ f₂] − E[f₁] E[f₂]) − E[f₃]`: minus the third joint cumulant of `f₁`,
  `f₂`, `D`, minus the covariance of `f₃` with `D`.
* `DHC2` (`hasDerivAt_hessFormW_sinDial`, `hasDerivAt_hessFormW_dial`). THE DIAL DERIVATIVE OF
  THE HESSIAN FORM, for every continuous positive weight `ω` and every continuous dial
  observable `D`: `lam ↦ H_{ω exp (lam D)}(X, Y)` has at `0` the derivative
  `dialCumulantForm` of the two force sums, the second force sum and `D` under the fibre of
  `ω`.
* `DHC3` (`hasDerivAt_hessFormW_dial_iterStapledBoltzmann4D`). AT EVERY RUNG OF THE LADDER,
  with the ladder's effective weight after `r` rungs, with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D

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

section GeneralGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0 (`DHC0`). The fibre mean under a dial -/

/-- **`DHC0` (`hasDerivAt_softFibreMean_sinDial`).** Under the weight `κ₀ exp (sin τ D)` the
    fibre mean of a continuous observable `g` has at `τ = 0` the derivative
    `E[g D] − E[g] E[D]`, the fibre covariance of `g` with the dial's observable. -/
theorem hasDerivAt_softFibreMean_sinDial {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U) {D g : (Link4D N → G) → ℝ} (hD : Continuous D)
    (hg : Continuous g) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean G s β
        (fun U ↦ κ₀ U * Real.exp (1 * (Real.sin τ * D U))) g)
      (softFibreMean G s β κ₀ (fun U ↦ g U * D U) -
        softFibreMean G s β κ₀ g * softFibreMean G s β κ₀ D) 0 := by
  obtain ⟨CD, hCD⟩ := exists_abs_le_of_continuous hD
  obtain ⟨Cg, hCg⟩ := exists_abs_le_of_continuous hg
  have hM := hasDerivAt_softFibreMean_moving_observable (N := N) hs β 1 hκ hκpos
    (f := fun τ U ↦ Real.sin τ * D U) (f1 := fun τ U ↦ Real.cos τ * D U)
    (g := fun _ U ↦ g U) (g1 := fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ continuous_const.mul hD) (fun _ ↦ continuous_const.mul hD)
    (fun _ ↦ hg) (fun _ ↦ continuous_const)
    (C0 := CD) (C1 := CD) (Cg := Cg) (Cg1 := 0)
    (fun τ U ↦ by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one τ) (hCD U) (abs_nonneg _) zero_le_one).trans
        (one_mul CD).le)
    (fun τ U ↦ by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one τ) (hCD U) (abs_nonneg _) zero_le_one).trans
        (one_mul CD).le)
    (fun _ U ↦ hCg U) (fun _ _ ↦ by simp)
    (fun t U ↦ (Real.hasDerivAt_sin t).mul_const (D U))
    (fun t U ↦ hasDerivAt_const t (g U)) 0
  have hzero : softFibreMean G s β κ₀ (fun _ ↦ (0 : ℝ)) = 0 := by
    have h := softFibreMean_const_mul s β κ₀ (0 : ℝ) (fun _ ↦ (1 : ℝ))
    simpa using h
  refine hM.congr_deriv ?_
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, mul_zero, Real.exp_zero, mul_one,
    one_mul, hzero, zero_add]

/-! ## Section 1 (`DHC1`). The covariance form under a dial -/

/-- **`DHC1` (`dialCumulantForm`).** The dial derivative of `−(E[f₁ f₂] − E[f₁] E[f₂]) −
    E[f₃]`, in the fibre's words. -/
def dialCumulantForm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (κ₀ D f₁ f₂ f₃ : (Link4D N → G) → ℝ) : ℝ :=
  -((softFibreMean G s β κ₀ (fun U ↦ f₁ U * f₂ U * D U) -
        softFibreMean G s β κ₀ (fun U ↦ f₁ U * f₂ U) * softFibreMean G s β κ₀ D) -
      (softFibreMean G s β κ₀ (fun U ↦ f₁ U * D U) -
          softFibreMean G s β κ₀ f₁ * softFibreMean G s β κ₀ D) *
        softFibreMean G s β κ₀ f₂ -
      softFibreMean G s β κ₀ f₁ *
        (softFibreMean G s β κ₀ (fun U ↦ f₂ U * D U) -
          softFibreMean G s β κ₀ f₂ * softFibreMean G s β κ₀ D)) -
    (softFibreMean G s β κ₀ (fun U ↦ f₃ U * D U) -
      softFibreMean G s β κ₀ f₃ * softFibreMean G s β κ₀ D)

/-- **`DHC1` (`dialCumulantForm_eq`).** THE FORM IS MINUS THE THIRD JOINT CUMULANT of `f₁`,
    `f₂`, `D`, minus the covariance of `f₃` with `D`. -/
theorem dialCumulantForm_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (κ₀ D f₁ f₂ f₃ : (Link4D N → G) → ℝ) :
    dialCumulantForm G s β κ₀ D f₁ f₂ f₃ =
      -(softFibreMean G s β κ₀ (fun U ↦ f₁ U * f₂ U * D U) -
          softFibreMean G s β κ₀ (fun U ↦ f₁ U * f₂ U) * softFibreMean G s β κ₀ D -
          softFibreMean G s β κ₀ (fun U ↦ f₁ U * D U) * softFibreMean G s β κ₀ f₂ -
          softFibreMean G s β κ₀ (fun U ↦ f₂ U * D U) * softFibreMean G s β κ₀ f₁ +
          2 * softFibreMean G s β κ₀ f₁ * softFibreMean G s β κ₀ f₂ *
            softFibreMean G s β κ₀ D) -
        (softFibreMean G s β κ₀ (fun U ↦ f₃ U * D U) -
          softFibreMean G s β κ₀ f₃ * softFibreMean G s β κ₀ D) := by
  unfold dialCumulantForm
  ring

/-- **`DHC1` (`hasDerivAt_covForm_sinDial`).** Under the weight `κ₀ exp (sin τ D)`, the form
    `−(E[f₁ f₂] − E[f₁] E[f₂]) − E[f₃]` has at `τ = 0` the derivative `dialCumulantForm`. -/
theorem hasDerivAt_covForm_sinDial {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀)
    (hκpos : ∀ U, 0 < κ₀ U) {D f₁ f₂ f₃ : (Link4D N → G) → ℝ} (hD : Continuous D)
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃) :
    HasDerivAt
      (fun τ : ℝ ↦
        -(softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (1 * (Real.sin τ * D U)))
              (fun U ↦ f₁ U * f₂ U) -
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (1 * (Real.sin τ * D U))) f₁ *
              softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (1 * (Real.sin τ * D U))) f₂) -
          softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (1 * (Real.sin τ * D U))) f₃)
      (dialCumulantForm G s β κ₀ D f₁ f₂ f₃) 0 := by
  have hA := hasDerivAt_softFibreMean_sinDial hs β hκ hκpos hD
    (show Continuous (fun U : Link4D N → G ↦ f₁ U * f₂ U) from h1.mul h2)
  have hB := hasDerivAt_softFibreMean_sinDial hs β hκ hκpos hD h1
  have hC := hasDerivAt_softFibreMean_sinDial hs β hκ hκpos hD h2
  have hE := hasDerivAt_softFibreMean_sinDial hs β hκ hκpos hD h3
  have hκ0 : (fun U : Link4D N → G ↦ κ₀ U * Real.exp (1 * (Real.sin 0 * D U))) = κ₀ := by
    funext U
    rw [Real.sin_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
  have h := ((hA.sub (hB.mul hC)).neg).sub hE
  refine h.congr_deriv ?_
  unfold dialCumulantForm
  simp only [hκ0]
  ring

end GeneralGroup

/-! ## Section 2 (`DHC2`). The dial derivative of the Hessian form -/

/-- **`DHC2` (`hasDerivAt_hessFormW_sinDial`).** With the fine weight `ω exp (sin τ D)`, the
    Hessian form of the integrated slice has at `τ = 0` the derivative `dialCumulantForm` of
    the two force sums, the second force sum and `D`, under the fibre of `ω`. -/
theorem hasDerivAt_hessFormW_sinDial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        hessFormW G a β Nf (fun U ↦ ω U * Real.exp (Real.sin τ * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) 0 := by
  have hκ : Continuous fun U : Link4D Nf → G ↦
      ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    hω.mul (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → G,
      0 < ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ mul_pos (hωpos U) (stapledBlockKer_pos G hs a U _)
  have h := hasDerivAt_covForm_sinDial hs β hκ hκpos hD
    (continuous_forceSum (Nf := Nf) R.cont_s₁ a X)
    (continuous_forceSum (Nf := Nf) R.cont_s₁ a Y)
    (continuous_forceSum (Nf := Nf) R.cont_s₂ a (fun ℓ ↦ X ℓ * Y ℓ))
  have hw : ∀ τ : ℝ, (fun U : Link4D Nf → G ↦ ω U * Real.exp (Real.sin τ * D U) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) =
      fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        Real.exp (1 * (Real.sin τ * D U)) := fun τ ↦ by
    funext U
    rw [one_mul]
    ring
  convert h using 1
  funext τ
  unfold hessFormW
  rw [hw τ]

/-- **`DHC2` (`hasDerivAt_hessFormW_dial`).** THE DIAL DERIVATIVE OF THE HESSIAN FORM IS A
    THIRD CUMULANT: for every continuous positive weight `ω` of the fine field and every
    continuous dial observable `D`, `lam ↦ H_{ω exp (lam D)}(X, Y)` has at `0` the derivative
    `dialCumulantForm`: minus the third joint cumulant of the two kernel force sums and `D`,
    minus the covariance of the second force sum with `D`, under the fibre of `ω`. -/
theorem hasDerivAt_hessFormW_dial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    HasDerivAt
      (fun lam : ℝ ↦ hessFormW G a β Nf (fun U ↦ ω U * Real.exp (lam * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) 0 := by
  have h := hasDerivAt_hessFormW_sinDial G hs a β hω hωpos hD R X Y
  have harc : HasDerivAt Real.arcsin 1 0 := by
    have h1 := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simpa using h1
  have h0 : HasDerivAt
      (fun τ : ℝ ↦
        hessFormW G a β Nf (fun U ↦ ω U * Real.exp (Real.sin τ * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ ω U * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) (Real.arcsin 0) := by
    rw [Real.arcsin_zero]
    exact h
  have hcomp := h0.comp 0 harc
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with lam hlam
  change hessFormW G a β Nf (fun U ↦ ω U * Real.exp (lam * D U)) R X Y =
    hessFormW G a β Nf
      (fun U ↦ ω U * Real.exp (Real.sin (Real.arcsin lam) * D U)) R X Y
  rw [Real.sin_arcsin hlam.1.le hlam.2.le]

/-! ## Section 3 (`DHC3`). At every rung of the ladder -/

/-- **`DHC3` (`hasDerivAt_hessFormW_dial_iterStapledBoltzmann4D`).** PART (d3)'S EXACT FIRST
    LEMMA AT EVERY RUNG: with the ladder's effective weight after `r` rungs as the weight of
    the fine field, the Hessian form of the next integrated slice has, in the dial of any
    continuous observable `D` of the fine field, the derivative `dialCumulantForm` under the
    fibre of the ladder's weight. -/
theorem hasDerivAt_hessFormW_dial_iterStapledBoltzmann4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    HasDerivAt
      (fun lam : ℝ ↦ hessFormW G a β Nf
        (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U * Real.exp (lam * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) 0 := by
  obtain ⟨hc, hpos, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hasDerivAt_hessFormW_dial G hs a β hc hpos hD R X Y

end

end Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D
