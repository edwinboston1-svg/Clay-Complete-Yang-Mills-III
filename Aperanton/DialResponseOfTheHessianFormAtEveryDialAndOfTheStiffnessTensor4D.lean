/-
  Aperanton.DialResponseOfTheHessianFormAtEveryDialAndOfTheStiffnessTensor4D
  Part (d3) of the rung tool, its exact form on the stiffness tensor: the dial derivative of
  the Hessian form of the integrated slice at every value of the dial, the response to a
  finite change of the weight as the dial cumulant at an intermediate dial, and the dial
  derivative of the stiffness tensor as minus half the second moment of the dial cumulants of
  the kernel entries, with any continuous positive weight, so at every rung of the ladder.
-/
import Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
import Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D

set_option linter.style.header false

/-!
# The dial response of the Hessian form at every dial, and of the stiffness tensor

Root 1061 reads the dial derivative of the Hessian form at the dial `0` as a third cumulant.
The weights `ω exp(t D)` are a semigroup in `t`, so the same statement holds at every value
of the dial; the mean value theorem then reads a finite change of the weight, and the kernel
entries and the stiffness tensor of root 1065 are linear in the form.

* `DRS1` (`hasDerivAt_hessFormW_dial_at`). THE DIAL DERIVATIVE AT EVERY VALUE OF THE DIAL.
* `DRS2` (`exists_hessFormW_dial_sub_eq_dialCumulantForm`). THE RESPONSE TO A FINITE CHANGE
  OF THE WEIGHT: `H_{ω exp(D)} − H_ω` is the dial cumulant under the fibre of `ω exp(t D)` for
  some `0 < t < 1`.
* `DRS3` (`hasDerivAt_hessKernelW_dial_at`, `hasDerivAt_stiffTensor_dial_at`,
  `exists_stiffTensor_dial_sub_eq`). THE STIFFNESS TENSOR: its dial derivative is minus half
  the second moment, in the centred coordinates, of the dial cumulants of the kernel entries
  of its direction; so is its response to a finite change of the weight, at an intermediate
  dial.
* `DRS4` (`exists_hessFormW_dial_sub_eq_dialCumulantForm_ladder`,
  `hasDerivAt_stiffTensor_dial_at_ladder`). AT EVERY RUNG OF THE LADDER, with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.DialResponseOfTheHessianFormAtEveryDialAndOfTheStiffnessTensor4D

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

open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
open Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D

noncomputable section

/-! ## Section 1 (`DRS1`). The dial derivative at every value of the dial -/

/-- **`DRS1` (`hasDerivAt_hessFormW_dial_at`).** THE DIAL DERIVATIVE OF THE HESSIAN FORM AT
    EVERY VALUE OF THE DIAL: `t ↦ H_{ω exp(t D)}(X, Y)` has at `t₀` the derivative
    `dialCumulantForm` of the two kernel force sums, the second force sum and `D`, under the
    fibre of the weight `ω exp(t₀ D)`. -/
theorem hasDerivAt_hessFormW_dial_at (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ hessFormW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ ω U * Real.exp (t₀ * D U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) t₀ := by
  have hω' : Continuous (fun U : Link4D Nf → G ↦ ω U * Real.exp (t₀ * D U)) :=
    hω.mul (Real.continuous_exp.comp (continuous_const.mul hD))
  have hω'pos : ∀ U : Link4D Nf → G, 0 < ω U * Real.exp (t₀ * D U) := fun U ↦
    mul_pos (hωpos U) (Real.exp_pos _)
  have h := hasDerivAt_hessFormW_dial G hs a β hω' hω'pos hD R X Y
  have h0 : HasDerivAt
      (fun lam : ℝ ↦ hessFormW G a β Nf
        (fun U ↦ ω U * Real.exp (t₀ * D U) * Real.exp (lam * D U)) R X Y)
      (dialCumulantForm G s β
        (fun U ↦ ω U * Real.exp (t₀ * D U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))) (t₀ - t₀) := by
    rw [sub_self]
    exact h
  have hc := HasDerivAt.comp_sub_const t₀ t₀ h0
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  change hessFormW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R X Y =
    hessFormW G a β Nf
      (fun U ↦ ω U * Real.exp (t₀ * D U) * Real.exp ((t - t₀) * D U)) R X Y
  have hw : (fun U : Link4D Nf → G ↦ ω U * Real.exp (t * D U)) =
      (fun U ↦ ω U * Real.exp (t₀ * D U) * Real.exp ((t - t₀) * D U)) := by
    funext U
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hw]

/-! ## Section 2 (`DRS2`). The response to a finite change of the weight -/

/-- **`DRS2` (`exists_hessFormW_dial_sub_eq_dialCumulantForm`).** THE RESPONSE OF THE HESSIAN
    FORM TO A FINITE CHANGE OF THE WEIGHT IS THE DIAL CUMULANT AT AN INTERMEDIATE DIAL:
    `H_{ω exp(D)}(X, Y) − H_ω(X, Y)` is `dialCumulantForm` under the fibre of the weight
    `ω exp(t D)` for some `0 < t < 1`. -/
theorem exists_hessFormW_dial_sub_eq_dialCumulantForm (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      hessFormW G a β Nf (fun U ↦ ω U * Real.exp (D U)) R X Y - hessFormW G a β Nf ω R X Y =
        dialCumulantForm G s β
          (fun U ↦ ω U * Real.exp (t * D U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
          (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
          (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ)) := by
  have hd := hasDerivAt_hessFormW_dial_at G hs a β hω hωpos hD R X Y
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ hessFormW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R X Y)
    (fun t₀ : ℝ ↦ dialCumulantForm G s β
      (fun U ↦ ω U * Real.exp (t₀ * D U) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
      (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
      (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ)))
    (zero_lt_one' ℝ)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  refine ⟨t, ht, ?_⟩
  have key : dialCumulantForm G s β
      (fun U ↦ ω U * Real.exp (t * D U) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
      (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
      (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ)) =
      (hessFormW G a β Nf (fun U ↦ ω U * Real.exp ((1 : ℝ) * D U)) R X Y -
        hessFormW G a β Nf (fun U ↦ ω U * Real.exp ((0 : ℝ) * D U)) R X Y) / (1 - 0) :=
    hslope
  have h1 : (fun U : Link4D Nf → G ↦ ω U * Real.exp ((1 : ℝ) * D U)) =
      fun U ↦ ω U * Real.exp (D U) := by
    funext U; rw [one_mul]
  have h0 : (fun U : Link4D Nf → G ↦ ω U * Real.exp ((0 : ℝ) * D U)) = ω := by
    funext U; rw [zero_mul, Real.exp_zero, mul_one]
  rw [h1, h0, sub_zero, div_one] at key
  exact key.symm

/-! ## Section 3 (`DRS3`). The kernel entries and the stiffness tensor -/

/-- **`DRS3` (`hasDerivAt_hessKernelW_dial_at`).** The dial derivative of an entry of the
    kernel of the Hessian form, at every value of the dial. -/
theorem hasDerivAt_hessKernelW_dial_at (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (e e' : Link4D Nc) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ hessKernelW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R e e')
      (dialCumulantForm G s β
        (fun U ↦ ω U * Real.exp (t₀ * D U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a (linkDelta e))
        (forceSum (Nf := Nf) R.s₁ a (linkDelta e'))
        (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ linkDelta e ℓ * linkDelta e' ℓ))) t₀ :=
  hasDerivAt_hessFormW_dial_at G hs a β hω hωpos hD R (linkDelta e) (linkDelta e') t₀

/-- **`DRS3` (`hasDerivAt_stiffTensor_dial_at`).** THE DIAL DERIVATIVE OF THE STIFFNESS TENSOR
    IS MINUS HALF THE SECOND MOMENT OF THE DIAL CUMULANTS OF THE KERNEL ENTRIES, at every
    value of the dial. -/
theorem hasDerivAt_stiffTensor_dial_at (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (μ ν ρ : Fin 4) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ stiffTensor (N := Nc)
        (dirKernel (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R) μ) ν ρ)
      (-(1 / 2) * ∑ z : Site4D Nc,
        dialCumulantForm G s β
          (fun U ↦ ω U * Real.exp (t₀ * D U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
          (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
          (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
          (forceSum (Nf := Nf) R.s₂ a
            (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
          centredCoord (z ν) * centredCoord (z ρ)) t₀ := by
  have hz : ∀ z : Site4D Nc, HasDerivAt
      (fun t : ℝ ↦
        dirKernel (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R) μ z *
          centredCoord (z ν) * centredCoord (z ρ))
      (dialCumulantForm G s β
          (fun U ↦ ω U * Real.exp (t₀ * D U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
          (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
          (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
          (forceSum (Nf := Nf) R.s₂ a
            (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
        centredCoord (z ν) * centredCoord (z ρ)) t₀ := fun z ↦
    ((hasDerivAt_hessKernelW_dial_at G hs a β hω hωpos hD R ((0 : Site4D Nc), μ) (z, μ)
      t₀).mul_const _).mul_const _
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun z _ ↦ hz z).const_mul (-(1 / 2) : ℝ)

/-- **`DRS3` (`exists_stiffTensor_dial_sub_eq`).** THE RESPONSE OF THE STIFFNESS TENSOR TO A
    FINITE CHANGE OF THE WEIGHT is minus half the second moment of the dial cumulants of the
    kernel entries at an intermediate dial. -/
theorem exists_stiffTensor_dial_sub_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (μ ν ρ : Fin 4) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      stiffTensor (N := Nc)
          (dirKernel (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp (D U)) R) μ) ν ρ -
        stiffTensor (N := Nc) (dirKernel (hessKernelW G a β Nf ω R) μ) ν ρ =
        -(1 / 2) * ∑ z : Site4D Nc,
          dialCumulantForm G s β
            (fun U ↦ ω U * Real.exp (t * D U) *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
            (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
            (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
            (forceSum (Nf := Nf) R.s₂ a
              (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
            centredCoord (z ν) * centredCoord (z ρ) := by
  have hd := hasDerivAt_stiffTensor_dial_at (Nc := Nc) G hs a β hω hωpos hD R μ ν ρ
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ stiffTensor (N := Nc)
      (dirKernel (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp (t * D U)) R) μ) ν ρ)
    (fun t₀ : ℝ ↦ -(1 / 2) * ∑ z : Site4D Nc,
      dialCumulantForm G s β
        (fun U ↦ ω U * Real.exp (t₀ * D U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
        (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
        (forceSum (Nf := Nf) R.s₂ a
          (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
        centredCoord (z ν) * centredCoord (z ρ))
    (zero_lt_one' ℝ)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  refine ⟨t, ht, ?_⟩
  have key : -(1 / 2) * ∑ z : Site4D Nc,
      dialCumulantForm G s β
        (fun U ↦ ω U * Real.exp (t * D U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
        (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
        (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
        (forceSum (Nf := Nf) R.s₂ a
          (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
        centredCoord (z ν) * centredCoord (z ρ) =
      (stiffTensor (N := Nc) (dirKernel
          (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp ((1 : ℝ) * D U)) R) μ) ν ρ -
        stiffTensor (N := Nc) (dirKernel
          (hessKernelW G a β Nf (fun U ↦ ω U * Real.exp ((0 : ℝ) * D U)) R) μ) ν ρ) /
        (1 - 0) := hslope
  have h1 : (fun U : Link4D Nf → G ↦ ω U * Real.exp ((1 : ℝ) * D U)) =
      fun U ↦ ω U * Real.exp (D U) := by
    funext U; rw [one_mul]
  have h0 : (fun U : Link4D Nf → G ↦ ω U * Real.exp ((0 : ℝ) * D U)) = ω := by
    funext U; rw [zero_mul, Real.exp_zero, mul_one]
  rw [h1, h0, sub_zero, div_one] at key
  exact key.symm

/-! ## Section 4 (`DRS4`). At every rung of the ladder -/

/-- **`DRS4` (`exists_hessFormW_dial_sub_eq_dialCumulantForm_ladder`).** AT EVERY RUNG OF THE
    LADDER the response of the Hessian form to a finite change of the ladder's weight is the
    dial cumulant at an intermediate dial. -/
theorem exists_hessFormW_dial_sub_eq_dialCumulantForm_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      hessFormW G a β Nf
          (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U * Real.exp (D U)) R X Y -
        hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R X Y =
        dialCumulantForm G s β
          (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U * Real.exp (t * D U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
          (forceSum (Nf := Nf) R.s₁ a X) (forceSum (Nf := Nf) R.s₁ a Y)
          (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ)) := by
  obtain ⟨hc, hpos, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact exists_hessFormW_dial_sub_eq_dialCumulantForm G hs a β hc hpos hD R X Y

/-- **`DRS4` (`hasDerivAt_stiffTensor_dial_at_ladder`).** AT EVERY RUNG OF THE LADDER the dial
    derivative of the stiffness tensor is minus half the second moment of the dial cumulants
    of the kernel entries. -/
theorem hasDerivAt_stiffTensor_dial_at_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    {D : (Link4D Nf → G) → ℝ} (hD : Continuous D)
    (R : OneParamRegular G s) (μ ν ρ : Fin 4) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ stiffTensor (N := Nc)
        (dirKernel (hessKernelW G a β Nf
          (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U * Real.exp (t * D U)) R) μ) ν ρ)
      (-(1 / 2) * ∑ z : Site4D Nc,
        dialCumulantForm G s β
          (fun U ↦ iterStapledBoltzmann4D G s aSeq β₀ Nf r U * Real.exp (t₀ * D U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) D
          (forceSum (Nf := Nf) R.s₁ a (linkDelta ((0 : Site4D Nc), μ)))
          (forceSum (Nf := Nf) R.s₁ a (linkDelta (z, μ)))
          (forceSum (Nf := Nf) R.s₂ a
            (fun ℓ ↦ linkDelta ((0 : Site4D Nc), μ) ℓ * linkDelta (z, μ) ℓ)) *
          centredCoord (z ν) * centredCoord (z ρ)) t₀ := by
  obtain ⟨hc, hpos, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hasDerivAt_stiffTensor_dial_at (Nc := Nc) G hs a β hc hpos hD R μ ν ρ t₀

end

end Aperanton.DialResponseOfTheHessianFormAtEveryDialAndOfTheStiffnessTensor4D
