/-
  Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D
  The exact longitudinal identity and the Maxwell relation in a coordinate plane hold for the
  Hessian kernel of the integrated slice under every gauge-invariant weight of the fine field
  that is unchanged by the doubled shifts, and so at every rung of the ladder.
-/
import Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
import Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D

set_option linter.style.header false

/-!
# The Maxwell relation in a coordinate plane at every rung of the ladder

## What it binds
The Hessian kernel `hessKernelW` of the integrated slice of one block step under a weight `ω`
of the fine field, its gauge-null law `hessKernelW_gaugeNull`, its symmetry `hessFormW_comm`,
its translations `hessKernelW_translation`, the ladder's effective weight
`iterStapledBoltzmann4D` after `r` rungs, and the two statements of the gauge-null kernels:
`side_mul_longitudinalStiffness_eq` and `abs_transverse_add_two_mixed_le`.

## What it proves
* `PML0` (`hessKernelW_symm`, `dirKernel_hessKernelW_neg`). The kernel with a weight is
  symmetric, and its kernel of one direction is even when the weight is unchanged by the
  doubled shifts.
* `PML1` (`side_mul_hessKernelW_longitudinalStiffness_eq`,
  `hessKernelW_transverse_add_two_mixed_eq`, `abs_hessKernelW_transverse_add_two_mixed_le`).
  WITH ANY WEIGHT that is continuous, positive, unchanged by the gauge transformations and by
  the doubled shifts: the longitudinal stiffness is minus half the total of the kernel times
  the second moment of the circle over the side, exactly; in a coordinate plane the
  transverse stiffness plus twice the mixed entry of the cross kernel is minus half of three
  sums whose terms carry a defect of the centred coordinate, and is at most a polynomial in
  the two sides times the absolute sums over the layers at half the side.
* `PML2` (the forms `_ladder` of the three). AT EVERY RUNG OF THE LADDER, with no hypothesis:
  the weight is the ladder's effective weight after `r` rungs.

## How it meets the other roots
The two statements are statements about gauge-null kernels. The kernel of the Hessian form is
gauge-null under every gauge-invariant weight, and the ladder's effective weight is gauge
invariant and unchanged by the translations after any number of rungs. So the part of the
Maxwell form that the gauge-null law forces is in place at every rung: the longitudinal
entries, and the entry between the two directions of a coordinate plane up to the layers at
half the side.

## Its strength
No named hypothesis. The absolute sums over the layers at half the side are not bounded here
at the rungs beyond the first (the decay of the kernel is on file at the first rung). The
entries that involve a third coordinate and the value of the transverse stiffness are not
treated. The count read from the finish line of the named statements stays seven.

## The domain of the theorems
Every compact second-countable Hausdorff group with a regular one-parameter subgroup and a
continuous class function as plaquette function, every doubled torus with sides at least 2
along the two coordinates, every sharpness and coupling, every rung.
-/

set_option autoImplicit false

namespace Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D

noncomputable section

/-! ## Section 0 (`PML0`). Symmetry and evenness of the kernel with a weight -/

/-- **`PML0` (`hessKernelW_symm`).** The kernel of the Hessian form with a weight is
    symmetric. -/
theorem hessKernelW_symm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (e e' : Link4D Nc) :
    hessKernelW G a β Nf ω R e e' = hessKernelW G a β Nf ω R e' e := by
  unfold hessKernelW
  exact hessFormW_comm G a β ω R _ _

/-- **`PML0` (`dirKernel_hessKernelW_neg`).** With a weight that is unchanged by the doubled
    shifts, the kernel of one direction of the Hessian kernel is even. -/
theorem dirKernel_hessKernelW_neg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ}
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) (z : Site4D Nc) :
    dirKernel (hessKernelW G a β Nf ω R) μ (-z) = dirKernel (hessKernelW G a β Nf ω R) μ z :=
  dirKernel_neg_of_symm_translation (hessKernelW G a β Nf ω R)
    (fun e e' ↦ hessKernelW_symm G a β ω R e e')
    (fun v x y μ ν ↦ hessKernelW_translation G hNf a β hω_shift R v x y μ ν) μ z

/-! ## Section 1 (`PML1`). With any gauge-invariant weight unchanged by the doubled shifts -/

/-- **`PML1` (`side_mul_hessKernelW_longitudinalStiffness_eq`).** THE LONGITUDINAL STIFFNESS
    WITH A WEIGHT, EXACTLY: the side along `μ` times the longitudinal stiffness is minus half
    the total of the kernel of the direction `μ` times the second moment of the centred
    coordinate on the circle. -/
theorem side_mul_hessKernelW_longitudinalStiffness_eq (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) :
    (Nc μ : ℝ) * stiffnessCoeff (N := Nc) (hessKernelW G a β Nf ω R) μ μ =
      -(1 / 2) * ((∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z) *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2) :=
  side_mul_longitudinalStiffness_eq (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e') μ

/-- **`PML1` (`hessKernelW_transverse_add_two_mixed_eq`).** THE RELATION IN A COORDINATE PLANE
    WITH A WEIGHT, EXACT. -/
theorem hessKernelW_transverse_add_two_mixed_eq (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) {α γ : Fin 4} (hαγ : α ≠ γ) :
    stiffnessCoeff (N := Nc) (hessKernelW G a β Nf ω R) γ α +
        2 * stiffTensor (N := Nc) (crossKernel (hessKernelW G a β Nf ω R) γ α) α γ =
      -(1 / 2) * (1 / 2 * ∑ z : Site4D Nc,
          dirKernel (hessKernelW G a β Nf ω R) γ z * antiDef (z α) -
        ∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) γ α z *
          (seamA (z α) * centredCoord (z γ))) :=
  transverse_add_two_mixed_eq (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e') hαγ
    (fun z ↦ dirKernel_hessKernelW_neg G hNf a β hω_shift R γ z)

/-- **`PML1` (`abs_hessKernelW_transverse_add_two_mixed_le`).** THE BOUND IN A COORDINATE
    PLANE WITH A WEIGHT. -/
theorem abs_hessKernelW_transverse_add_two_mixed_le (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) {α γ : Fin 4} (hαγ : α ≠ γ) (hn : 2 ≤ Nc α) (hm : 2 ≤ Nc γ) :
    |stiffnessCoeff (N := Nc) (hessKernelW G a β Nf ω R) γ α +
        2 * stiffTensor (N := Nc) (crossKernel (hessKernelW G a β Nf ω R) γ α) α γ| ≤
      1 / 2 * ((Nc α : ℝ) / 2 * farAbs (N := Nc) (dirKernel (hessKernelW G a β Nf ω R) γ) α +
        (((Nc α : ℝ) / 2) ^ 2 + (Nc α : ℝ) / 2) * ((Nc γ : ℝ) + 1) *
          farAbs (N := Nc) (dirKernel (hessKernelW G a β Nf ω R) γ) γ +
        ((Nc α : ℝ) + 1) * (2 * (Nc α : ℝ) + 2) * ((Nc γ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel (hessKernelW G a β Nf ω R) γ α) α) :=
  abs_transverse_add_two_mixed_le (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e') hαγ
    (fun z ↦ dirKernel_hessKernelW_neg G hNf a β hω_shift R γ z) hn hm

/-! ## Section 2 (`PML2`). At every rung of the ladder -/

/-- **`PML2` (`side_mul_hessKernelW_longitudinalStiffness_eq_ladder`).** AT EVERY RUNG OF THE
    LADDER the longitudinal stiffness is minus half the total of the kernel times the second
    moment of the circle over the side, exactly. -/
theorem side_mul_hessKernelW_longitudinalStiffness_eq_ladder (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (μ : Fin 4) :
    (Nc μ : ℝ) * stiffnessCoeff (N := Nc)
        (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ μ =
      -(1 / 2) * ((∑ z : Site4D Nc, dirKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z) *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2) := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact side_mul_hessKernelW_longitudinalStiffness_eq G hNf hs hs_conj a β hc hpos hinv R μ

/-- **`PML2` (`hessKernelW_transverse_add_two_mixed_eq_ladder`).** AT EVERY RUNG OF THE LADDER
    the relation in a coordinate plane, exact. -/
theorem hessKernelW_transverse_add_two_mixed_eq_ladder (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) {α γ : Fin 4} (hαγ : α ≠ γ) :
    stiffnessCoeff (N := Nc)
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ α +
        2 * stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ α) α γ =
      -(1 / 2) * (1 / 2 * ∑ z : Site4D Nc,
          dirKernel (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ z *
            antiDef (z α) -
        ∑ z : Site4D Nc,
          dirKernel (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ z *
            ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D Nc,
          crossKernel (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R)
            γ α z * (seamA (z α) * centredCoord (z γ))) := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessKernelW_transverse_add_two_mixed_eq G hNf hs hs_conj a β hc hpos hinv
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r (dblSite4D v) U) R hαγ

/-- **`PML2` (`abs_hessKernelW_transverse_add_two_mixed_le_ladder`).** AT EVERY RUNG OF THE
    LADDER the bound of the relation in a coordinate plane by the absolute sums over the
    layers at half the side. -/
theorem abs_hessKernelW_transverse_add_two_mixed_le_ladder (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) {α γ : Fin 4} (hαγ : α ≠ γ) (hn : 2 ≤ Nc α) (hm : 2 ≤ Nc γ) :
    |stiffnessCoeff (N := Nc)
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ α +
        2 * stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ α) α γ| ≤
      1 / 2 * ((Nc α : ℝ) / 2 * farAbs (N := Nc) (dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ) α +
        (((Nc α : ℝ) / 2) ^ 2 + (Nc α : ℝ) / 2) * ((Nc γ : ℝ) + 1) *
          farAbs (N := Nc) (dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ) γ +
        ((Nc α : ℝ) + 1) * (2 * (Nc α : ℝ) + 2) * ((Nc γ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) γ α) α) := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact abs_hessKernelW_transverse_add_two_mixed_le G hNf hs hs_conj a β hc hpos hinv
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r (dblSite4D v) U) R hαγ
    hn hm

end

end Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D
