/-
  Aperanton.LongitudinalStiffnessOfTheIntegratedSliceFromTheGaugeNullLaw4D
  A link field of one direction that varies along its own direction as a forward difference
  is a lattice gradient, so the Hessian form of the integrated slice vanishes on it: the
  longitudinal entry of the stiffness is bounded by the mass and the fourth moment.
-/
import Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

set_option linter.style.header false

/-!
# The longitudinal stiffness of the integrated slice, from the gauge-null law

## What it binds
The Hessian form `hessForm` of the integrated slice of one block step at the unit coarse
field, its gauge-null law `hessForm_gradient_left`, its kernel `hessKernel`, the profile field
`profileField`, the form on a profile of one coordinate with `stiffnessCoeff`, `fourthMoment`,
`incSq`, `inc2Sq`, and the bound `hessMomentBound` of the moments of the kernel.

## What it proves
* `LGS1` (`coordDiff`, `coordDiff_congr`, `gradient_coordFunction_eq_profileField`). For a
  function `φ` of the coordinate `μ`, the lattice gradient of `x ↦ φ (x μ)` is the profile
  field of the direction `μ` with the profile `φ (x μ + 1) − φ (x μ)`: a field of one
  direction that varies along its own direction as a forward difference is a gradient.
* `LGS2` (`hessForm_profileField_coordDiff_left`). THE HESSIAN FORM VANISHES ON IT, against
  every link field in the other slot.
* `LGS3` (`abs_total_add_longitudinalStiffness_le`, `abs_mul_le_of_abs_add_le`,
  `abs_longitudinalStiffness_mul_le`). TRANSVERSALITY AT THE SECOND ORDER. With `u` the forward
  difference of `φ`: the total of the kernel times the squared norm of `u`, plus the
  longitudinal stiffness `stiffnessCoeff … μ μ` times the squared increments of `u`, is at
  most one eighth of the fourth moment times the squared second increments of `u`. So
  `|κ_μμ| I₁(u) ≤ |Σ_z k z| Σ_x u(x)² + (1/8) M₄ I₂(u)` for EVERY function `φ` of the
  coordinate.
* `LGS4` (`abs_longitudinalStiffness_mul_le_simpleGroup`,
  `abs_longitudinalStiffness_mul_le_closedForm`). The same on every compact connected simple
  Lie group along every tangent vector, and with the fourth moment replaced by
  `hessMomentBound` at `p = 4`.

## How it meets the other roots
On a cubic torus the stiffness tensor of one direction has one transverse entry and one
longitudinal entry under the axis permutations. The Maxwell form asks the longitudinal entry
to be zero. `LGS3` is that statement in the form the kernel gives with no decay assumed: the
longitudinal entry times the squared increments of any forward difference is controlled by
the mass coefficient, which is exponentially small, and by the fourth moment times the
squared second increments, which are of two orders more in the wave number.

## Its strength
`LGS1` to `LGS3` take no named hypothesis: the plaquette function is continuous and invariant
under conjugation, the fine torus is the doubled coarse torus. `LGS4` takes none. No profile
is chosen here: the inequality holds for every `φ`, and its reading on the lowest mode of the
circle is an instance. The transverse entries and the entries between two different
coordinates are not treated. The count read from the finish line of the named statements
stays seven.

## The domain of the theorems
`LGS1`: every four-dimensional torus. `LGS2`, `LGS3`: every compact second-countable
Hausdorff group with a regular one-parameter subgroup and a continuous class function as
plaquette function, every doubled torus, every sharpness and coupling. `LGS4`: every compact
connected simple Lie group; the closed form with the kernel's sharpness `a_ker β`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, `β ≥ β_sh`, `c_sw β ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.LongitudinalStiffnessOfTheIntegratedSliceFromTheGaugeNullLaw4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

noncomputable section

/-! ## Section 1 (`LGS1`). A forward difference along its own direction is a gradient -/

/-- **`LGS1` (`coordDiff`).** The forward difference, along the coordinate `μ`, of a function
    of that coordinate, read as a profile on the torus. -/
def coordDiff {N : Fin 4 → ℕ} (μ : Fin 4) (φ : ZMod (N μ) → ℝ) : Site4D N → ℝ :=
  fun x ↦ φ (x μ + 1) - φ (x μ)

/-- **`LGS1` (`coordDiff_congr`).** The forward difference reads the coordinate `μ` alone. -/
theorem coordDiff_congr {N : Fin 4 → ℕ} (μ : Fin 4) (φ : ZMod (N μ) → ℝ) (x y : Site4D N)
    (h : x μ = y μ) : coordDiff μ φ x = coordDiff μ φ y := by
  unfold coordDiff
  rw [h]

/-- **`LGS1` (`gradient_coordFunction_eq_profileField`).** The lattice gradient of a function
    of the coordinate `μ` is the profile field of the direction `μ` with its forward
    difference as profile. -/
theorem gradient_coordFunction_eq_profileField {N : Fin 4 → ℕ} (μ : Fin 4)
    (φ : ZMod (N μ) → ℝ) :
    (fun ℓ : Link4D N ↦ φ ((shiftSite4D ℓ.1 ℓ.2) μ) - φ (ℓ.1 μ)) =
      profileField μ (coordDiff μ φ) := by
  funext ℓ
  obtain ⟨x, ν⟩ := ℓ
  unfold profileField coordDiff shiftSite4D
  by_cases h : ν = μ
  · subst h
    simp
  · have h' : μ ≠ ν := fun e ↦ h e.symm
    simp [h, Function.update_of_ne h']

/-! ## Section 2 (`LGS2`). The Hessian form vanishes on it -/

/-- **`LGS2` (`hessForm_profileField_coordDiff_left`).** THE HESSIAN FORM OF THE INTEGRATED
    SLICE VANISHES on the profile field of a forward difference along its own direction,
    against every link field. -/
theorem hessForm_profileField_coordDiff_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (φ : ZMod (Nc μ) → ℝ) (B : Link4D Nc → ℝ) :
    hessForm G a β Nf R (profileField μ (coordDiff μ φ)) B = 0 := by
  rw [← gradient_coordFunction_eq_profileField μ φ]
  exact hessForm_gradient_left G hNf hs hs_conj a β R (fun x : Site4D Nc ↦ φ (x μ)) B

/-! ## Section 3 (`LGS3`). Transversality at the second order -/

/-- **`LGS3` (`abs_total_add_longitudinalStiffness_le`).** TRANSVERSALITY AT THE SECOND ORDER:
    for the forward difference `u` of a function of the coordinate `μ`, the total of the
    kernel times the squared norm of `u` plus the longitudinal stiffness times the squared
    increments of `u` is at most one eighth of the fourth moment times the squared second
    increments of `u`. -/
theorem abs_total_add_longitudinalStiffness_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (φ : ZMod (Nc μ) → ℝ) :
    |(∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) *
          ∑ x : Site4D Nc, coordDiff μ φ x ^ 2 +
        stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ μ *
          incSq (coordDiff μ φ) (coordStep μ)| ≤
      1 / 8 * (fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ *
        inc2Sq (coordDiff μ φ) (coordStep μ)) := by
  have h := abs_hessForm_coordProfile_sub_le G hNf hs a β R μ μ (coordDiff μ φ)
    (fun x y hxy ↦ coordDiff_congr μ φ x y hxy)
  rw [hessForm_profileField_coordDiff_left G hNf hs hs_conj a β R μ φ, zero_sub, abs_neg] at h
  exact h

/-- **`LGS3` (`abs_mul_le_of_abs_add_le`).** From `|T S + κ I| ≤ E` with `S, I ≥ 0`:
    `|κ| I ≤ |T| S + E`. -/
theorem abs_mul_le_of_abs_add_le {T S κ I E : ℝ} (hI : 0 ≤ I) (hS : 0 ≤ S)
    (h : |T * S + κ * I| ≤ E) : |κ| * I ≤ |T| * S + E := by
  have h1 := abs_sub (T * S + κ * I) (T * S)
  rw [add_sub_cancel_left] at h1
  rw [abs_mul, abs_of_nonneg hI] at h1
  rw [abs_mul T S, abs_of_nonneg hS] at h1
  linarith

/-- **`LGS3` (`abs_longitudinalStiffness_mul_le`).** THE LONGITUDINAL STIFFNESS times the
    squared increments of any forward difference is at most the absolute total of the kernel
    times its squared norm plus one eighth of the fourth moment times its squared second
    increments. -/
theorem abs_longitudinalStiffness_mul_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (φ : ZMod (Nc μ) → ℝ) :
    |stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ μ| *
        incSq (coordDiff μ φ) (coordStep μ) ≤
      |∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z| *
          ∑ x : Site4D Nc, coordDiff μ φ x ^ 2 +
        1 / 8 * (fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ *
          inc2Sq (coordDiff μ φ) (coordStep μ)) := by
  have hI : 0 ≤ incSq (coordDiff μ φ) (coordStep (N := Nc) μ) := by
    unfold incSq
    exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hS : 0 ≤ ∑ x : Site4D Nc, coordDiff μ φ x ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  exact abs_mul_le_of_abs_add_le hI hS
    (abs_total_add_longitudinalStiffness_le G hNf hs hs_conj a β R μ φ)

/-! ## Section 4 (`LGS4`). On the simple groups, and with the moments in closed form -/

/-- **`LGS4` (`abs_longitudinalStiffness_mul_le_simpleGroup`).** The bound of the longitudinal
    stiffness on every simple group of the target, along every tangent vector. -/
theorem abs_longitudinalStiffness_mul_le_simpleGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (μ : Fin 4) (φ : ZMod (Nc μ) → ℝ) :
    |stiffnessCoeff (N := Nc)
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ μ| *
        incSq (coordDiff μ φ) (coordStep μ) ≤
      |∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z| *
          ∑ x : Site4D Nc, coordDiff μ φ x ^ 2 +
        1 / 8 * (fourthMoment (N := Nc)
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ μ *
          inc2Sq (coordDiff μ φ) (coordStep μ)) :=
  abs_longitudinalStiffness_mul_le (carrierRange L) hNf (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) a β
    (simpleGroupOneParamRegular L X) μ φ

/-- **`LGS4` (`abs_longitudinalStiffness_mul_le_closedForm`).** THE LONGITUDINAL STIFFNESS OF
    THE INTEGRATED SLICE AT THE FIRST RUNG, with the fourth moment in closed form: for every
    function `φ` of the coordinate `μ`, with `u` its forward difference,
    `|κ_μμ| I₁(u) ≤ |Σ_z k z| Σ_x u(x)² + (1/8) hessMomentBound I₂(u)`. -/
theorem abs_longitudinalStiffness_mul_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L) (φ : ZMod (Nc μ) → ℝ),
        |stiffnessCoeff (N := Nc)
              (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) μ μ| *
            incSq (coordDiff μ φ) (coordStep μ) ≤
          |∑ z : Site4D Nc, dirKernel
              (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) μ z| *
              ∑ x : Site4D Nc, coordDiff μ φ x ^ 2 +
            1 / 8 * (hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
              (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
              (∑ z : Site4D Nc, centredNorm z ^ 4) *
              inc2Sq (coordDiff μ φ) (coordStep μ)) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc X φ
  have h1 := abs_longitudinalStiffness_mul_le_simpleGroup L hNf (a_ker * β) β X μ φ
  have h2 := fourthMoment_le_sum_centredNorm (N := Nc)
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ μ
  have h3 := hmom hNf μ hβ hβc X 4 (by norm_num)
  have hI : 0 ≤ inc2Sq (coordDiff μ φ) (coordStep (N := Nc) μ) := by
    unfold inc2Sq
    exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) hI
  linarith

end

end Aperanton.LongitudinalStiffnessOfTheIntegratedSliceFromTheGaugeNullLaw4D
