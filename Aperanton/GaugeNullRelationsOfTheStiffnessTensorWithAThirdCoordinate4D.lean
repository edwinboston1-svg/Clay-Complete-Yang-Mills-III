/-
  Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
  The relations that the gauge-null law forces on the entries of the stiffness tensor of a
  kernel on the links in every row: the entries along the direction's own coordinate, the law
  on a product of three coordinate functions with the cyclic relation of three coordinates,
  the relation of two coordinates, and the transposition of the row and the direction of a
  symmetric kernel that is invariant under the translations; all of them at every rung of the
  ladder.
-/
import Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D
import Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

set_option linter.style.header false

/-!
# The gauge-null relations of the stiffness tensor with a third coordinate

## What it binds
A kernel `q` on the links of a torus, its cross kernels `crossKernel q μ' ν` (the row `μ'`,
the direction `ν`), their stiffness tensors `stiffTensor k ρ σ = −½ Σ_z k z c(z_ρ) c(z_σ)`
in the centred coordinates, the gauge-null law, the defects `wrapDef`, `seamA`, `antiDef` of
the centred coordinate, the far absolute sums `farAbs`, the Hessian kernel `hessKernelW` of
the integrated slice and the ladder's effective weight `iterStapledBoltzmann4D`.

## What it proves
* `GTC0` (`rowKernel`, `rowKernel_gaugeNull`, `crossKernel_rowKernel`). The kernel with every
  row read at one direction `μ'` is gauge-null with the kernel, and its cross kernels are the
  cross kernels of the row `μ'`: a statement about the row equal to the direction holds in
  every row.
* `GTC1` (`side_mul_crossTensor_own_eq`, `abs_crossTensor_own_le_total`,
  `side_mul_crossFirstMoment_own_eq`). IN EVERY ROW, EXACTLY: the side `n_ν` times the entry
  `(ν, ν)` of the tensor of the cross kernel of the direction `ν` is minus half its total
  times `Σ_t c(t)²`; the entry is at most `n_ν² / 8` times the absolute total; the first
  moment along `ν` is the total times `Σ_t c(t)` over the side.
* `GTC2` (`sum_fin4_eq_three`, `gaugeNull_three_coord`). THE GAUGE-NULL LAW ON A PRODUCT OF
  THREE COORDINATE FUNCTIONS, in every row.
* `GTC3` (`cyclic_three_coord_eq`, `abs_cyclic_three_coord_le`). THE CYCLIC RELATION OF THREE
  COORDINATES: for pairwise different `α`, `γ`, `ρ` and every row `μ'`,
  `T(μ'α; γ, ρ) + T(μ'γ; α, ρ) + T(μ'ρ; α, γ)` is half of three sums whose terms carry the
  defect of one step, and is at most a polynomial in the three sides times the absolute sums
  over the layers at half the side.
* `GTC4` (`plane_secondMoment_relation_row`, `two_mixed_add_square_row_eq`,
  `abs_two_mixed_add_square_row_le`, `firstMoment_pair_row_eq`). THE RELATION OF TWO
  COORDINATES IN EVERY ROW: `2 T(μ'α; α, γ) + T(μ'γ; α, α)` is minus half the first moment of
  the cross kernel of the direction `γ` along `α`, up to the layers at half the side; and the
  two first moments of a pair of directions add up to such sums.
* `GTC5` (`crossKernel_neg_of_symm_translation`, `sum_crossKernel_transpose`,
  `firstMoment_transpose_eq`, `stiffTensor_transpose_eq`,
  `abs_stiffTensor_transpose_sub_le`). FOR A SYMMETRIC KERNEL THAT IS INVARIANT UNDER THE
  TRANSLATIONS: the cross kernel of the row `μ` and the direction `ν` at `−z` is the cross
  kernel of the row `ν` and the direction `μ` at `z`; the tensors of the two differ by sums
  over the layers at half the side, and the first moments are opposite up to such a sum.
* `GTC6` (`hessKernelW_gaugeNull_symm_translation_ladder` and the three forms `_ladder`). AT
  EVERY RUNG OF THE LADDER the Hessian kernel of the integrated slice is gauge-null,
  symmetric and invariant under the translations, with no hypothesis; so every statement
  above holds for it.

## How it meets the other roots
The Maxwell form `κ (p² δ_μν − p_μ p_ν)` asks `T(μ'ν; ν, ν) = 0` for `μ' ≠ ν`, and zero for
every entry with a third coordinate. The first holds up to the total of the cross kernel
(`GTC1`). For the entries with a third coordinate the gauge-null law gives the cyclic
relation and the relation of two coordinates in the row of the third (`GTC3`, `GTC4`):
relations between these entries, which leave one number free. That number is the
coefficient of the second invariant form of the curvature under the axis permutations.

## Its strength
No named hypothesis. `GTC0` to `GTC4`: a gauge-null kernel. `GTC5`: a symmetric kernel that
is invariant under the translations. The sums over the layers at half the side are not
bounded here by the decay of the kernel, and the reduction of the entries with a third
coordinate to one number on a cubic torus is not treated here. The count read from the
finish line of the named statements stays seven.

## The domain of the theorems
`GTC0` to `GTC5`: every torus (sides at least 2 along the coordinates of a bound). `GTC6`:
every compact second-countable Hausdorff group with a regular one-parameter subgroup and a
continuous class function as plaquette function, every doubled torus, every sharpness and
coupling, every rung.
-/

set_option autoImplicit false

namespace Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D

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
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
open Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D

noncomputable section

/-! ## Section 0 (`GTC0`). The kernel with every row read at one direction -/

/-- **`GTC0` (`rowKernel`).** The kernel with every row read at the direction `μ'`. -/
def rowKernel {N : Fin 4 → ℕ} (q : Link4D N → Link4D N → ℝ) (μ' : Fin 4) :
    Link4D N → Link4D N → ℝ := fun e' e ↦ q (e'.1, μ') e

/-- **`GTC0` (`rowKernel_gaugeNull`).** The row kernel of a gauge-null kernel is gauge-null. -/
theorem rowKernel_gaugeNull {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) (φ : Site4D N → ℝ) (e' : Link4D N) :
    ∑ e : Link4D N, rowKernel q μ' e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 :=
  hG φ (e'.1, μ')

/-- **`GTC0` (`crossKernel_rowKernel`).** Every cross kernel of the row kernel is the cross
    kernel of the row `μ'`. -/
theorem crossKernel_rowKernel {N : Fin 4 → ℕ} (q : Link4D N → Link4D N → ℝ)
    (μ' ν' ν : Fin 4) (z : Site4D N) :
    crossKernel (rowKernel q μ') ν' ν z = crossKernel q μ' ν z := rfl

/-! ## Section 1 (`GTC1`). The entries along the direction's own coordinate, in every row -/

/-- **`GTC1` (`side_mul_crossTensor_own_eq`).** IN EVERY ROW, EXACTLY: the side along `ν`
    times the entry `(ν, ν)` of the stiffness tensor of the cross kernel of the row `μ'` and
    the direction `ν` is minus half the total of that cross kernel times the second moment of
    the centred coordinate on the circle. -/
theorem side_mul_crossTensor_own_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) :
    (N ν : ℝ) * stiffTensor (crossKernel q μ' ν) ν ν =
      -(1 / 2) * ((∑ z : Site4D N, crossKernel q μ' ν z) *
        ∑ t : ZMod (N ν), centredCoord t ^ 2) := by
  have h := side_mul_longitudinalStiffness_eq (rowKernel q μ') (rowKernel_gaugeNull q hG μ') ν
  rw [stiffnessCoeff_eq_stiffTensor] at h
  exact h

/-- **`GTC1` (`abs_crossTensor_own_le_total`).** In every row the entry `(ν, ν)` of the tensor
    of the cross kernel of the direction `ν` is at most the absolute total of that cross
    kernel times `n² / 8`. -/
theorem abs_crossTensor_own_le_total {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) :
    |stiffTensor (crossKernel q μ' ν) ν ν| ≤
      |∑ z : Site4D N, crossKernel q μ' ν z| * (N ν : ℝ) ^ 2 / 8 := by
  have h := abs_longitudinalStiffness_le_total (rowKernel q μ')
    (rowKernel_gaugeNull q hG μ') ν
  rw [stiffnessCoeff_eq_stiffTensor] at h
  exact h

/-- **`GTC1` (`side_mul_crossFirstMoment_own_eq`).** In every row the side along `ν` times the
    first moment of the cross kernel of the direction `ν` along `ν` is its total times the
    sum of the centred coordinate over the circle. -/
theorem side_mul_crossFirstMoment_own_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) :
    (N ν : ℝ) * ∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν) =
      (∑ z : Site4D N, crossKernel q μ' ν z) * ∑ t : ZMod (N ν), centredCoord t := by
  have e1 : ∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν) =
      layerMarginal (rowKernel q μ') ν 0 * ∑ t : ZMod (N ν), centredCoord t :=
    sum_dirKernel_mul_layer_fun (rowKernel q μ') (rowKernel_gaugeNull q hG μ') ν
      (fun t ↦ centredCoord t)
  have e2 : ∑ z : Site4D N, crossKernel q μ' ν z =
      (N ν : ℝ) * layerMarginal (rowKernel q μ') ν 0 :=
    sum_dirKernel_eq_side_mul_layerMarginal (rowKernel q μ') (rowKernel_gaugeNull q hG μ') ν
  rw [e1, e2]
  ring

/-! ## Section 2 (`GTC2`). The gauge-null law on a product of three coordinate functions -/

/-- **`GTC2` (`sum_fin4_eq_three`).** A sum over the four directions whose terms vanish off
    three pairwise different directions is the sum of the three terms. -/
theorem sum_fin4_eq_three {t : Fin 4 → ℝ} {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ)
    (hγρ : γ ≠ ρ) (h0 : ∀ c : Fin 4, c ≠ α → c ≠ γ → c ≠ ρ → t c = 0) :
    ∑ μ : Fin 4, t μ = t α + t γ + t ρ := by
  have h1 : ∑ μ ∈ (Finset.univ : Finset (Fin 4)).erase α, t μ = t γ + t ρ := by
    refine Finset.sum_eq_add γ ρ hγρ (fun c hc hne ↦ ?_) (fun hnot ↦ ?_) (fun hnot ↦ ?_)
    · exact h0 c (Finset.mem_erase.mp hc).1 hne.1 hne.2
    · exact absurd (Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩) hnot
    · exact absurd (Finset.mem_erase.mpr ⟨hαρ.symm, Finset.mem_univ ρ⟩) hnot
  rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ α), h1]
  ring

/-- **`GTC2` (`gaugeNull_three_coord`).** THE GAUGE-NULL LAW ON A PRODUCT OF THREE COORDINATE
    FUNCTIONS: for three pairwise different coordinates `α`, `γ`, `ρ`, in every row, the three
    cross kernels of the directions `α`, `γ`, `ρ`, each against the product in which the
    function of its own coordinate is replaced by its forward difference, add up to zero. -/
theorem gaugeNull_three_coord {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ)
    (f : ZMod (N α) → ℝ) (g : ZMod (N γ) → ℝ) (h : ZMod (N ρ) → ℝ) :
    ∑ z : Site4D N, crossKernel q μ' α z * ((f (z α + 1) - f (z α)) * g (z γ) * h (z ρ)) +
        ∑ z : Site4D N, crossKernel q μ' γ z * (f (z α) * (g (z γ + 1) - g (z γ)) * h (z ρ)) +
        ∑ z : Site4D N, crossKernel q μ' ρ z * (f (z α) * g (z γ) * (h (z ρ + 1) - h (z ρ))) =
      0 := by
  have hz : ∀ c : Fin 4, c ≠ α → c ≠ γ → c ≠ ρ →
      ∑ z : Site4D N, crossKernel q μ' c z *
        (f ((shiftSite4D z c) α) * g ((shiftSite4D z c) γ) * h ((shiftSite4D z c) ρ) -
          f (z α) * g (z γ) * h (z ρ)) = 0 := fun c hcα hcγ hcρ ↦ by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [shift_coord_ne z hcα.symm, shift_coord_ne z hcγ.symm, shift_coord_ne z hcρ.symm,
      sub_self, mul_zero]
  have h3 := sum_fin4_eq_three (t := fun μ ↦ ∑ z : Site4D N, crossKernel q μ' μ z *
      (f ((shiftSite4D z μ) α) * g ((shiftSite4D z μ) γ) * h ((shiftSite4D z μ) ρ) -
        f (z α) * g (z γ) * h (z ρ))) hαγ hαρ hγρ hz
  have h0 := gaugeNull_row_dir_sum q hG μ' (fun z ↦ f (z α) * g (z γ) * h (z ρ))
  have eα : ∑ z : Site4D N, crossKernel q μ' α z *
        (f ((shiftSite4D z α) α) * g ((shiftSite4D z α) γ) * h ((shiftSite4D z α) ρ) -
          f (z α) * g (z γ) * h (z ρ)) =
      ∑ z : Site4D N, crossKernel q μ' α z * ((f (z α + 1) - f (z α)) * g (z γ) * h (z ρ)) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [shift_coord_same, shift_coord_ne z hαγ.symm, shift_coord_ne z hαρ.symm]
      ring
  have eγ : ∑ z : Site4D N, crossKernel q μ' γ z *
        (f ((shiftSite4D z γ) α) * g ((shiftSite4D z γ) γ) * h ((shiftSite4D z γ) ρ) -
          f (z α) * g (z γ) * h (z ρ)) =
      ∑ z : Site4D N, crossKernel q μ' γ z * (f (z α) * (g (z γ + 1) - g (z γ)) * h (z ρ)) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [shift_coord_same, shift_coord_ne z hαγ, shift_coord_ne z hγρ.symm]
      ring
  have eρ : ∑ z : Site4D N, crossKernel q μ' ρ z *
        (f ((shiftSite4D z ρ) α) * g ((shiftSite4D z ρ) γ) * h ((shiftSite4D z ρ) ρ) -
          f (z α) * g (z γ) * h (z ρ)) =
      ∑ z : Site4D N, crossKernel q μ' ρ z * (f (z α) * g (z γ) * (h (z ρ + 1) - h (z ρ))) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [shift_coord_same, shift_coord_ne z hαρ, shift_coord_ne z hγρ]
      ring
  rw [← eα, ← eγ, ← eρ]
  exact h3.symm.trans h0

/-! ## Section 3 (`GTC3`). The cyclic relation of three coordinates -/

/-- **`GTC3` (`cyclic_three_coord_eq`).** THE CYCLIC RELATION OF THREE COORDINATES, EXACT: for
    a gauge-null kernel, three pairwise different coordinates and every row, the three mixed
    entries of the stiffness tensors of the cross kernels of the three directions, each at
    the two other coordinates, add up to half of three sums whose terms carry the defect of
    one step. -/
theorem cyclic_three_coord_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ) :
    stiffTensor (crossKernel q μ' α) γ ρ + stiffTensor (crossKernel q μ' γ) α ρ +
        stiffTensor (crossKernel q μ' ρ) α γ =
      1 / 2 * (∑ z : Site4D N, crossKernel q μ' α z *
          (wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ)) +
        ∑ z : Site4D N, crossKernel q μ' γ z *
          (centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ)) +
        ∑ z : Site4D N, crossKernel q μ' ρ z *
          (centredCoord (z α) * centredCoord (z γ) * wrapDef (z ρ))) := by
  have P : ∑ z : Site4D N, crossKernel q μ' α z *
        ((centredCoord (z α + 1) - centredCoord (z α)) * centredCoord (z γ) *
          centredCoord (z ρ)) +
      ∑ z : Site4D N, crossKernel q μ' γ z *
        (centredCoord (z α) * (centredCoord (z γ + 1) - centredCoord (z γ)) *
          centredCoord (z ρ)) +
      ∑ z : Site4D N, crossKernel q μ' ρ z *
        (centredCoord (z α) * centredCoord (z γ) *
          (centredCoord (z ρ + 1) - centredCoord (z ρ))) = 0 :=
    gaugeNull_three_coord q hG μ' hαγ hαρ hγρ (fun t ↦ centredCoord t)
      (fun t ↦ centredCoord t) (fun t ↦ centredCoord t)
  have s1 : ∑ z : Site4D N, crossKernel q μ' α z *
        ((centredCoord (z α + 1) - centredCoord (z α)) * centredCoord (z γ) *
          centredCoord (z ρ)) =
      ∑ z : Site4D N, crossKernel q μ' α z * centredCoord (z γ) * centredCoord (z ρ) +
        ∑ z : Site4D N, crossKernel q μ' α z *
          (wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_succ_eq (z α)]
    ring
  have s2 : ∑ z : Site4D N, crossKernel q μ' γ z *
        (centredCoord (z α) * (centredCoord (z γ + 1) - centredCoord (z γ)) *
          centredCoord (z ρ)) =
      ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) * centredCoord (z ρ) +
        ∑ z : Site4D N, crossKernel q μ' γ z *
          (centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_succ_eq (z γ)]
    ring
  have s3 : ∑ z : Site4D N, crossKernel q μ' ρ z *
        (centredCoord (z α) * centredCoord (z γ) *
          (centredCoord (z ρ + 1) - centredCoord (z ρ))) =
      ∑ z : Site4D N, crossKernel q μ' ρ z * centredCoord (z α) * centredCoord (z γ) +
        ∑ z : Site4D N, crossKernel q μ' ρ z *
          (centredCoord (z α) * centredCoord (z γ) * wrapDef (z ρ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_succ_eq (z ρ)]
    ring
  unfold stiffTensor
  linarith

/-- **`GTC3` (`abs_mul_two_le`).** The absolute value of a product of two factors is at most
    the product of their bounds. -/
theorem abs_mul_two_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- **`GTC3` (`abs_mul_three_le`).** The absolute value of a product of three factors is at
    most the product of their bounds. -/
theorem abs_mul_three_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  have hAB : 0 ≤ A * B := (abs_nonneg (a * b)).trans (abs_mul_two_le ha hb)
  rw [abs_mul]
  exact mul_le_mul (abs_mul_two_le ha hb) hc (abs_nonneg c) hAB

/-- **`GTC3` (`abs_seamA_le`).** The defect of the square of the centred coordinate under one
    step is at most `(n + 1)(2n + 2)`. -/
theorem abs_seamA_le {n : ℕ} [NeZero n] (t : ZMod n) :
    |seamA t| ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
  unfold seamA
  have a1 := abs_wrapDef_le t
  have a2 : |2 * centredCoord t + 1 + wrapDef t| ≤ 2 * (n : ℝ) + 2 := by
    have b1 := abs_le.mp (abs_centredCoord_le_half t)
    have b2 := abs_le.mp a1
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  exact abs_mul_two_le a1 a2

/-- **`GTC3` (`abs_cyclic_three_coord_le`).** THE BOUND OF THE CYCLIC RELATION: on a torus
    with sides at least 2 along the three coordinates, the cyclic sum of the three mixed
    entries is at most a polynomial in the three sides times the absolute sums of the three
    cross kernels over the layers at half the side. -/
theorem abs_cyclic_three_coord_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ)
    (hα : 2 ≤ N α) (hγ : 2 ≤ N γ) (hρ : 2 ≤ N ρ) :
    |stiffTensor (crossKernel q μ' α) γ ρ + stiffTensor (crossKernel q μ' γ) α ρ +
        stiffTensor (crossKernel q μ' ρ) α γ| ≤
      1 / 2 * (((N α : ℝ) + 1) * ((N γ : ℝ) / 2) * ((N ρ : ℝ) / 2) *
          farAbs (crossKernel q μ' α) α +
        (N α : ℝ) / 2 * ((N γ : ℝ) + 1) * ((N ρ : ℝ) / 2) * farAbs (crossKernel q μ' γ) γ +
        (N α : ℝ) / 2 * ((N γ : ℝ) / 2) * ((N ρ : ℝ) + 1) *
          farAbs (crossKernel q μ' ρ) ρ) := by
  have h1 : |∑ z : Site4D N, crossKernel q μ' α z *
      (wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ))| ≤
      (((N α : ℝ) + 1) * ((N γ : ℝ) / 2) * ((N ρ : ℝ) / 2)) *
        farAbs (crossKernel q μ' α) α := by
    refine abs_sum_mul_farWeight_le (crossKernel q μ' α) α
      (fun z ↦ wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · exact abs_mul_three_le (abs_wrapDef_le (z α)) (abs_centredCoord_le_half (z γ))
        (abs_centredCoord_le_half (z ρ))
    · rw [wrapDef_eq_zero_of_not_far hα (z α) hz, zero_mul, zero_mul]
  have h2 : |∑ z : Site4D N, crossKernel q μ' γ z *
      (centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ))| ≤
      ((N α : ℝ) / 2 * ((N γ : ℝ) + 1) * ((N ρ : ℝ) / 2)) *
        farAbs (crossKernel q μ' γ) γ := by
    refine abs_sum_mul_farWeight_le (crossKernel q μ' γ) γ
      (fun z ↦ centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · exact abs_mul_three_le (abs_centredCoord_le_half (z α)) (abs_wrapDef_le (z γ))
        (abs_centredCoord_le_half (z ρ))
    · rw [wrapDef_eq_zero_of_not_far hγ (z γ) hz, mul_zero, zero_mul]
  have h3 : |∑ z : Site4D N, crossKernel q μ' ρ z *
      (centredCoord (z α) * centredCoord (z γ) * wrapDef (z ρ))| ≤
      ((N α : ℝ) / 2 * ((N γ : ℝ) / 2) * ((N ρ : ℝ) + 1)) *
        farAbs (crossKernel q μ' ρ) ρ := by
    refine abs_sum_mul_farWeight_le (crossKernel q μ' ρ) ρ
      (fun z ↦ centredCoord (z α) * centredCoord (z γ) * wrapDef (z ρ))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · exact abs_mul_three_le (abs_centredCoord_le_half (z α))
        (abs_centredCoord_le_half (z γ)) (abs_wrapDef_le (z ρ))
    · rw [wrapDef_eq_zero_of_not_far hρ (z ρ) hz, mul_zero]
  rw [cyclic_three_coord_eq q hG μ' hαγ hαρ hγρ, abs_mul]
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h12]
  have ha := abs_add_le
    (∑ z : Site4D N, crossKernel q μ' α z *
        (wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ)) +
      ∑ z : Site4D N, crossKernel q μ' γ z *
        (centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ)))
    (∑ z : Site4D N, crossKernel q μ' ρ z *
      (centredCoord (z α) * centredCoord (z γ) * wrapDef (z ρ)))
  have hb := abs_add_le
    (∑ z : Site4D N, crossKernel q μ' α z *
      (wrapDef (z α) * centredCoord (z γ) * centredCoord (z ρ)))
    (∑ z : Site4D N, crossKernel q μ' γ z *
      (centredCoord (z α) * wrapDef (z γ) * centredCoord (z ρ)))
  linarith

/-! ## Section 4 (`GTC4`). The relation of two coordinates in every row -/

/-- **`GTC4` (`plane_secondMoment_relation_row`).** THE SECOND MOMENTS OF TWO COORDINATES IN
    EVERY ROW: for a gauge-null kernel, every row `μ'` and two different coordinates `α`,
    `γ`, twice the mixed second moment of the cross kernel of the direction `α` plus the
    second moment along `α` of the cross kernel of the direction `γ` is the first moment of
    the latter along `α`, minus two sums in which every term carries a defect of one step. -/
theorem plane_secondMoment_relation_row {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ : Fin 4} (hαγ : α ≠ γ) :
    2 * ∑ z : Site4D N, crossKernel q μ' α z * centredCoord (z α) * centredCoord (z γ) +
        ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) ^ 2 =
      ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) -
        ∑ z : Site4D N, crossKernel q μ' γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D N, crossKernel q μ' α z * (seamA (z α) * centredCoord (z γ)) :=
  plane_secondMoment_relation (rowKernel q μ') (rowKernel_gaugeNull q hG μ') hαγ

/-- **`GTC4` (`two_mixed_add_square_row_eq`).** THE RELATION OF TWO COORDINATES IN EVERY ROW,
    ON THE STIFFNESS TENSORS: twice the mixed entry of the cross kernel of the direction `α`
    plus the entry `(α, α)` of the cross kernel of the direction `γ` is minus half of the
    first moment of the latter along `α` less two sums whose terms carry a defect. -/
theorem two_mixed_add_square_row_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ : Fin 4} (hαγ : α ≠ γ) :
    2 * stiffTensor (crossKernel q μ' α) α γ + stiffTensor (crossKernel q μ' γ) α α =
      -(1 / 2) * (∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) -
        ∑ z : Site4D N, crossKernel q μ' γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D N, crossKernel q μ' α z * (seamA (z α) * centredCoord (z γ))) := by
  have h := plane_secondMoment_relation_row q hG μ' hαγ
  have hsq : ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) * centredCoord (z α) =
      ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) ^ 2 :=
    Finset.sum_congr rfl fun z _ ↦ by ring
  unfold stiffTensor
  linarith

/-- **`GTC4` (`abs_two_mixed_add_square_row_le`).** THE BOUND OF THE RELATION OF TWO
    COORDINATES IN EVERY ROW: on a torus with sides at least 2 along `α` and `γ`, the two
    entries with half the first moment are at most a polynomial in the two sides times the
    absolute sums of the two cross kernels over the layers at half the side. -/
theorem abs_two_mixed_add_square_row_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ : Fin 4} (hαγ : α ≠ γ) (hn : 2 ≤ N α) (hm : 2 ≤ N γ) :
    |2 * stiffTensor (crossKernel q μ' α) α γ + stiffTensor (crossKernel q μ' γ) α α +
        1 / 2 * ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α)| ≤
      1 / 2 * ((((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2) * ((N γ : ℝ) + 1) *
          farAbs (crossKernel q μ' γ) γ +
        ((N α : ℝ) + 1) * (2 * (N α : ℝ) + 2) * ((N γ : ℝ) / 2) *
          farAbs (crossKernel q μ' α) α) := by
  have hcα : ∀ z : Site4D N, |centredCoord (z α)| ≤ (N α : ℝ) / 2 :=
    fun z ↦ abs_centredCoord_le_half (z α)
  have hB : |∑ z : Site4D N, crossKernel q μ' γ z *
      ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ))| ≤
      ((((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2) * ((N γ : ℝ) + 1)) *
        farAbs (crossKernel q μ' γ) γ := by
    refine abs_sum_mul_farWeight_le (crossKernel q μ' γ) γ
      (fun z ↦ (centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · have h1 : |centredCoord (z α) ^ 2 - centredCoord (z α)| ≤
          ((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2 := by
        have a1 := abs_sub (centredCoord (z α) ^ 2) (centredCoord (z α))
        have a2 : |centredCoord (z α) ^ 2| ≤ ((N α : ℝ) / 2) ^ 2 := by
          rw [abs_pow]
          exact sq_le_sq' (by linarith [abs_nonneg (centredCoord (z α)), hcα z]) (hcα z)
        linarith [hcα z]
      exact abs_mul_two_le h1 (abs_wrapDef_le (z γ))
    · rw [wrapDef_eq_zero_of_not_far hm (z γ) hz, mul_zero]
  have hC : |∑ z : Site4D N, crossKernel q μ' α z * (seamA (z α) * centredCoord (z γ))| ≤
      (((N α : ℝ) + 1) * (2 * (N α : ℝ) + 2) * ((N γ : ℝ) / 2)) *
        farAbs (crossKernel q μ' α) α := by
    refine abs_sum_mul_farWeight_le (crossKernel q μ' α) α
      (fun z ↦ seamA (z α) * centredCoord (z γ)) (fun z ↦ ?_) (fun z hz ↦ ?_)
    · exact abs_mul_two_le (abs_seamA_le (z α)) (abs_centredCoord_le_half (z γ))
    · unfold seamA
      rw [wrapDef_eq_zero_of_not_far hn (z α) hz, zero_mul, zero_mul]
  have e : 2 * stiffTensor (crossKernel q μ' α) α γ + stiffTensor (crossKernel q μ' γ) α α +
        1 / 2 * ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) =
      1 / 2 * (∑ z : Site4D N, crossKernel q μ' γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) +
        ∑ z : Site4D N, crossKernel q μ' α z * (seamA (z α) * centredCoord (z γ))) := by
    rw [two_mixed_add_square_row_eq q hG μ' hαγ]
    ring
  rw [e, abs_mul]
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h12]
  have habs := abs_add_le
    (∑ z : Site4D N, crossKernel q μ' γ z *
      ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)))
    (∑ z : Site4D N, crossKernel q μ' α z * (seamA (z α) * centredCoord (z γ)))
  linarith

/-- **`GTC4` (`firstMoment_pair_row_eq`).** THE FIRST MOMENTS OF A PAIR OF DIRECTIONS IN EVERY
    ROW: for two different coordinates `α`, `γ`, the first moment along `γ` of the cross
    kernel of the direction `α` plus the first moment along `α` of the cross kernel of the
    direction `γ` is minus two sums whose terms carry the defect of one step. -/
theorem firstMoment_pair_row_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ : Fin 4} (hαγ : α ≠ γ) :
    ∑ z : Site4D N, crossKernel q μ' α z * centredCoord (z γ) +
        ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) =
      -(∑ z : Site4D N, crossKernel q μ' α z * (wrapDef (z α) * centredCoord (z γ)) +
        ∑ z : Site4D N, crossKernel q μ' γ z * (centredCoord (z α) * wrapDef (z γ))) := by
  have P : ∑ z : Site4D N, crossKernel q μ' α z *
        ((centredCoord (z α + 1) - centredCoord (z α)) * centredCoord (z γ)) +
      ∑ z : Site4D N, crossKernel q μ' γ z *
        (centredCoord (z α) * (centredCoord (z γ + 1) - centredCoord (z γ))) = 0 :=
    gaugeNull_two_coord q hG μ' hαγ (fun t ↦ centredCoord t) (fun t ↦ centredCoord t)
  have s1 : ∑ z : Site4D N, crossKernel q μ' α z *
        ((centredCoord (z α + 1) - centredCoord (z α)) * centredCoord (z γ)) =
      ∑ z : Site4D N, crossKernel q μ' α z * centredCoord (z γ) +
        ∑ z : Site4D N, crossKernel q μ' α z * (wrapDef (z α) * centredCoord (z γ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_succ_eq (z α)]
    ring
  have s2 : ∑ z : Site4D N, crossKernel q μ' γ z *
        (centredCoord (z α) * (centredCoord (z γ + 1) - centredCoord (z γ))) =
      ∑ z : Site4D N, crossKernel q μ' γ z * centredCoord (z α) +
        ∑ z : Site4D N, crossKernel q μ' γ z * (centredCoord (z α) * wrapDef (z γ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [centredCoord_succ_eq (z γ)]
    ring
  linarith

/-! ## Section 5 (`GTC5`). The transposition of the row and the direction -/

/-- **`GTC5` (`crossKernel_neg_of_symm_translation`).** For a symmetric kernel that is
    invariant under the translations, the cross kernel of the row `μ` and the direction `ν`
    at the opposite site is the cross kernel of the row `ν` and the direction `μ`. -/
theorem crossKernel_neg_of_symm_translation {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν : Fin 4) (z : Site4D N) : crossKernel q μ ν (-z) = crossKernel q ν μ z := by
  unfold crossKernel
  have h := hT z (0 : Site4D N) (-z) μ ν
  rw [zero_add, neg_add_cancel] at h
  rw [← h]
  exact hS _ _

/-- **`GTC5` (`sum_crossKernel_transpose`).** A cross kernel against a function of the site is
    the transposed cross kernel against the function at the opposite site. -/
theorem sum_crossKernel_transpose {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν : Fin 4) (F : Site4D N → ℝ) :
    ∑ z : Site4D N, crossKernel q μ ν z * F z =
      ∑ z : Site4D N, crossKernel q ν μ z * F (-z) := by
  have h1 : ∑ z : Site4D N, crossKernel q μ ν (-z) * F (-z) =
      ∑ z : Site4D N, crossKernel q μ ν z * F z :=
    Equiv.sum_comp (Equiv.neg (Site4D N)) (fun z ↦ crossKernel q μ ν z * F z)
  rw [← h1]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [crossKernel_neg_of_symm_translation q hS hT μ ν z]

/-- **`GTC5` (`centredCoord_neg_eq`).** The centred coordinate of the opposite point is the
    defect of the reflection minus the centred coordinate. -/
theorem centredCoord_neg_eq {n : ℕ} (t : ZMod n) :
    centredCoord (-t) = antiDef t - centredCoord t := by
  unfold antiDef
  ring

/-- **`GTC5` (`firstMoment_transpose_eq`).** The first moment of a cross kernel along a
    coordinate is minus the first moment of the transposed cross kernel, plus its sum against
    the defect of the reflection. -/
theorem firstMoment_transpose_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν σ : Fin 4) :
    ∑ z : Site4D N, crossKernel q μ ν z * centredCoord (z σ) =
      ∑ z : Site4D N, crossKernel q ν μ z * antiDef (z σ) -
        ∑ z : Site4D N, crossKernel q ν μ z * centredCoord (z σ) := by
  have h : ∑ z : Site4D N, crossKernel q μ ν z * centredCoord (z σ) =
      ∑ z : Site4D N, crossKernel q ν μ z * centredCoord ((-z) σ) :=
    sum_crossKernel_transpose q hS hT μ ν (fun z ↦ centredCoord (z σ))
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Pi.neg_apply, centredCoord_neg_eq]
  ring

/-- **`GTC5` (`stiffTensor_transpose_eq`).** THE TENSOR OF THE TRANSPOSED CROSS KERNEL: for a
    symmetric kernel that is invariant under the translations, the stiffness tensor of the
    cross kernel of the row `μ` and the direction `ν` is the tensor of the cross kernel of
    the row `ν` and the direction `μ`, minus half of two sums whose terms carry the defect of
    the reflection. -/
theorem stiffTensor_transpose_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν ρ σ : Fin 4) :
    stiffTensor (crossKernel q μ ν) ρ σ =
      stiffTensor (crossKernel q ν μ) ρ σ -
        1 / 2 * (∑ z : Site4D N, crossKernel q ν μ z *
            (antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ))) -
          ∑ z : Site4D N, crossKernel q ν μ z * (centredCoord (z ρ) * antiDef (z σ))) := by
  have h : ∑ z : Site4D N, crossKernel q μ ν z * (centredCoord (z ρ) * centredCoord (z σ)) =
      ∑ z : Site4D N, crossKernel q ν μ z *
        (centredCoord ((-z) ρ) * centredCoord ((-z) σ)) :=
    sum_crossKernel_transpose q hS hT μ ν (fun z ↦ centredCoord (z ρ) * centredCoord (z σ))
  have h' : ∑ z : Site4D N, crossKernel q μ ν z * centredCoord (z ρ) * centredCoord (z σ) =
      ∑ z : Site4D N, crossKernel q ν μ z *
        (centredCoord ((-z) ρ) * centredCoord ((-z) σ)) := by
    rw [← h]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have e1 : ∑ z : Site4D N, crossKernel q μ ν z * centredCoord (z ρ) * centredCoord (z σ) =
      ∑ z : Site4D N, crossKernel q ν μ z * centredCoord (z ρ) * centredCoord (z σ) +
        (∑ z : Site4D N, crossKernel q ν μ z *
            (antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ))) -
          ∑ z : Site4D N, crossKernel q ν μ z * (centredCoord (z ρ) * antiDef (z σ))) := by
    rw [h', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Pi.neg_apply, Pi.neg_apply, centredCoord_neg_eq (z ρ), centredCoord_neg_eq (z σ)]
    ring
  unfold stiffTensor
  linarith

/-- **`GTC5` (`abs_stiffTensor_transpose_sub_le`).** THE BOUND OF THE TRANSPOSITION: the
    tensors of a cross kernel and of its transposed differ by at most a polynomial in the two
    sides times the absolute sums of the transposed cross kernel over the layers at half the
    side of the two coordinates. -/
theorem abs_stiffTensor_transpose_sub_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ ν ρ σ : Fin 4) :
    |stiffTensor (crossKernel q μ ν) ρ σ - stiffTensor (crossKernel q ν μ) ρ σ| ≤
      1 / 2 * ((N ρ : ℝ) * ((N σ : ℝ) / 2) * farAbs (crossKernel q ν μ) ρ +
        (N ρ : ℝ) / 2 * (N σ : ℝ) * farAbs (crossKernel q ν μ) σ) := by
  have hA : |∑ z : Site4D N, crossKernel q ν μ z *
      (antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ)))| ≤
      ((N ρ : ℝ) * ((N σ : ℝ) / 2)) * farAbs (crossKernel q ν μ) ρ := by
    refine abs_sum_mul_farWeight_le (crossKernel q ν μ) ρ
      (fun z ↦ antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ)))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · have h1 : |antiDef (z σ) - centredCoord (z σ)| ≤ (N σ : ℝ) / 2 := by
        rw [← centredCoord_neg_eq (z σ)]
        exact abs_centredCoord_le_half (-(z σ))
      exact abs_mul_two_le (abs_antiDef_le (z ρ)) h1
    · rw [antiDef_eq_zero_of_not_far (z ρ) hz, zero_mul]
  have hB : |∑ z : Site4D N, crossKernel q ν μ z * (centredCoord (z ρ) * antiDef (z σ))| ≤
      ((N ρ : ℝ) / 2 * (N σ : ℝ)) * farAbs (crossKernel q ν μ) σ := by
    refine abs_sum_mul_farWeight_le (crossKernel q ν μ) σ
      (fun z ↦ centredCoord (z ρ) * antiDef (z σ)) (fun z ↦ ?_) (fun z hz ↦ ?_)
    · exact abs_mul_two_le (abs_centredCoord_le_half (z ρ)) (abs_antiDef_le (z σ))
    · rw [antiDef_eq_zero_of_not_far (z σ) hz, mul_zero]
  have e : stiffTensor (crossKernel q μ ν) ρ σ - stiffTensor (crossKernel q ν μ) ρ σ =
      -(1 / 2) * (∑ z : Site4D N, crossKernel q ν μ z *
          (antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ))) -
        ∑ z : Site4D N, crossKernel q ν μ z * (centredCoord (z ρ) * antiDef (z σ))) := by
    rw [stiffTensor_transpose_eq q hS hT μ ν ρ σ]
    ring
  rw [e, abs_mul]
  have h12 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
  rw [h12]
  have habs := abs_sub
    (∑ z : Site4D N, crossKernel q ν μ z *
      (antiDef (z ρ) * (antiDef (z σ) - centredCoord (z σ))))
    (∑ z : Site4D N, crossKernel q ν μ z * (centredCoord (z ρ) * antiDef (z σ)))
  linarith

/-! ## Section 6 (`GTC6`). At every rung of the ladder -/

/-- **`GTC6` (`hessKernelW_gaugeNull_symm_translation_ladder`).** AT EVERY RUNG OF THE LADDER
    THE HESSIAN KERNEL OF THE INTEGRATED SLICE IS GAUGE-NULL, SYMMETRIC AND INVARIANT UNDER
    THE TRANSLATIONS of the coarse torus, with no hypothesis: the three properties that the
    relations of this module and of the relation in a coordinate plane ask. -/
theorem hessKernelW_gaugeNull_symm_translation_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) :
    (∀ (φ : Site4D Nc → ℝ) (e' : Link4D Nc),
        ∑ e : Link4D Nc,
          hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R e' e *
            (φ (shiftSite4D e.1 e.2) - φ e.1) = 0) ∧
      (∀ e e' : Link4D Nc,
        hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R e e' =
          hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R e' e) ∧
      ∀ (z x y : Site4D Nc) (μ ν : Fin 4),
        hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R (x + z, μ)
            (y + z, ν) =
          hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R (x, μ) (y, ν) := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact ⟨fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hc hpos hinv R φ e',
    fun e e' ↦ hessKernelW_symm G a β (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R e e',
    fun z x y μ ν ↦ hessKernelW_translation G hNf a β
      (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r (dblSite4D v) U) R z x y
      μ ν⟩

/-- **`GTC6` (`side_mul_hessKernelW_crossTensor_own_eq_ladder`).** AT EVERY RUNG OF THE LADDER,
    IN EVERY ROW, EXACTLY: the side along `ν` times the entry `(ν, ν)` of the tensor of the
    cross kernel of the direction `ν` is minus half its total times the second moment of the
    centred coordinate on the circle. -/
theorem side_mul_hessKernelW_crossTensor_own_eq_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ' ν : Fin 4) :
    (Nc ν : ℝ) * stiffTensor (N := Nc) (crossKernel
        (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ν) ν ν =
      -(1 / 2) * ((∑ z : Site4D Nc, crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ν z) *
        ∑ t : ZMod (Nc ν), centredCoord t ^ 2) :=
  side_mul_crossTensor_own_eq _
    (hessKernelW_gaugeNull_symm_translation_ladder G hNf hs hs_conj a β β₀ aSeq r R).1 μ' ν

/-- **`GTC6` (`abs_hessKernelW_cyclic_three_coord_le_ladder`).** AT EVERY RUNG OF THE LADDER
    THE CYCLIC RELATION OF THREE COORDINATES, in every row: the cyclic sum of the three mixed
    entries is at most a polynomial in the three sides times the absolute sums of the three
    cross kernels over the layers at half the side. -/
theorem abs_hessKernelW_cyclic_three_coord_le_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ' : Fin 4)
    {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ)
    (hα : 2 ≤ Nc α) (hγ : 2 ≤ Nc γ) (hρ : 2 ≤ Nc ρ) :
    |stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' α) γ ρ +
        stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' γ) α ρ +
        stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ρ) α γ| ≤
      1 / 2 * (((Nc α : ℝ) + 1) * ((Nc γ : ℝ) / 2) * ((Nc ρ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' α) α +
        (Nc α : ℝ) / 2 * ((Nc γ : ℝ) + 1) * ((Nc ρ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' γ) γ +
        (Nc α : ℝ) / 2 * ((Nc γ : ℝ) / 2) * ((Nc ρ : ℝ) + 1) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ρ) ρ) :=
  abs_cyclic_three_coord_le _
    (hessKernelW_gaugeNull_symm_translation_ladder G hNf hs hs_conj a β β₀ aSeq r R).1 μ'
    hαγ hαρ hγρ hα hγ hρ

/-- **`GTC6` (`abs_hessKernelW_stiffTensor_transpose_sub_le_ladder`).** AT EVERY RUNG OF THE
    LADDER THE TRANSPOSITION OF THE ROW AND THE DIRECTION: the tensors of a cross kernel and
    of its transposed differ by at most a polynomial in the two sides times the absolute
    sums of the transposed cross kernel over the layers at half the side. -/
theorem abs_hessKernelW_stiffTensor_transpose_sub_le_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ ν ρ σ : Fin 4) :
    |stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ ν) ρ σ -
        stiffTensor (N := Nc) (crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) ν μ) ρ σ| ≤
      1 / 2 * ((Nc ρ : ℝ) * ((Nc σ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) ν μ) ρ +
        (Nc ρ : ℝ) / 2 * (Nc σ : ℝ) *
          farAbs (N := Nc) (crossKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) ν μ) σ) :=
  abs_stiffTensor_transpose_sub_le _
    (hessKernelW_gaugeNull_symm_translation_ladder G hNf hs hs_conj a β β₀ aSeq r R).2.1
    (hessKernelW_gaugeNull_symm_translation_ladder G hNf hs hs_conj a β β₀ aSeq r R).2.2
    μ ν ρ σ

end

end Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
