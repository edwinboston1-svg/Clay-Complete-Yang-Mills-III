/-
  Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
  Wilson's action under the co-moving move of the exit links by a coarse field with central
  values: every fine plaquette is multiplied by the plaquette of the canonical fine field,
  which is the coarse plaquette of the coarse field at the four corners of each coarse
  plaquette and the unit elsewhere. The second difference of Wilson's action under the move
  is a sum over those corners, and with it the right side of the second difference of the
  integrated slice (root 1004) is a fibre mean of fine plaquettes at the corners alone.
  AT ANY TURN (added 2026-12-09): under the transported move the fine plaquettes fall into
  four classes by the offsets of their base site in the two directions of their plane, and
  the second difference of Wilson's action is bounded class by class.
-/
import Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
import Batteries.Tactic.OpenPrivate

set_option linter.style.header false

/-!
# Wilson's action under the co-moving move at central turns

## What it binds

The co-moving move `exitMove` of the fine field by a coarse field and the second difference of
the integrated slice under it (root 1004); the canonical fine field `canonicalFineField` of a
coarse field with its plaquettes at the block sites (root 936); the law of the plaquette of a
centre-valued link field times a configuration (`plaquetteHolonomy4D_central_mul`, the module
of the centre flux); Wilson's action `wilsonAction4D`, Wilson's expectation `ymExpect4D`, the
stapled block kernel `stapledBlockKer` and the fibre mean `softFibreMean`.

## What the module proves

* `WAC0` (`canonicalFineField_mem_center`). The canonical fine field of a coarse field with
  values in the centre has values in the centre.
* `WAC1` (`plaquetteHolonomy4D_exitMove_of_central`,
  `plaquetteHolonomy4D_canonicalFineField`). THE PLAQUETTE UNDER THE MOVE: for a coarse field
  `W` with central values, the plaquette of the moved fine field is the plaquette of the
  canonical fine field of `W` times the plaquette of the fine field. The plaquette of the
  canonical fine field at the block site `(X, ξ)` in the plane `(a, b)` is the coarse plaquette
  of `W` at `X` when `ξ a` and `ξ b` are `true`, and the unit otherwise.
* `WAC2` (`wilsonAction4D_exitMove_of_central`, `sum_plaquette_eq_sum_blockSite`,
  `wilsonAction4D_exitMove_of_central_blocks`). WILSON'S ACTION AT THE MOVED FIELD: the sum
  over the fine plaquettes of `s` at the plaquette of the lift times the fine plaquette; as a
  sum over the coarse sites, the sixteen offsets of a block and the six planes, the fine
  plaquette is multiplied by the coarse plaquette of `W` at the corners `ξ a = ξ b = true`
  and by nothing elsewhere.
* `WAC3` (`wilsonAction4D_exitMove_secondDifference_of_central`). THE SECOND DIFFERENCE OF
  WILSON'S ACTION UNDER THE MOVE: `2 A U − A (exitMove hNf W U) − A (exitMove hNf W⁻¹ U)` is
  `β` times the sum over the corners of `2 s(h) − s(P h) − s(P' h)`, `h` the fine plaquette,
  `P` and `P'` the coarse plaquettes of `W` and of `W⁻¹`; the plaquettes that are not at a
  corner contribute `0`.
* `WAC4` (`stapled_integratedSlice_secondDifference_le_corners_of_central`,
  `stapled_integratedSlice_secondDifference_le_corners_of_comm`). THE SECOND DIFFERENCE OF THE
  INTEGRATED SLICE: for `W` with central values it is at most the fibre mean of that sum over
  the corners; in a commutative group for every `W` and every continuous `s`.

### At any turn (added 2026-12-09; the transported move of root 1014)

* `WAT0` (`carriedTurn`, `transMove_blockSite_of_true`). The transported move at the fine link
  that leaves a block site in a direction whose offset is `true`: the link times the turn of
  its coarse link carried to the end of its wire.
* `WAT1` (`farEdgeLoop`, `plaquetteHolonomy4D_transMove_interior`,
  `plaquetteHolonomy4D_transMove_exitFst`, `plaquetteHolonomy4D_transMove_exitSnd`,
  `plaquetteHolonomy4D_transMove_corner`). THE PLAQUETTE UNDER THE TRANSPORTED MOVE IN EVERY
  GROUP, IN FOUR CLASSES by the offsets `(ξ a, ξ b)` of its base site in the directions of its
  plane. `(false, false)`: no exit link, the plaquette is kept. `(true, false)` and
  `(false, true)`: two exit links of ONE coarse link `ℓ`; the plaquette of the moved field is
  the plaquette of the field times a conjugate of the commutator of the turn `W ℓ` with a
  loop of the far cell (`farEdgeLoop`: out along `σ₀`, the plaquette's far link, back along
  `σ₀`). `(true, true)`: four exit links of the four coarse links of the coarse plaquette, each
  with its own carried turn.
* `WAT2` (`abs_charPlaq_transMove_secondDifference_exitFst`,
  `abs_charPlaq_transMove_secondDifference_exitSnd`). For the character of a unitary
  representation the second difference of a plaquette with one exit direction is at most
  `‖1‖ 4 ‖ρ(W ℓ) − 1‖² ‖ρ(g) − 1‖`, `g` the loop of the far cell.
* `WAT3` (`transPlaqTerm`, `wilsonAction4D_transMove_secondDifference_le`). THE SECOND
  DIFFERENCE OF WILSON'S ACTION UNDER THE TRANSPORTED MOVE AT ANY TURN is at most the sum over
  the fine plaquettes of `transPlaqTerm`: `0` with no exit link, the bound of `WAT2` times `|β|`
  with one exit direction, `β` times the plaquette's own second difference at a corner.
* `WAT4` (`continuous_farEdgeLoop`, `continuous_transPlaqTerm`,
  `stapled_integratedSlice_secondDifference_le_plaquetteClasses_add_carrierTerm`). THE SECOND
  DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD is at most the fibre mean of the
  sum of `transPlaqTerm` plus the kernel's second-order term of root 1016.
* `WAT5` (added 2026-12-09, second part: `carriedTurn_inv`, `frobNorm_rho_carriedTurn_sub_one`,
  `coarsePlaqTurnDist`, `abs_charPlaq_transMove_secondDifference_corner`, `transPlaqTurnTerm`,
  `transPlaqTerm_le_transPlaqTurnTerm`, `wilsonAction4D_transMove_secondDifference_le_turnTerms`,
  `stapled_integratedSlice_secondDifference_le_turnTerms_add_carrierTerm`). THE CORNERS. A
  carried turn is a conjugate of the coarse turn, at the same distance from the unit, and the
  carried turn of `W⁻¹` is its inverse. So the corner plaquette of the two moved fields and of
  the field are three words at the paired distance `T = coarsePlaqTurnDist`, the sum of the
  distances from the unit of the turns of the four coarse links of the coarse plaquette, and
  its second difference is at most `‖1‖ T²`. With it the second difference of Wilson's action,
  and of the integrated slice, is bounded by `transPlaqTurnTerm`, in which no second
  difference is left: `|β| ‖1‖ T²` at a corner, a number free of the fine field.
* `WAT6` (added 2026-12-10: `pairClose_plaquetteHolonomy4D_transMove_corner`,
  `abs_charPlaq_transMove_secondDifference_corner_firstDifference`, `transPlaqFirstTerm`,
  `transPlaqTerm_le_transPlaqFirstTerm`,
  `wilsonAction4D_transMove_secondDifference_le_firstTerms`, `continuous_transPlaqFirstTerm`,
  `stapled_integratedSlice_secondDifference_le_firstTerms_add_carrierTerm`). THE CORNERS FROM
  THEIR FIRST DIFFERENCE. By `UW5` of root 1017's module (the second difference of the
  character is the square of its first difference up to the distance of the middle word from
  the unit): with `D` the distance of the matrices of the corner plaquette at the moved field
  and at the field, and `p` the corner plaquette of the field, the second difference of the
  corner is at most `‖1‖ D² + 2 T⁴ + 2 T² (‖ρ(p) − 1‖ + D)`. The second difference of
  Wilson's action and of the integrated slice with that corner term.

## How it meets the other roots

Root 1004 holds the second difference of the integrated slice along a coarse field with
central values with the kernel gone from the right side: the fibre mean of the second
difference of Wilson's action under the co-moving move. Here that second difference is
computed: four fine plaquettes of each coarse plaquette carry the whole coarse plaquette of
the turn, and the other twelve of the sixteen and every plaquette of another plane position
carry nothing. Root 936 holds the plaquettes of the canonical fine field with the odd-seam
twist; `WAC1` is its statement at the unit twist. Part (d1) of the rung tool (Task B1 of the
plan of the seven statements) asks the stiffness of the integrated slice on the coarse modes:
this is its upper side along the exit lift for the turns in the centre, in closed form. The
count read from root 961 stays seven.

Root 1016 holds the second difference of the integrated slice along any coarse field with
the kernel's half bounded and Wilson's half left as the second difference of Wilson's action
under the transported move. `WAT3` and `WAT4` read that half: every term that is not at a
corner is of the second order in the turn times the Frobenius distance of a loop of the far
cell from the unit, as the kernel's term is. What is left on the right side with no factor
of a loop is the corner sum, the four corners of each coarse plaquette under their four
carried turns: act (2d) of the list under root 1004's entry in the plan of the seven
statements. `WAT5` bounds each corner by `|β| ‖1‖ T²` with `T` the sum of the four distances:
the turns enter by their sizes. For a turn at ONE coarse link that is the plaquette's own
order `|β| ‖1‖ ‖ρ(w) − 1‖²`; for a smooth coarse mode the four turns of a coarse plaquette
nearly cancel in the word, and the bound by the sizes does not read that. `WAT6` reads it
through the FIRST difference `D` of the corner plaquette: where the four carried turns cancel
in the corner word `D` is small, the leading term is `‖1‖ D²`, and the sizes of the turns
enter at the fourth order or times the distance of the fine plaquette from the unit. What is
named after it: the first difference `D` of a corner in terms of the coarse plaquette of the
turns (the curl of the mode), and the mean under the fibre law of the distance of a fine
plaquette from the unit.

## Its strength

Identities of finite sums and one inequality from root 1004. The turns have central values:
in a commutative group every coarse field, in SU(2) the fields of signs. The right side is a
fibre mean of fine plaquettes at the corners, read as it is.

`WAT0`, `WAT1` are identities in every group with no hypothesis. `WAT2` to `WAT4` take a
continuous unitary representation and nothing else. The right side of `WAT4` reads the loops
of the far cell and the corner sum as they are, inside the fibre mean. `WAT5` takes the
corner sum out of the fibre mean with the sizes of the turns; `WAT6` keeps it inside with the
first difference of each corner squared; no statement bounds a loop of the far cell or the
distance of a fine plaquette from the unit under the fibre law.

## The domain of the theorems

Every group for `WAC0` to `WAC3`, every function `s`, every doubled four-dimensional torus,
every coarse field with central values, every fine field; `WAC4` for every compact second
countable Hausdorff group with its Haar probability, every continuous class function, every
coupling and every sharpness. `WAT0`, `WAT1` for every group, every coarse field and every
order `σ₀`; `WAT2`, `WAT3` for every group with a unitary representation; `WAT4` for every
compact second countable Hausdorff group with its Haar probability and a continuous unitary
representation, every coupling and every sharpness `0 ≤ a`. `WAT5`, `WAT6`: their statements
on words and on Wilson's action for every group with a unitary representation, their last
statements on the domain of `WAT4`.
-/

set_option autoImplicit false

namespace Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

open private canonicalFineField_blockSite4D_apply oddSeamTwist_one
  from Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

open private shiftSite4D_blockSite4D_false_lbrc shiftSite4D_blockSite4D_true_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-! ## Section 0 (`WAC0`). The lift of a centre-valued coarse field -/

/-- **`WAC0` (`canonicalFineField_mem_center`).** The canonical fine field of a coarse field
    with values in the centre has values in the centre. -/
theorem canonicalFineField_mem_center {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W : Link4D Nc → G} (hW : ∀ ℓ : Link4D Nc, W ℓ ∈ Subgroup.center G) (e : Link4D Nf) :
    canonicalFineField hNf W e ∈ Subgroup.center G := by
  obtain ⟨y, μ⟩ := e
  obtain ⟨⟨X, ξ⟩, rfl⟩ := (blockSiteEquiv hNf).surjective y
  change canonicalFineField hNf W (blockSite4D (Nf := Nf) X ξ, μ) ∈ Subgroup.center G
  rw [canonicalFineField_blockSite4D_apply hNf W X ξ μ]
  cases ξ μ
  · exact Subgroup.one_mem _
  · exact hW _

/-! ## Section 1 (`WAC1`). The plaquette under the move -/

/-- **`WAC1` (`plaquetteHolonomy4D_exitMove_of_central`).** THE PLAQUETTE UNDER THE MOVE: for a
    coarse field with central values, the plaquette of the moved fine field is the plaquette of
    the canonical fine field times the plaquette of the fine field. -/
theorem plaquetteHolonomy4D_exitMove_of_central {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W : Link4D Nc → G} (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x)
    (U : Link4D Nf → G) (p : Plaquette4D Nf) :
    plaquetteHolonomy4D (exitMove hNf W U) p =
      plaquetteHolonomy4D (canonicalFineField hNf W) p * plaquetteHolonomy4D U p := by
  have hm : ∀ e : Link4D Nf, canonicalFineField hNf W e ∈ Subgroup.center G :=
    canonicalFineField_mem_center hNf (fun ℓ ↦ Subgroup.mem_center_iff.mpr (hW ℓ))
  have hmove : exitMove hNf W U = canonicalFineField hNf W * U := by
    funext e
    rw [exitMove_apply, Pi.mul_apply]
    exact Subgroup.mem_center_iff.mp (hm e) (U e)
  rw [hmove]
  exact plaquetteHolonomy4D_central_mul (canonicalFineField hNf W) U hm p

/-- **`WAC1` (`plaquetteHolonomy4D_canonicalFineField`).** THE PLAQUETTES OF THE LIFT: at the
    block site `(X, ξ)` in the plane of `pq` the plaquette of the canonical fine field of `W`
    is the coarse plaquette of `W` at `X` when both offsets of the plane are `true`, and the
    unit otherwise (root 936's statement at the unit twist). -/
theorem plaquetteHolonomy4D_canonicalFineField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Link4D Nc → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (canonicalFineField hNf W) (blockSite4D (Nf := Nf) X ξ, pq) =
      if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then plaquetteHolonomy4D W (X, pq) else 1 := by
  have h := (canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette hNf
    (1 : Fin 4 → G) W).2 X ξ pq
  rw [oddSeamTwist_one, one_mul, timeTwist_one, one_mul] at h
  exact h

/-! ## Section 2 (`WAC2`). Wilson's action at the moved field -/

/-- **`WAC2` (`wilsonAction4D_exitMove_of_central`).** Wilson's action at the moved field is
    `β` times the sum over the fine plaquettes of `s` at the plaquette of the lift times the
    fine plaquette. -/
theorem wilsonAction4D_exitMove_of_central {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (β : ℝ) {W : Link4D Nc → G}
    (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x) (U : Link4D Nf → G) :
    wilsonAction4D s β (exitMove hNf W U) =
      β * ∑ p : Plaquette4D Nf,
        s (plaquetteHolonomy4D (canonicalFineField hNf W) p * plaquetteHolonomy4D U p) := by
  unfold wilsonAction4D
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [plaquetteHolonomy4D_exitMove_of_central hNf hW U p]

/-- **`WAC2` (`sum_plaquette_eq_sum_blockSite`).** A sum over the fine plaquettes of a doubled
    torus is the sum over the coarse sites, the sixteen offsets of a block and the six planes. -/
theorem sum_plaquette_eq_sum_blockSite {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : Plaquette4D Nf → ℝ) :
    ∑ p : Plaquette4D Nf, f p =
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        f (blockSite4D (Nf := Nf) X ξ, pq) := by
  calc ∑ p : Plaquette4D Nf, f p
      = ∑ y : Site4D Nf, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f (y, pq) :=
        Fintype.sum_prod_type f
    _ = ∑ x : Site4D Nc × (Fin 4 → Bool),
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f (blockSiteEquiv hNf x, pq) :=
        (Equiv.sum_comp (blockSiteEquiv hNf)
          (fun y ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f (y, pq))).symm
    _ = ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f (blockSite4D (Nf := Nf) X ξ, pq) :=
        Fintype.sum_prod_type _

/-- **`WAC2` (`wilsonAction4D_exitMove_of_central_blocks`).** WILSON'S ACTION AT THE MOVED
    FIELD, BLOCK BY BLOCK: the fine plaquette at the block site `(X, ξ)` is multiplied by the
    coarse plaquette of `W` at `X` at the corners of the plane, and by nothing elsewhere. -/
theorem wilsonAction4D_exitMove_of_central_blocks {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (β : ℝ) {W : Link4D Nc → G}
    (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x) (U : Link4D Nf → G) :
    wilsonAction4D s β (exitMove hNf W U) =
      β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s ((if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then plaquetteHolonomy4D W (X, pq) else 1) *
            plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) := by
  rw [wilsonAction4D_exitMove_of_central hNf s β hW U, sum_plaquette_eq_sum_blockSite hNf]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun ξ _ ↦
    Finset.sum_congr rfl fun pq _ ↦ ?_)
  rw [plaquetteHolonomy4D_canonicalFineField hNf W X ξ pq]

/-! ## Section 3 (`WAC3`). The second difference of Wilson's action under the move -/

/-- **`WAC3` (`wilsonAction4D_exitMove_secondDifference_of_central`).** THE SECOND DIFFERENCE
    OF WILSON'S ACTION UNDER THE CO-MOVING MOVE: for a coarse field `W` with central values it
    is `β` times the sum over the corners of `2 s(h) − s(P h) − s(P' h)`, `h` the fine
    plaquette at the corner, `P` and `P'` the coarse plaquettes of `W` and of `W⁻¹`. -/
theorem wilsonAction4D_exitMove_secondDifference_of_central {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (β : ℝ) {W : Link4D Nc → G}
    (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x) (U : Link4D Nf → G) :
    2 * wilsonAction4D s β U - wilsonAction4D s β (exitMove hNf W U) -
        wilsonAction4D s β (exitMove hNf W⁻¹ U) =
      β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
            2 * s (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
              s (plaquetteHolonomy4D W (X, pq) *
                plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
              s (plaquetteHolonomy4D W⁻¹ (X, pq) *
                plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))
          else 0 := by
  have hWi : ∀ (ℓ : Link4D Nc) (x : G), x * W⁻¹ ℓ = W⁻¹ ℓ * x :=
    fun ℓ x ↦ central_inv (hW ℓ) x
  have hU : wilsonAction4D s β U =
      β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) := by
    unfold wilsonAction4D
    rw [sum_plaquette_eq_sum_blockSite hNf]
  have hring : ∀ S₀ S₁ S₂ : ℝ,
      2 * (β * S₀) - β * S₁ - β * S₂ = β * (2 * S₀ - S₁ - S₂) := fun S₀ S₁ S₂ ↦ by ring
  rw [hU, wilsonAction4D_exitMove_of_central_blocks hNf s β hW U,
    wilsonAction4D_exitMove_of_central_blocks hNf s β hWi U, hring]
  refine congrArg (β * ·) ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  split_ifs with hc
  · rfl
  · rw [one_mul]
    ring

/-! ## Section 4 (`WAC4`). The second difference of the integrated slice at the corners -/

/-- **`WAC4` (`stapled_integratedSlice_secondDifference_le_corners_of_central`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD WITH CENTRAL VALUES IS AT MOST THE
    FIBRE MEAN OF A SUM OVER THE CORNERS: `β` times the sum, over the four corners of every
    coarse plaquette, of `2 s(h) − s(P h) − s(P' h)`. -/
theorem stapled_integratedSlice_secondDifference_le_corners_of_central (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) (a β : ℝ)
    {W : Link4D Nc → G} (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x)
    (V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
              2 * s (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W⁻¹ (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))
            else 0) := by
  have h := stapled_integratedSlice_secondDifference_le_wilson_of_central G hNf hs hcl a β
    hW V
  exact h.trans_eq (congrArg
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
    (funext fun U ↦ wilsonAction4D_exitMove_secondDifference_of_central hNf s β hW U))

/-- **`WAC4` (`stapled_integratedSlice_secondDifference_le_corners_of_comm`).** IN A
    COMMUTATIVE GROUP, for every coarse field `W` and every continuous `s`. -/
theorem stapled_integratedSlice_secondDifference_le_corners_of_comm (G : Type*) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
              2 * s (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W⁻¹ (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))
            else 0) :=
  stapled_integratedSlice_secondDifference_le_corners_of_central G hNf hs
    (fun x y ↦ by rw [mul_comm]) a β (fun ℓ x ↦ mul_comm x (W ℓ)) V

/-! ## Section 5 (`WAT0`). The transported move at the links of a block site -/

/-- **`WAT0` (`carriedTurn`).** THE TURN CARRIED TO THE END OF A WIRE: for the coarse link `ℓ`,
    its wire `η` and the order `σ₀`, `F⁻¹ (W ℓ) F` with `F` the far transport of the wire. The
    transported move multiplies the exit link of the wire on the right by it. -/
def carriedTurn {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) : G :=
  (farTrans σ₀ U ℓ η)⁻¹ * W ℓ * farTrans σ₀ U ℓ η

/-- **`WAT0` (`transMove_blockSite_of_true`).** The transported move at the fine link that
    leaves the block site `(z, ζ)` in a direction `ν` with `ζ ν = true` (an exit link of the
    coarse link `(z, ν)`): the link times the turn carried to the end of its wire. -/
theorem transMove_blockSite_of_true {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4}
    (hζ : ζ ν = true) :
    transMove hNf σ₀ W U (blockSite4D (Nf := Nf) z ζ, ν) =
      U (blockSite4D (Nf := Nf) z ζ, ν) *
        carriedTurn σ₀ W U (z, ν) (Function.update ζ ν false) := by
  have h := transField_blockSite hNf σ₀ W U z ζ ν
  rw [hζ] at h
  exact (transMove_apply hNf σ₀ W U (blockSite4D (Nf := Nf) z ζ, ν)).trans
    (congrArg (fun x : G ↦ U (blockSite4D (Nf := Nf) z ζ, ν) * x) h)

/-- The plaquette of a field at a site and a plane, link by link. -/
private lemma plaquetteHolonomy4D_pair {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D U (x, pq) =
      U (x, pq.1.1) * U (shiftSite4D x pq.1.1, pq.1.2) *
        (U (shiftSite4D x pq.1.2, pq.1.1))⁻¹ * (U (x, pq.1.2))⁻¹ :=
  rfl

/-! ## Section 6 (`WAT1`). The plaquette under the transported move, class by class -/

/-- **`WAT1` (`farEdgeLoop`).** THE LOOP OF THE FAR CELL THROUGH ONE OF ITS LINKS: for the
    coarse link `ℓ`, an offset `η` of the cell at its end and a direction `ν`, the far
    transport to `η` along `σ₀`, the fine link that leaves `η` in the direction `ν`, and the
    far transport back from the offset `η` with `ν` set. -/
def farEdgeLoop {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (ν : Fin 4) : G :=
  farTrans σ₀ U ℓ η * U (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η, ν) *
    (farTrans σ₀ U ℓ (Function.update η ν true))⁻¹

/-- **`WAT1` (`plaquetteHolonomy4D_transMove_interior`).** A fine plaquette whose base offset
    is `false` in both directions of its plane holds no exit link: the move keeps it. -/
theorem plaquetteHolonomy4D_transMove_interior {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = false) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) := by
  have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hb2 : Function.update ξ pq.1.1 true pq.1.2 = false := by
    rw [Function.update_of_ne hne.symm, hb]
  have ha3 : Function.update ξ pq.1.2 true pq.1.1 = false := by
    rw [Function.update_of_ne hne, ha]
  rw [plaquetteHolonomy4D_pair (transMove hNf σ₀ W U), plaquetteHolonomy4D_pair U,
    shiftSite4D_blockSite4D_false_lbrc X ha, shiftSite4D_blockSite4D_false_lbrc X hb,
    transMove_intra hNf σ₀ W U X ha,
    transMove_intra hNf σ₀ W U X (ζ := Function.update ξ pq.1.1 true) (ν := pq.1.2) hb2,
    transMove_intra hNf σ₀ W U X (ζ := Function.update ξ pq.1.2 true) (ν := pq.1.1) ha3,
    transMove_intra hNf σ₀ W U X hb]

private lemma oneExitFst_word {G : Type*} [Group G] (u1 u2 u3 u4 f1 f3 w : G) :
    u1 * (f1⁻¹ * w * f1) * u2 * (u3 * (f3⁻¹ * w * f3))⁻¹ * u4⁻¹ =
      u1 * f1⁻¹ * (w * (f1 * u2 * f3⁻¹) * w⁻¹ * (f1 * u2 * f3⁻¹)⁻¹) * (u1 * f1⁻¹)⁻¹ *
        (u1 * u2 * u3⁻¹ * u4⁻¹) := by
  group

private lemma oneExitSnd_word {G : Type*} [Group G] (u1 u2 u3 u4 f2 f4 w : G) :
    u1 * (u2 * (f2⁻¹ * w * f2)) * u3⁻¹ * (u4 * (f4⁻¹ * w * f4))⁻¹ =
      u1 * u2 * f2⁻¹ * (w * (f4 * u3 * f2⁻¹)⁻¹ * w⁻¹ * ((f4 * u3 * f2⁻¹)⁻¹)⁻¹) *
        (u1 * u2 * f2⁻¹)⁻¹ * (u1 * u2 * u3⁻¹ * u4⁻¹) := by
  group

/-- **`WAT1` (`plaquetteHolonomy4D_transMove_exitFst`).** THE PLAQUETTES WITH EXIT LINKS IN THE
    FIRST DIRECTION OF THEIR PLANE ALONE (`ξ a = true`, `ξ b = false`): both exit links belong
    to the coarse link `(X, a)`, and the plaquette of the moved field is the plaquette of the
    field times a conjugate of the commutator of the turn `W (X, a)` with a loop of the far
    cell, the loop `farEdgeLoop` through the plaquette's far link. -/
theorem plaquetteHolonomy4D_transMove_exitFst {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          (farTrans σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false))⁻¹ *
        (W (X, pq.1.1) *
          farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2 *
          (W (X, pq.1.1))⁻¹ *
          (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2)⁻¹) *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          (farTrans σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false))⁻¹)⁻¹ *
        plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) := by
  have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hb2 : Function.update ξ pq.1.1 false pq.1.2 = false := by
    rw [Function.update_of_ne hne.symm, hb]
  have ha3 : Function.update ξ pq.1.2 true pq.1.1 = true := by
    rw [Function.update_of_ne hne, ha]
  have h1 := transMove_blockSite_of_true hNf σ₀ W U X ha
  have h2 := transMove_intra hNf σ₀ W U (shiftSite4D X pq.1.1)
    (ζ := Function.update ξ pq.1.1 false) (ν := pq.1.2) hb2
  have h3 := transMove_blockSite_of_true hNf σ₀ W U X
    (ζ := Function.update ξ pq.1.2 true) (ν := pq.1.1) ha3
  rw [Function.update_comm hne.symm true false ξ] at h3
  have h4 := transMove_intra hNf σ₀ W U X hb
  rw [plaquetteHolonomy4D_pair (transMove hNf σ₀ W U), plaquetteHolonomy4D_pair U,
    shiftSite4D_blockSite4D_true_lbrc hNf X ha, shiftSite4D_blockSite4D_false_lbrc X hb,
    h1, h2, h3, h4]
  exact oneExitFst_word _ _ _ _ _ _ _

/-- **`WAT1` (`plaquetteHolonomy4D_transMove_exitSnd`).** THE PLAQUETTES WITH EXIT LINKS IN THE
    SECOND DIRECTION OF THEIR PLANE ALONE (`ξ a = false`, `ξ b = true`): both exit links belong
    to the coarse link `(X, b)`, and the plaquette of the moved field is the plaquette of the
    field times a conjugate of the commutator of the turn `W (X, b)` with the inverse of the
    loop `farEdgeLoop` of the far cell through the plaquette's far link. -/
theorem plaquetteHolonomy4D_transMove_exitSnd {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          U (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.1 true), pq.1.2) *
          (farTrans σ₀ U (X, pq.1.2)
            (Function.update (Function.update ξ pq.1.2 false) pq.1.1 true))⁻¹ *
        (W (X, pq.1.2) *
          (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹ *
          (W (X, pq.1.2))⁻¹ *
          ((farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹)⁻¹) *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          U (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.1 true), pq.1.2) *
          (farTrans σ₀ U (X, pq.1.2)
            (Function.update (Function.update ξ pq.1.2 false) pq.1.1 true))⁻¹)⁻¹ *
        plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) := by
  have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hb2 : Function.update ξ pq.1.1 true pq.1.2 = true := by
    rw [Function.update_of_ne hne.symm, hb]
  have ha3 : Function.update ξ pq.1.2 false pq.1.1 = false := by
    rw [Function.update_of_ne hne, ha]
  have h1 := transMove_intra hNf σ₀ W U X ha
  have h2 := transMove_blockSite_of_true hNf σ₀ W U X
    (ζ := Function.update ξ pq.1.1 true) (ν := pq.1.2) hb2
  rw [Function.update_comm hne true false ξ] at h2
  have h3 := transMove_intra hNf σ₀ W U (shiftSite4D X pq.1.2)
    (ζ := Function.update ξ pq.1.2 false) (ν := pq.1.1) ha3
  have h4 := transMove_blockSite_of_true hNf σ₀ W U X hb
  rw [plaquetteHolonomy4D_pair (transMove hNf σ₀ W U), plaquetteHolonomy4D_pair U,
    shiftSite4D_blockSite4D_false_lbrc X ha, shiftSite4D_blockSite4D_true_lbrc hNf X hb,
    h1, h2, h3, h4]
  exact oneExitSnd_word _ _ _ _ _ _ _

/-- **`WAT1` (`plaquetteHolonomy4D_transMove_corner`).** THE CORNER PLAQUETTES (`ξ a = true`,
    `ξ b = true`): the four links are exit links of the four coarse links of the coarse
    plaquette at `X`, and each carries its own turn to the end of its wire. -/
theorem plaquetteHolonomy4D_transMove_corner {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          carriedTurn σ₀ W U (X, pq.1.1) (Function.update ξ pq.1.1 false) *
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
            (Function.update ξ pq.1.1 false), pq.1.2) *
          carriedTurn σ₀ W U (shiftSite4D X pq.1.1, pq.1.2)
            (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false)) *
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
            (Function.update ξ pq.1.2 false), pq.1.1) *
          carriedTurn σ₀ W U (shiftSite4D X pq.1.2, pq.1.1)
            (Function.update (Function.update ξ pq.1.2 false) pq.1.1 false))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2) *
          carriedTurn σ₀ W U (X, pq.1.2) (Function.update ξ pq.1.2 false))⁻¹ := by
  have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hb2 : Function.update ξ pq.1.1 false pq.1.2 = true := by
    rw [Function.update_of_ne hne.symm, hb]
  have ha3 : Function.update ξ pq.1.2 false pq.1.1 = true := by
    rw [Function.update_of_ne hne, ha]
  have h1 := transMove_blockSite_of_true hNf σ₀ W U X ha
  have h2 := transMove_blockSite_of_true hNf σ₀ W U (shiftSite4D X pq.1.1)
    (ζ := Function.update ξ pq.1.1 false) (ν := pq.1.2) hb2
  have h3 := transMove_blockSite_of_true hNf σ₀ W U (shiftSite4D X pq.1.2)
    (ζ := Function.update ξ pq.1.2 false) (ν := pq.1.1) ha3
  have h4 := transMove_blockSite_of_true hNf σ₀ W U X hb
  rw [plaquetteHolonomy4D_pair (transMove hNf σ₀ W U),
    shiftSite4D_blockSite4D_true_lbrc hNf X ha, shiftSite4D_blockSite4D_true_lbrc hNf X hb,
    h1, h2, h3, h4]

/-! ## Section 7 (`WAT2`). The second difference of a plaquette with one exit direction -/

private lemma classFn_conj {G : Type*} [Group G] {s : G → ℝ}
    (hcl : ∀ x y : G, s (x * y) = s (y * x)) (A p : G) : s (A⁻¹ * p * A) = s p := by
  rw [hcl (A⁻¹ * p) A, mul_inv_cancel_left]

private lemma classFn_conj_mul {G : Type*} [Group G] {s : G → ℝ}
    (hcl : ∀ x y : G, s (x * y) = s (y * x)) (A c p : G) :
    s (A * c * A⁻¹ * p) = s (A⁻¹ * p * A * c) := by
  have e1 : A * c * A⁻¹ * p = A * (c * (A⁻¹ * p)) := by group
  have e2 : c * (A⁻¹ * p) * A = c * (A⁻¹ * p * A) := by group
  rw [e1, hcl A (c * (A⁻¹ * p)), e2, hcl c (A⁻¹ * p * A)]

/-- The second difference of the character between a group element and its two products with
    a conjugate of the commutator of `w`, of `w⁻¹`, with `g`. -/
private lemma abs_charPlaq_conj_pair_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (A g w p pp pm : G)
    (hp : pp = A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p)
    (hm : pm = A * (w⁻¹ * g * w * g⁻¹) * A⁻¹ * p) :
    |2 * charPlaq G R p - charPlaq G R pp - charPlaq G R pm| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ w - 1) ^ 2 * frobNorm (R.ρ g - 1)) := by
  have hcl := charPlaq_mul_comm R
  have h := abs_charPlaq_pair_le_frobNorm R (A⁻¹ * p * A) w g
  rw [classFn_conj (s := charPlaq G R) hcl A p] at h
  rw [hp, hm, classFn_conj_mul (s := charPlaq G R) hcl A (w * g * w⁻¹ * g⁻¹) p,
    classFn_conj_mul (s := charPlaq G R) hcl A (w⁻¹ * g * w * g⁻¹) p]
  have e : 2 * charPlaq G R p - charPlaq G R (A⁻¹ * p * A * (w * g * w⁻¹ * g⁻¹)) -
      charPlaq G R (A⁻¹ * p * A * (w⁻¹ * g * w * g⁻¹)) =
      -(charPlaq G R (A⁻¹ * p * A * (w * g * w⁻¹ * g⁻¹)) +
        charPlaq G R (A⁻¹ * p * A * (w⁻¹ * g * w * g⁻¹)) - 2 * charPlaq G R p) := by
    ring
  rw [e, abs_neg]
  exact h

/-- **`WAT2` (`abs_charPlaq_transMove_secondDifference_exitFst`).** For the character of a
    unitary representation, the second difference of a plaquette with exit links in its first
    direction alone, between the field and the two moved fields (the turns `W` and `W⁻¹`), is
    at most `‖1‖ 4 ‖ρ(W (X, a)) − 1‖² ‖ρ(g) − 1‖`, `g` the loop `farEdgeLoop` of the far
    cell: the second order in the turn, times the distance of the loop from the unit. -/
theorem abs_charPlaq_transMove_secondDifference_exitFst {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    |2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.1)
            (Function.update ξ pq.1.1 false) pq.1.2) - 1)) := by
  have hp := plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb
  have hm := plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W⁻¹ U X ξ pq ha hb
  rw [Pi.inv_apply, inv_inv (W (X, pq.1.1))] at hm
  exact abs_charPlaq_conj_pair_le R _ _ _ _ _ _ hp hm

/-- **`WAT2` (`abs_charPlaq_transMove_secondDifference_exitSnd`).** The same for a plaquette
    with exit links in its second direction alone: at most
    `‖1‖ 4 ‖ρ(W (X, b)) − 1‖² ‖ρ(g) − 1‖`, `g` the loop `farEdgeLoop` of the far cell of the
    coarse link `(X, b)`. -/
theorem abs_charPlaq_transMove_secondDifference_exitSnd {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    |2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.2)
            (Function.update ξ pq.1.2 false) pq.1.1) - 1)) := by
  have hp := plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W U X ξ pq ha hb
  have hm := plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W⁻¹ U X ξ pq ha hb
  rw [Pi.inv_apply, inv_inv (W (X, pq.1.2))] at hm
  have h := abs_charPlaq_conj_pair_le R _ _ _ _ _ _ hp hm
  rw [frobNorm_rho_inv_sub_one] at h
  exact h

/-! ## Section 8 (`WAT3`). The second difference of Wilson's action at any turn -/

/-- **`WAT3` (`transPlaqTerm`).** THE TERM OF ONE FINE PLAQUETTE in the bound of the second
    difference of Wilson's action under the transported move. At a corner (`ξ a = ξ b = true`)
    it is `β` times the second difference of the plaquette, read as it is (the plaquette of the
    moved field is the word of four carried turns, `plaquetteHolonomy4D_transMove_corner`). At
    a plaquette with one exit direction it is `|β| ‖1‖ 4 ‖ρ(W ℓ) − 1‖² ‖ρ(g) − 1‖`, `ℓ` the
    coarse link of its exit links and `g` the loop of the far cell. Elsewhere it is `0`. -/
def transPlaqTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : ℝ :=
  if ξ pq.1.1 = true then
    if ξ pq.1.2 = true then
      β * (2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq)))
    else
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.1)
            (Function.update ξ pq.1.1 false) pq.1.2) - 1)))
  else
    if ξ pq.1.2 = true then
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.2)
            (Function.update ξ pq.1.2 false) pq.1.1) - 1)))
    else 0

/-- **`WAT3` (`wilsonAction4D_transMove_secondDifference_le`).** THE SECOND DIFFERENCE OF
    WILSON'S ACTION UNDER THE TRANSPORTED MOVE AT ANY TURN, for the character of a unitary
    representation: `2 A U − A (T_W U) − A (T_{W⁻¹} U)` is at most the sum over the coarse
    sites, the sixteen offsets and the six planes of `transPlaqTerm`. The plaquettes with no
    exit link contribute nothing, the plaquettes with one exit direction the second order in
    the turn times the distance of a loop of the far cell from the unit, and the four corners
    of each coarse plaquette their own second difference. -/
theorem wilsonAction4D_transMove_secondDifference_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) :
    2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U) ≤
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTerm R hNf β σ₀ W U X ξ pq := by
  have hU : ∀ Y : Link4D Nf → G, wilsonAction4D (charPlaq G R) β Y =
      β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          charPlaq G R (plaquetteHolonomy4D Y (blockSite4D (Nf := Nf) X ξ, pq)) := by
    intro Y
    unfold wilsonAction4D
    rw [sum_plaquette_eq_sum_blockSite hNf]
  have hring : ∀ S₀ S₁ S₂ : ℝ,
      2 * (β * S₀) - β * S₁ - β * S₂ = β * (2 * S₀ - S₁ - S₂) := fun S₀ S₁ S₂ ↦ by ring
  rw [hU U, hU (transMove hNf σ₀ W U), hU (transMove hNf σ₀ W⁻¹ U), hring,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun pq _ ↦ ?_
  unfold transPlaqTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · exact le_of_eq (by rw [ite_eq_left ha, ite_eq_left hb])
    · rw [ite_eq_left ha, ite_eq_right hb]
      have hΔ := abs_charPlaq_transMove_secondDifference_exitFst R hNf σ₀ W U X ξ pq ha
        (Bool.eq_false_iff.mpr hb)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg β)
  · by_cases hb : ξ pq.1.2 = true
    · rw [ite_eq_right ha, ite_eq_left hb]
      have hΔ := abs_charPlaq_transMove_secondDifference_exitSnd R hNf σ₀ W U X ξ pq
        (Bool.eq_false_iff.mpr ha) hb
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg β)
    · rw [ite_eq_right ha, ite_eq_right hb,
        plaquetteHolonomy4D_transMove_interior hNf σ₀ W U X ξ pq (Bool.eq_false_iff.mpr ha)
          (Bool.eq_false_iff.mpr hb),
        plaquetteHolonomy4D_transMove_interior hNf σ₀ W⁻¹ U X ξ pq
          (Bool.eq_false_iff.mpr ha) (Bool.eq_false_iff.mpr hb)]
      exact le_of_eq (by ring)

/-! ## Section 9 (`WAT4`). The second difference of the integrated slice, class by class -/

/-- **`WAT4` (`continuous_farEdgeLoop`).** A loop of the far cell through one of its links is
    continuous in the fine field. -/
theorem continuous_farEdgeLoop {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (ν : Fin 4) :
    Continuous fun U : Link4D Nf → G ↦ farEdgeLoop σ₀ U ℓ η ν := by
  unfold farEdgeLoop
  exact ((continuous_farTrans σ₀ ℓ η).mul (continuous_apply _)).mul
    (continuous_farTrans σ₀ ℓ _).inv

/-- **`WAT4` (`continuous_transPlaqTerm`).** The term of one fine plaquette is continuous in
    the fine field. -/
theorem continuous_transPlaqTerm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    Continuous fun U : Link4D Nf → G ↦ transPlaqTerm R hNf β σ₀ W U X ξ pq := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hde : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (ν : Fin 4),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farEdgeLoop σ₀ U ℓ η ν) - 1) :=
    fun ℓ η ν ↦ hdist.comp (continuous_farEdgeLoop σ₀ ℓ η ν)
  have h0 : Continuous fun U : Link4D Nf → G ↦
      charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) :=
    (continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _)
  have hp : Continuous fun U : Link4D Nf → G ↦ charPlaq G R
      (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) :=
    h0.comp (continuous_transMove hNf σ₀ W)
  have hm : Continuous fun U : Link4D Nf → G ↦ charPlaq G R
      (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq)) :=
    h0.comp (continuous_transMove hNf σ₀ W⁻¹)
  unfold transPlaqTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_left ha, ite_eq_left hb]
      exact continuous_const.mul (((continuous_const.mul h0).sub hp).sub hm)
    · simp only [ite_eq_left ha, ite_eq_right hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_right ha, ite_eq_left hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
    · simp only [ite_eq_right ha, ite_eq_right hb]
      exact continuous_const

/-- **`WAT4` (`stapled_integratedSlice_secondDifference_le_plaquetteClasses_add_carrierTerm`).**
    THE SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD, WITH WILSON'S HALF
    CLASS BY CLASS: for the character of a continuous unitary representation, `0 ≤ a`, every
    coupling and every coarse fields, it is at most the fibre mean at `V` of the sum of
    `transPlaqTerm` over the fine plaquettes plus the kernel's second-order term of root 1016.
    In it the plaquettes with one exit direction and the kernel carry the second order in the
    turn times the distance of a loop of the far cell from the unit; the corners of the coarse
    plaquettes carry the second difference of the fine plaquette under the four carried
    turns. -/
theorem stapled_integratedSlice_secondDifference_le_plaquetteClasses_add_carrierTerm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              transPlaqTerm R hNf β σ₀ W U X ξ pq) +
          ∑ ℓ : Link4D Nc,
            (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                    frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
              ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                    (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2)) := by
  have hs := continuous_charPlaq G R
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hlog : ∀ Y : Link4D Nf → G,
      Real.log (wilsonBoltzmann4D (charPlaq G R) β Y) =
        wilsonAction4D (charPlaq G R) β Y := fun Y ↦ by
    unfold wilsonBoltzmann4D
    exact Real.log_exp _
  have hcA : Continuous fun U : Link4D Nf → G ↦ wilsonAction4D (charPlaq G R) β U := by
    have h := (continuous_wilsonBoltzmann4D G (N := Nf) hs β).log
      (fun U ↦ (wilsonBoltzmann4D_pos (charPlaq G R) β U).ne')
    have he : (fun U : Link4D Nf → G ↦ Real.log (wilsonBoltzmann4D (charPlaq G R) β U)) =
        fun U ↦ wilsonAction4D (charPlaq G R) β U := funext hlog
    rw [he] at h
    exact h
  have hTp := continuous_transMove (Nf := Nf) hNf σ₀ W
  have hTm := continuous_transMove (Nf := Nf) hNf σ₀ W⁻¹
  have hcWil : Continuous fun U : Link4D Nf → G ↦
      2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U) :=
    ((continuous_const.mul hcA).sub (hcA.comp hTp)).sub (hcA.comp hTm)
  have hloop : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ farLoop σ₀ U ℓ η σ := fun ℓ η σ ↦ by
    unfold farLoop
    exact (continuous_fwdTransPath' _ η σ).mul (continuous_farTrans σ₀ ℓ η).inv
  have hdl : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1) :=
    fun ℓ η σ ↦ hdist.comp (hloop ℓ η σ)
  have hdc : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦
        frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) - 1) :=
    fun ℓ η σ ↦ hdist.comp
      (((continuous_const.mul (hloop ℓ η σ)).mul continuous_const).mul (hloop ℓ η σ).inv)
  have hcCls : Continuous fun U : Link4D Nf → G ↦
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTerm R hNf β σ₀ W U X ξ pq :=
    continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun ξ _ ↦
      continuous_finsetSum _ fun pq _ ↦ continuous_transPlaqTerm R hNf β σ₀ W X ξ pq
  have hcCar : Continuous fun U : Link4D Nf → G ↦
      ∑ ℓ : Link4D Nc,
        (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
          ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2) := by
    refine continuous_finsetSum _ fun ℓ _ ↦ ?_
    refine (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_))).add ((continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)).pow 2)
    · exact continuous_const.mul (continuous_const.mul (hdl ℓ η σ))
    · exact continuous_const.mul (hdc ℓ η σ)
  refine (stapled_integratedSlice_secondDifference_le_wilson_add_carrierTerm G R hNf ha β
    σ₀ W V).trans ?_
  refine softFibreMean_mono' G hs β hκ hκpos (hcWil.add hcCar) (hcCls.add hcCar) fun U ↦ ?_
  exact add_le_add (wilsonAction4D_transMove_secondDifference_le R hNf β σ₀ W U) le_rfl

/-! ## Section 10 (`WAT5`). The corners: the four carried turns of a coarse plaquette -/

/-- **`WAT5` (`carriedTurn_inv`).** The turn carried from the inverse coarse turns is the
    inverse of the carried turn. -/
theorem carriedTurn_inv {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) :
    carriedTurn σ₀ W⁻¹ U ℓ η = (carriedTurn σ₀ W U ℓ η)⁻¹ := by
  unfold carriedTurn
  rw [Pi.inv_apply]
  group

/-- The matrix of a conjugate `f⁻¹ w f` is at the distance of `w` from the unit. -/
private lemma frobNorm_rho_conj_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (f w : G) :
    frobNorm (R.ρ (f⁻¹ * w * f) - 1) = frobNorm (R.ρ w - 1) := by
  have hff : R.ρ f⁻¹ * R.ρ f = 1 := by rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
  have hexp : R.ρ f⁻¹ * (R.ρ w - 1) * R.ρ f =
      R.ρ f⁻¹ * R.ρ w * R.ρ f - R.ρ f⁻¹ * R.ρ f := by noncomm_ring
  have hid : R.ρ (f⁻¹ * w * f) - 1 = R.ρ f⁻¹ * (R.ρ w - 1) * R.ρ f := by
    rw [hexp, hff, R.ρ_mul, R.ρ_mul]
  rw [hid]
  calc frobNorm (R.ρ f⁻¹ * (R.ρ w - 1) * R.ρ f)
      = frobNorm (R.ρ f⁻¹ * (R.ρ w - 1)) :=
        frobNorm_unitary_mul_right (R.ρ f⁻¹ * (R.ρ w - 1)) (rhoUnitary R f)
    _ = frobNorm (R.ρ w - 1) := frobNorm_unitary_mul_left (rhoUnitary R f⁻¹) (R.ρ w - 1)

/-- **`WAT5` (`frobNorm_rho_carriedTurn_sub_one`).** A carried turn is at the distance of its
    coarse turn from the unit: the far transport of the wire conjugates it. -/
theorem frobNorm_rho_carriedTurn_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) :
    frobNorm (R.ρ (carriedTurn σ₀ W U ℓ η) - 1) = frobNorm (R.ρ (W ℓ) - 1) := by
  unfold carriedTurn
  exact frobNorm_rho_conj_sub_one R (farTrans σ₀ U ℓ η) (W ℓ)

/-- **`WAT5` (`coarsePlaqTurnDist`).** THE SIZE OF THE TURNS OF A COARSE PLAQUETTE: the sum of
    the distances from the unit of the turns of its four coarse links. -/
def coarsePlaqTurnDist {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (W : Link4D Nc → G)
    (X : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : ℝ :=
  frobNorm (R.ρ (W (X, pq.1.1)) - 1) +
    frobNorm (R.ρ (W (shiftSite4D X pq.1.1, pq.1.2)) - 1) +
    frobNorm (R.ρ (W (shiftSite4D X pq.1.2, pq.1.1)) - 1) +
    frobNorm (R.ρ (W (X, pq.1.2)) - 1)

/-- The size of the turns of a coarse plaquette is nonnegative. -/
theorem coarsePlaqTurnDist_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (W : Link4D Nc → G)
    (X : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    0 ≤ coarsePlaqTurnDist R W X pq := by
  unfold coarsePlaqTurnDist
  exact add_nonneg (add_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
    (frobNorm_nonneg _)) (frobNorm_nonneg _)

private lemma abs_two_sub_sub_eq (c p m : ℝ) : |2 * c - p - m| = |p + m - 2 * c| := by
  rw [← abs_neg]
  congr 1
  ring

/-- **`WAT5` (`abs_charPlaq_transMove_secondDifference_corner`).** THE SECOND DIFFERENCE OF A
    CORNER PLAQUETTE, for the character of a unitary representation: between the field and
    the two moved fields (the turns `W` and `W⁻¹`) it is at most `‖1‖ T²`, `T` the sum of the
    distances from the unit of the turns of the four coarse links of the coarse plaquette.
    The three plaquettes are three words of four links, each link with its carried turn, its
    inverse, or none: the paired distances of the four blocks add. -/
theorem abs_charPlaq_transMove_secondDifference_corner {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) :
    |2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * coarsePlaqTurnDist R W X pq ^ 2 := by
  have hp := plaquetteHolonomy4D_transMove_corner hNf σ₀ W U X ξ pq ha hb
  have hm := plaquetteHolonomy4D_transMove_corner hNf σ₀ W⁻¹ U X ξ pq ha hb
  simp only [carriedTurn_inv] at hm
  have h0 : plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
            (Function.update ξ pq.1.1 false), pq.1.2) *
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
            (Function.update ξ pq.1.2 false), pq.1.1))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ := by
    rw [plaquetteHolonomy4D_pair U, shiftSite4D_blockSite4D_true_lbrc hNf X ha,
      shiftSite4D_blockSite4D_true_lbrc hNf X hb]
  have hpc := pairClose_mul R (pairClose_mul R (pairClose_mul R
      (pairClose_mul_right R (U (blockSite4D (Nf := Nf) X ξ, pq.1.1))
        (carriedTurn σ₀ W U (X, pq.1.1) (Function.update ξ pq.1.1 false)))
      (pairClose_mul_right R
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
          (Function.update ξ pq.1.1 false), pq.1.2))
        (carriedTurn σ₀ W U (shiftSite4D X pq.1.1, pq.1.2)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false))))
      (pairClose_inv R (pairClose_mul_right R
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
          (Function.update ξ pq.1.2 false), pq.1.1))
        (carriedTurn σ₀ W U (shiftSite4D X pq.1.2, pq.1.1)
          (Function.update (Function.update ξ pq.1.2 false) pq.1.1 false)))))
      (pairClose_inv R (pairClose_mul_right R (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))
        (carriedTurn σ₀ W U (X, pq.1.2) (Function.update ξ pq.1.2 false))))
  simp only [frobNorm_rho_carriedTurn_sub_one] at hpc
  unfold coarsePlaqTurnDist
  rw [hp, hm, h0, abs_two_sub_sub_eq]
  exact (pairClose_charPlaq R hpc).2

/-- **`WAT5` (`transPlaqTurnTerm`).** THE TERM OF ONE FINE PLAQUETTE WITH NO SECOND DIFFERENCE
    LEFT IN IT: `transPlaqTerm` with the corner's own second difference replaced by
    `|β| ‖1‖ T²`, `T = coarsePlaqTurnDist` the size of the turns of its coarse plaquette. At
    a corner it does not read the fine field. -/
def transPlaqTurnTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : ℝ :=
  if ξ pq.1.1 = true then
    if ξ pq.1.2 = true then
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * coarsePlaqTurnDist R W X pq ^ 2)
    else
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.1)
            (Function.update ξ pq.1.1 false) pq.1.2) - 1)))
  else
    if ξ pq.1.2 = true then
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.2)
            (Function.update ξ pq.1.2 false) pq.1.1) - 1)))
    else 0

/-- **`WAT5` (`transPlaqTerm_le_transPlaqTurnTerm`).** The term of one fine plaquette is at
    most its form with no second difference: equal off the corners, and at a corner by the
    bound of the corner plaquette. -/
theorem transPlaqTerm_le_transPlaqTurnTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    transPlaqTerm R hNf β σ₀ W U X ξ pq ≤ transPlaqTurnTerm R β σ₀ W U X ξ pq := by
  unfold transPlaqTerm transPlaqTurnTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      have hΔ := abs_charPlaq_transMove_secondDifference_corner R hNf σ₀ W U X ξ pq ha hb
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg β)
    · exact le_of_eq (by simp only [ite_eq_left ha, ite_eq_right hb])
  · by_cases hb : ξ pq.1.2 = true
    · exact le_of_eq (by simp only [ite_eq_right ha, ite_eq_left hb])
    · exact le_of_eq (by simp only [ite_eq_right ha, ite_eq_right hb])

/-- **`WAT5` (`wilsonAction4D_transMove_secondDifference_le_turnTerms`).** THE SECOND
    DIFFERENCE OF WILSON'S ACTION UNDER THE TRANSPORTED MOVE, WITH NO SECOND DIFFERENCE ON THE
    RIGHT: at most the sum over the coarse sites, the sixteen offsets and the six planes of
    `transPlaqTurnTerm`. The four corners of a coarse plaquette contribute `|β| ‖1‖ T²` each,
    `T` the size of the turns of the coarse plaquette; the plaquettes with one exit direction
    the second order in the turn times the distance of a loop of the far cell from the
    unit. -/
theorem wilsonAction4D_transMove_secondDifference_le_turnTerms {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) :
    2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U) ≤
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTurnTerm R β σ₀ W U X ξ pq :=
  (wilsonAction4D_transMove_secondDifference_le R hNf β σ₀ W U).trans
    (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun pq _ ↦
      transPlaqTerm_le_transPlaqTurnTerm R hNf β σ₀ W U X ξ pq)

/-- **`WAT5` (`continuous_transPlaqTurnTerm`).** The term with no second difference is
    continuous in the fine field. -/
theorem continuous_transPlaqTurnTerm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (β : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    Continuous fun U : Link4D Nf → G ↦ transPlaqTurnTerm R β σ₀ W U X ξ pq := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hde : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (ν : Fin 4),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farEdgeLoop σ₀ U ℓ η ν) - 1) :=
    fun ℓ η ν ↦ hdist.comp (continuous_farEdgeLoop σ₀ ℓ η ν)
  unfold transPlaqTurnTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_left ha, ite_eq_left hb]
      exact continuous_const
    · simp only [ite_eq_left ha, ite_eq_right hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_right ha, ite_eq_left hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
    · simp only [ite_eq_right ha, ite_eq_right hb]
      exact continuous_const

/-- **`WAT5` (`stapled_integratedSlice_secondDifference_le_turnTerms_add_carrierTerm`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD, WITH NO SECOND DIFFERENCE
    ON THE RIGHT: for the character of a continuous unitary representation, `0 ≤ a`, every
    coupling and every coarse fields, it is at most the fibre mean at `V` of the sum of
    `transPlaqTurnTerm` over the fine plaquettes plus the kernel's second-order term of root
    1016. Every term under the fibre mean is a size of turns of the coarse field squared,
    alone at the corners and times the distance of a loop of the far cell from the unit
    elsewhere. -/
theorem stapled_integratedSlice_secondDifference_le_turnTerms_add_carrierTerm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              transPlaqTurnTerm R β σ₀ W U X ξ pq) +
          ∑ ℓ : Link4D Nc,
            (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                    frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
              ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                    (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2)) := by
  have hs := continuous_charPlaq G R
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hloop : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ farLoop σ₀ U ℓ η σ := fun ℓ η σ ↦ by
    unfold farLoop
    exact (continuous_fwdTransPath' _ η σ).mul (continuous_farTrans σ₀ ℓ η).inv
  have hdl : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1) :=
    fun ℓ η σ ↦ hdist.comp (hloop ℓ η σ)
  have hdc : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦
        frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) - 1) :=
    fun ℓ η σ ↦ hdist.comp
      (((continuous_const.mul (hloop ℓ η σ)).mul continuous_const).mul (hloop ℓ η σ).inv)
  have hcCls : Continuous fun U : Link4D Nf → G ↦
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTerm R hNf β σ₀ W U X ξ pq :=
    continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun ξ _ ↦
      continuous_finsetSum _ fun pq _ ↦ continuous_transPlaqTerm R hNf β σ₀ W X ξ pq
  have hcTurn : Continuous fun U : Link4D Nf → G ↦
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTurnTerm R β σ₀ W U X ξ pq :=
    continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun ξ _ ↦
      continuous_finsetSum _ fun pq _ ↦ continuous_transPlaqTurnTerm R β σ₀ W X ξ pq
  have hcCar : Continuous fun U : Link4D Nf → G ↦
      ∑ ℓ : Link4D Nc,
        (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
          ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2) := by
    refine continuous_finsetSum _ fun ℓ _ ↦ ?_
    refine (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_))).add ((continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)).pow 2)
    · exact continuous_const.mul (continuous_const.mul (hdl ℓ η σ))
    · exact continuous_const.mul (hdc ℓ η σ)
  refine (stapled_integratedSlice_secondDifference_le_plaquetteClasses_add_carrierTerm G R hNf
    ha β σ₀ W V).trans ?_
  refine softFibreMean_mono' G hs β hκ hκpos (hcCls.add hcCar) (hcTurn.add hcCar) fun U ↦ ?_
  exact add_le_add (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun ξ _ ↦
    Finset.sum_le_sum fun pq _ ↦ transPlaqTerm_le_transPlaqTurnTerm R hNf β σ₀ W U X ξ pq)
    le_rfl

/-! ## Section 11 (`WAT6`). The corners, from the first difference of the corner plaquette -/

/-- **`WAT6` (`pairClose_plaquetteHolonomy4D_transMove_corner`).** The corner plaquette at the
    two moved fields (the turns `W` and `W⁻¹`) and at the field: three words at the paired
    distance `coarsePlaqTurnDist`, the sizes of the turns of the four coarse links. -/
theorem pairClose_plaquetteHolonomy4D_transMove_corner {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) :
    PairClose R
      (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq))
      (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))
      (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))
      (coarsePlaqTurnDist R W X pq) := by
  have hp := plaquetteHolonomy4D_transMove_corner hNf σ₀ W U X ξ pq ha hb
  have hm := plaquetteHolonomy4D_transMove_corner hNf σ₀ W⁻¹ U X ξ pq ha hb
  simp only [carriedTurn_inv] at hm
  have h0 : plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
            (Function.update ξ pq.1.1 false), pq.1.2) *
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
            (Function.update ξ pq.1.2 false), pq.1.1))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ := by
    rw [plaquetteHolonomy4D_pair U, shiftSite4D_blockSite4D_true_lbrc hNf X ha,
      shiftSite4D_blockSite4D_true_lbrc hNf X hb]
  have hpc := pairClose_mul R (pairClose_mul R (pairClose_mul R
      (pairClose_mul_right R (U (blockSite4D (Nf := Nf) X ξ, pq.1.1))
        (carriedTurn σ₀ W U (X, pq.1.1) (Function.update ξ pq.1.1 false)))
      (pairClose_mul_right R
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
          (Function.update ξ pq.1.1 false), pq.1.2))
        (carriedTurn σ₀ W U (shiftSite4D X pq.1.1, pq.1.2)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false))))
      (pairClose_inv R (pairClose_mul_right R
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
          (Function.update ξ pq.1.2 false), pq.1.1))
        (carriedTurn σ₀ W U (shiftSite4D X pq.1.2, pq.1.1)
          (Function.update (Function.update ξ pq.1.2 false) pq.1.1 false)))))
      (pairClose_inv R (pairClose_mul_right R (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))
        (carriedTurn σ₀ W U (X, pq.1.2) (Function.update ξ pq.1.2 false))))
  simp only [frobNorm_rho_carriedTurn_sub_one] at hpc
  unfold coarsePlaqTurnDist
  rw [hp, hm, h0]
  exact hpc

/-- **`WAT6` (`abs_charPlaq_transMove_secondDifference_corner_firstDifference`).** THE SECOND
    DIFFERENCE OF A CORNER PLAQUETTE FROM ITS FIRST DIFFERENCE: with `D` the distance of the
    matrices of the corner plaquette at the moved field and at the field, `T` the sizes of the
    turns of the four coarse links and `p` the corner plaquette of the field, it is at most
    `‖1‖ D² + 2 T⁴ + 2 T² (‖ρ(p) − 1‖ + D)`. Where the four carried turns cancel in the corner
    word, `D` is small and the sizes enter at the fourth order or times the distance of the
    fine plaquette from the unit. -/
theorem abs_charPlaq_transMove_secondDifference_corner_firstDifference {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) :
    |2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
              (blockSite4D (Nf := Nf) X ξ, pq)) -
            R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ^ 2 +
        2 * coarsePlaqTurnDist R W X pq ^ 4 +
        2 * coarsePlaqTurnDist R W X pq ^ 2 *
          (frobNorm (R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) - 1) +
            frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
                (blockSite4D (Nf := Nf) X ξ, pq)) -
              R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)))) := by
  rw [abs_two_sub_sub_eq]
  exact pairClose_charPlaq_sq_firstDifference R
    (pairClose_plaquetteHolonomy4D_transMove_corner R hNf σ₀ W U X ξ pq ha hb)

/-- **`WAT6` (`transPlaqFirstTerm`).** THE TERM OF ONE FINE PLAQUETTE FROM THE FIRST DIFFERENCE
    AT THE CORNERS: `transPlaqTerm` with the corner's own second difference replaced by
    `|β| (‖1‖ D² + 2 T⁴ + 2 T² (‖ρ(p) − 1‖ + D))`. -/
def transPlaqFirstTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : ℝ :=
  if ξ pq.1.1 = true then
    if ξ pq.1.2 = true then
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
              (blockSite4D (Nf := Nf) X ξ, pq)) -
            R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ^ 2 +
        2 * coarsePlaqTurnDist R W X pq ^ 4 +
        2 * coarsePlaqTurnDist R W X pq ^ 2 *
          (frobNorm (R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) - 1) +
            frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
                (blockSite4D (Nf := Nf) X ξ, pq)) -
              R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)))))
    else
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.1)
            (Function.update ξ pq.1.1 false) pq.1.2) - 1)))
  else
    if ξ pq.1.2 = true then
      |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (4 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) ^ 2 *
          frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.2)
            (Function.update ξ pq.1.2 false) pq.1.1) - 1)))
    else 0

/-- **`WAT6` (`transPlaqTerm_le_transPlaqFirstTerm`).** The term of one fine plaquette is at
    most its form from the first difference: equal off the corners. -/
theorem transPlaqTerm_le_transPlaqFirstTerm {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    transPlaqTerm R hNf β σ₀ W U X ξ pq ≤ transPlaqFirstTerm R hNf β σ₀ W U X ξ pq := by
  unfold transPlaqTerm transPlaqFirstTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_left ha, ite_eq_left hb]
      have hΔ := abs_charPlaq_transMove_secondDifference_corner_firstDifference R hNf σ₀ W U
        X ξ pq ha hb
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg β)
    · exact le_of_eq (by simp only [ite_eq_left ha, ite_eq_right hb])
  · by_cases hb : ξ pq.1.2 = true
    · exact le_of_eq (by simp only [ite_eq_right ha, ite_eq_left hb])
    · exact le_of_eq (by simp only [ite_eq_right ha, ite_eq_right hb])

/-- **`WAT6` (`wilsonAction4D_transMove_secondDifference_le_firstTerms`).** THE SECOND DIFFERENCE
    OF WILSON'S ACTION UNDER THE TRANSPORTED MOVE FROM THE FIRST DIFFERENCES OF THE CORNERS: at
    most the sum of `transPlaqFirstTerm`. -/
theorem wilsonAction4D_transMove_secondDifference_le_firstTerms {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) :
    2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U) ≤
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqFirstTerm R hNf β σ₀ W U X ξ pq :=
  (wilsonAction4D_transMove_secondDifference_le R hNf β σ₀ W U).trans
    (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun pq _ ↦
      transPlaqTerm_le_transPlaqFirstTerm R hNf β σ₀ W U X ξ pq)

/-- **`WAT6` (`continuous_transPlaqFirstTerm`).** The term from the first difference is
    continuous in the fine field. -/
theorem continuous_transPlaqFirstTerm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    Continuous fun U : Link4D Nf → G ↦ transPlaqFirstTerm R hNf β σ₀ W U X ξ pq := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hde : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (ν : Fin 4),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farEdgeLoop σ₀ U ℓ η ν) - 1) :=
    fun ℓ η ν ↦ hdist.comp (continuous_farEdgeLoop σ₀ ℓ η ν)
  have h0 : Continuous fun U : Link4D Nf → G ↦
      R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) :=
    hρc.comp (continuous_plaquetteHolonomy4D G _)
  have hp : Continuous fun U : Link4D Nf → G ↦
      R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) :=
    h0.comp (continuous_transMove hNf σ₀ W)
  have hD : Continuous fun U : Link4D Nf → G ↦
      frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) :=
    continuous_frobNorm.comp (hp.sub h0)
  have hP : Continuous fun U : Link4D Nf → G ↦
      frobNorm (R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) - 1) :=
    continuous_frobNorm.comp (h0.sub continuous_const)
  unfold transPlaqFirstTerm
  by_cases ha : ξ pq.1.1 = true
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_left ha, ite_eq_left hb]
      exact continuous_const.mul (((continuous_const.mul (hD.pow 2)).add continuous_const).add
        (continuous_const.mul (hP.add hD)))
    · simp only [ite_eq_left ha, ite_eq_right hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
  · by_cases hb : ξ pq.1.2 = true
    · simp only [ite_eq_right ha, ite_eq_left hb]
      exact continuous_const.mul (continuous_const.mul (continuous_const.mul (hde _ _ _)))
    · simp only [ite_eq_right ha, ite_eq_right hb]
      exact continuous_const

/-- **`WAT6` (`stapled_integratedSlice_secondDifference_le_firstTerms_add_carrierTerm`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY COARSE FIELD, FROM THE FIRST DIFFERENCES
    OF THE CORNERS: at most the fibre mean at `V` of the sum of `transPlaqFirstTerm` over the
    fine plaquettes plus the kernel's second-order term of root 1016. Under the fibre mean
    stand: the square of the first difference of each corner plaquette; the sizes of the turns
    squared times the distance from the unit of a fine plaquette or of a loop of the far cell;
    the sizes to the fourth power. -/
theorem stapled_integratedSlice_secondDifference_le_firstTerms_add_carrierTerm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              transPlaqFirstTerm R hNf β σ₀ W U X ξ pq) +
          ∑ ℓ : Link4D Nc,
            (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                    frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
              ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                    (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2)) := by
  have hs := continuous_charPlaq G R
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hdist : Continuous fun c : G ↦ frobNorm (R.ρ c - 1) :=
    continuous_frobNorm.comp (hρc.sub continuous_const)
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hloop : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ farLoop σ₀ U ℓ η σ := fun ℓ η σ ↦ by
    unfold farLoop
    exact (continuous_fwdTransPath' _ η σ).mul (continuous_farTrans σ₀ ℓ η).inv
  have hdl : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦ frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1) :=
    fun ℓ η σ ↦ hdist.comp (hloop ℓ η σ)
  have hdc : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → G ↦
        frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ * (farLoop σ₀ U ℓ η σ)⁻¹) - 1) :=
    fun ℓ η σ ↦ hdist.comp
      (((continuous_const.mul (hloop ℓ η σ)).mul continuous_const).mul (hloop ℓ η σ).inv)
  have hcCls : Continuous fun U : Link4D Nf → G ↦
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqTerm R hNf β σ₀ W U X ξ pq :=
    continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun ξ _ ↦
      continuous_finsetSum _ fun pq _ ↦ continuous_transPlaqTerm R hNf β σ₀ W X ξ pq
  have hcFirst : Continuous fun U : Link4D Nf → G ↦
      ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          transPlaqFirstTerm R hNf β σ₀ W U X ξ pq :=
    continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun ξ _ ↦
      continuous_finsetSum _ fun pq _ ↦ continuous_transPlaqFirstTerm R hNf β σ₀ W X ξ pq
  have hcCar : Continuous fun U : Link4D Nf → G ↦
      ∑ ℓ : Link4D Nc,
        (2 * ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              (4 * frobNorm (R.ρ (W ℓ) - 1) ^ 2 *
                frobNorm (R.ρ (farLoop σ₀ U ℓ η σ) - 1))) +
          ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              frobNorm (R.ρ (W ℓ * farLoop σ₀ U ℓ η σ * (W ℓ)⁻¹ *
                (farLoop σ₀ U ℓ η σ)⁻¹) - 1)) ^ 2) := by
    refine continuous_finsetSum _ fun ℓ _ ↦ ?_
    refine (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ ?_))).add ((continuous_const.mul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)).pow 2)
    · exact continuous_const.mul (continuous_const.mul (hdl ℓ η σ))
    · exact continuous_const.mul (hdc ℓ η σ)
  refine (stapled_integratedSlice_secondDifference_le_plaquetteClasses_add_carrierTerm G R hNf
    ha β σ₀ W V).trans ?_
  refine softFibreMean_mono' G hs β hκ hκpos (hcCls.add hcCar) (hcFirst.add hcCar) fun U ↦ ?_
  exact add_le_add (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun ξ _ ↦
    Finset.sum_le_sum fun pq _ ↦ transPlaqTerm_le_transPlaqFirstTerm R hNf β σ₀ W U X ξ pq)
    le_rfl

/-! ## Section 12 (`WAT7`). The corners: the first difference against the coarse plaquette -/

/-- A word between two fixed factors: `h x z` and `h y z` are at the distance of `x` and `y`. -/
private lemma frobNorm_rho_sandwich_sub {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (h x y z : G) :
    frobNorm (R.ρ (h * x * z) - R.ρ (h * y * z)) = frobNorm (R.ρ x - R.ρ y) := by
  have hid : R.ρ (h * x * z) - R.ρ (h * y * z) = R.ρ h * (R.ρ x - R.ρ y) * R.ρ z := by
    rw [R.ρ_mul (h * x) z, R.ρ_mul h x, R.ρ_mul (h * y) z, R.ρ_mul h y]
    noncomm_ring
  rw [hid]
  calc frobNorm (R.ρ h * (R.ρ x - R.ρ y) * R.ρ z)
      = frobNorm (R.ρ h * (R.ρ x - R.ρ y)) :=
        frobNorm_unitary_mul_right (R.ρ h * (R.ρ x - R.ρ y)) (rhoUnitary R z)
    _ = frobNorm (R.ρ x - R.ρ y) :=
        frobNorm_unitary_mul_left (rhoUnitary R h) (R.ρ x - R.ρ y)

/-- A conjugate `c x c⁻¹` is at the distance of `x` from the unit. -/
private lemma frobNorm_rho_conj_left_sub_one {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (c x : G) :
    frobNorm (R.ρ (c * x * c⁻¹) - 1) = frobNorm (R.ρ x - 1) := by
  have h := frobNorm_rho_sandwich_sub R c x 1 c⁻¹
  rw [mul_one, mul_inv_cancel, R.ρ_one] at h
  exact h

/-- From the distance of two words to their distances from the unit. -/
private lemma frobNorm_rho_sub_one_le_of_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {y z : G} {e : ℝ}
    (h : frobNorm (R.ρ y - R.ρ z) ≤ e) :
    frobNorm (R.ρ y - 1) ≤ frobNorm (R.ρ z - 1) + e := by
  have hsplit : R.ρ y - 1 = (R.ρ y - R.ρ z) + (R.ρ z - 1) := by abel
  have hadd := frobNorm_add_le (R.ρ y - R.ρ z) (R.ρ z - 1)
  rw [hsplit]
  linarith

/-- **`WAT7` (`frobNorm_rho_conj_sub_conj_le`).** TWO CONJUGATES OF ONE ELEMENT: `g w g⁻¹` and
    `h w h⁻¹` are within `2 ‖ρ(w) − 1‖ ‖ρ(h⁻¹ g) − 1‖` of each other. -/
theorem frobNorm_rho_conj_sub_conj_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h w : G) :
    frobNorm (R.ρ (g * w * g⁻¹) - R.ρ (h * w * h⁻¹)) ≤
      2 * frobNorm (R.ρ w - 1) * frobNorm (R.ρ (h⁻¹ * g) - 1) := by
  have hword : g * w * g⁻¹ = h * (h⁻¹ * g * w * (h⁻¹ * g)⁻¹) * h⁻¹ := by group
  rw [hword, frobNorm_rho_sandwich_sub R h (h⁻¹ * g * w * (h⁻¹ * g)⁻¹) w h⁻¹,
    ← frobNorm_rho_mul_inv_sub_one R (h⁻¹ * g * w * (h⁻¹ * g)⁻¹) w]
  calc frobNorm (R.ρ (h⁻¹ * g * w * (h⁻¹ * g)⁻¹ * w⁻¹) - 1)
      ≤ 2 * frobNorm (R.ρ (h⁻¹ * g) - 1) * frobNorm (R.ρ w - 1) :=
        frobNorm_rho_commutator_sub_one_le R (h⁻¹ * g) w
    _ = 2 * frobNorm (R.ρ w - 1) * frobNorm (R.ρ (h⁻¹ * g) - 1) := by ring

/-- **`WAT7` (`frobNorm_rho_fourConj_sub_le`).** A WORD OF FOUR CONJUGATES: with the conjugating
    elements changed from `b_i` to `a_i`, the word moves by at most
    `Σ_i 2 ‖ρ(w_i) − 1‖ ‖ρ(b_i⁻¹ a_i) − 1‖`. -/
theorem frobNorm_rho_fourConj_sub_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ w₁ w₂ w₃ w₄ : G) :
    frobNorm (R.ρ (a₁ * w₁ * a₁⁻¹ * (a₂ * w₂ * a₂⁻¹) * (a₃ * w₃ * a₃⁻¹) * (a₄ * w₄ * a₄⁻¹)) -
        R.ρ (b₁ * w₁ * b₁⁻¹ * (b₂ * w₂ * b₂⁻¹) * (b₃ * w₃ * b₃⁻¹) * (b₄ * w₄ * b₄⁻¹))) ≤
      2 * frobNorm (R.ρ w₁ - 1) * frobNorm (R.ρ (b₁⁻¹ * a₁) - 1) +
        2 * frobNorm (R.ρ w₂ - 1) * frobNorm (R.ρ (b₂⁻¹ * a₂) - 1) +
        2 * frobNorm (R.ρ w₃ - 1) * frobNorm (R.ρ (b₃⁻¹ * a₃) - 1) +
        2 * frobNorm (R.ρ w₄ - 1) * frobNorm (R.ρ (b₄⁻¹ * a₄) - 1) := by
  have h1 := frobNorm_rho_conj_sub_conj_le R a₁ b₁ w₁
  have h2 := frobNorm_rho_conj_sub_conj_le R a₂ b₂ w₂
  have h3 := frobNorm_rho_conj_sub_conj_le R a₃ b₃ w₃
  have h4 := frobNorm_rho_conj_sub_conj_le R a₄ b₄ w₄
  have s1 := frobNorm_rho_mul_sub_le R
    (a₁ * w₁ * a₁⁻¹ * (a₂ * w₂ * a₂⁻¹) * (a₃ * w₃ * a₃⁻¹))
    (b₁ * w₁ * b₁⁻¹ * (b₂ * w₂ * b₂⁻¹) * (b₃ * w₃ * b₃⁻¹)) (a₄ * w₄ * a₄⁻¹) (b₄ * w₄ * b₄⁻¹)
  have s2 := frobNorm_rho_mul_sub_le R (a₁ * w₁ * a₁⁻¹ * (a₂ * w₂ * a₂⁻¹))
    (b₁ * w₁ * b₁⁻¹ * (b₂ * w₂ * b₂⁻¹)) (a₃ * w₃ * a₃⁻¹) (b₃ * w₃ * b₃⁻¹)
  have s3 := frobNorm_rho_mul_sub_le R (a₁ * w₁ * a₁⁻¹) (b₁ * w₁ * b₁⁻¹) (a₂ * w₂ * a₂⁻¹)
    (b₂ * w₂ * b₂⁻¹)
  linarith

/-- The corner word of the moved field over the corner word of the field, conjugated by `c`:
    a word of four conjugates of the turns. -/
private lemma cornerWord_conj_eq {G : Type*} [Group G]
    (c u₁ u₂ u₃ u₄ f₁ f₂ f₃ f₄ w₁ w₂ w₃ w₄ : G) :
    c * (u₁ * (f₁⁻¹ * w₁ * f₁) * (u₂ * (f₂⁻¹ * w₂ * f₂)) * (u₃ * (f₃⁻¹ * w₃ * f₃))⁻¹ *
          (u₄ * (f₄⁻¹ * w₄ * f₄))⁻¹ * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)⁻¹) * c⁻¹ =
      c * u₁ * f₁⁻¹ * w₁ * (c * u₁ * f₁⁻¹)⁻¹ *
        (c * u₁ * u₂ * f₂⁻¹ * w₂ * (c * u₁ * u₂ * f₂⁻¹)⁻¹) *
        (c * u₁ * u₂ * f₃⁻¹ * w₃⁻¹ * (c * u₁ * u₂ * f₃⁻¹)⁻¹) *
        (c * u₁ * u₂ * u₃⁻¹ * f₄⁻¹ * w₄⁻¹ * (c * u₁ * u₂ * u₃⁻¹ * f₄⁻¹)⁻¹) := by
  group

/-- The coarse plaquette of the turned field over the coarse plaquette of the field: a word of
    four conjugates of the turns. -/
private lemma coarseWord_eq {G : Type*} [Group G] (v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ : G) :
    v₁ * w₁ * (v₂ * w₂) * (v₃ * w₃)⁻¹ * (v₄ * w₄)⁻¹ * (v₁ * v₂ * v₃⁻¹ * v₄⁻¹)⁻¹ =
      v₁ * w₁ * v₁⁻¹ * (v₁ * v₂ * w₂ * (v₁ * v₂)⁻¹) * (v₁ * v₂ * w₃⁻¹ * (v₁ * v₂)⁻¹) *
        (v₁ * v₂ * v₃⁻¹ * w₄⁻¹ * (v₁ * v₂ * v₃⁻¹)⁻¹) := by
  group

/-- **`WAT7` (`frobNorm_rho_cornerWord_firstDifference_le`).** THE CORNER WORD AGAINST THE COARSE
    WORD, in a group. Let `P` be the word of four links `u_i`, each with the conjugate
    `f_i⁻¹ w_i f_i` of a turn, `P₀` the word of the links, `Q` the plaquette word of four
    elements `v_i` with the right factors `w_i`, `Q₀` the word of the `v_i`. For every `c`:
    `‖ρ(P) − ρ(P₀)‖ ≤ ‖ρ(Q) − ρ(Q₀)‖ + Σ_i 2 ‖ρ(w_i) − 1‖ ‖ρ(b_i⁻¹ c a_i) − 1‖`, with
    `a_i` the path of the links to the end of the `i`-th link followed by `f_i⁻¹`, and `b_i`
    the word of the `v_j` to the end of the `i`-th coarse link. -/
theorem frobNorm_rho_cornerWord_firstDifference_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {P P₀ Q Q₀ u₁ u₂ u₃ u₄ f₁ f₂ f₃ f₄ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ : G} (c : G)
    (hP : P = u₁ * (f₁⁻¹ * w₁ * f₁) * (u₂ * (f₂⁻¹ * w₂ * f₂)) * (u₃ * (f₃⁻¹ * w₃ * f₃))⁻¹ *
      (u₄ * (f₄⁻¹ * w₄ * f₄))⁻¹)
    (hP₀ : P₀ = u₁ * u₂ * u₃⁻¹ * u₄⁻¹)
    (hQ : Q = v₁ * w₁ * (v₂ * w₂) * (v₃ * w₃)⁻¹ * (v₄ * w₄)⁻¹)
    (hQ₀ : Q₀ = v₁ * v₂ * v₃⁻¹ * v₄⁻¹) :
    frobNorm (R.ρ P - R.ρ P₀) ≤
      frobNorm (R.ρ Q - R.ρ Q₀) +
        2 * frobNorm (R.ρ w₁ - 1) * frobNorm (R.ρ (v₁⁻¹ * (c * u₁ * f₁⁻¹)) - 1) +
        2 * frobNorm (R.ρ w₂ - 1) *
          frobNorm (R.ρ ((v₁ * v₂)⁻¹ * (c * u₁ * u₂ * f₂⁻¹)) - 1) +
        2 * frobNorm (R.ρ w₃ - 1) *
          frobNorm (R.ρ ((v₁ * v₂)⁻¹ * (c * u₁ * u₂ * f₃⁻¹)) - 1) +
        2 * frobNorm (R.ρ w₄ - 1) *
          frobNorm (R.ρ ((v₁ * v₂ * v₃⁻¹)⁻¹ * (c * u₁ * u₂ * u₃⁻¹ * f₄⁻¹)) - 1) := by
  have hfour := frobNorm_rho_fourConj_sub_le R (c * u₁ * f₁⁻¹) (c * u₁ * u₂ * f₂⁻¹)
    (c * u₁ * u₂ * f₃⁻¹) (c * u₁ * u₂ * u₃⁻¹ * f₄⁻¹) v₁ (v₁ * v₂) (v₁ * v₂) (v₁ * v₂ * v₃⁻¹)
    w₁ w₂ w₃⁻¹ w₄⁻¹
  rw [frobNorm_rho_inv_sub_one R w₃, frobNorm_rho_inv_sub_one R w₄,
    ← cornerWord_conj_eq c u₁ u₂ u₃ u₄ f₁ f₂ f₃ f₄ w₁ w₂ w₃ w₄,
    ← coarseWord_eq v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄, ← hP, ← hP₀, ← hQ, ← hQ₀] at hfour
  have h1 := frobNorm_rho_sub_one_le_of_sub_le R hfour
  rw [frobNorm_rho_conj_left_sub_one R c (P * P₀⁻¹), frobNorm_rho_mul_inv_sub_one R P P₀,
    frobNorm_rho_mul_inv_sub_one R Q Q₀] at h1
  linarith

/-- **`WAT7` (`frobNorm_rho_transMove_corner_firstDifference_le`).** THE FIRST DIFFERENCE OF A
    CORNER PLAQUETTE AGAINST THE FIRST DIFFERENCE OF THE COARSE PLAQUETTE. For coarse fields `V`
    and `V W`, every fine field and every group element `c`: the distance of the matrices of
    the corner plaquette at the moved field and at the field is at most the distance of the
    matrices of the coarse plaquette at `V W` and at `V`, plus, for each of the four coarse
    links of the coarse plaquette, twice the size of its turn times the distance from the unit
    of the word that compares the fine path to the end of its exit link (from the base of the
    corner, back along the far transport) with the coarse path to the end of the coarse
    link. -/
theorem frobNorm_rho_transMove_corner_firstDifference_le {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) (c : G) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ≤
      frobNorm (R.ρ (plaquetteHolonomy4D (V * W) (X, pq)) -
          R.ρ (plaquetteHolonomy4D V (X, pq))) +
        2 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) *
          frobNorm (R.ρ ((V (X, pq.1.1))⁻¹ *
            (c * U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
              (farTrans σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false))⁻¹)) - 1) +
        2 * frobNorm (R.ρ (W (shiftSite4D X pq.1.1, pq.1.2)) - 1) *
          frobNorm (R.ρ ((V (X, pq.1.1) * V (shiftSite4D X pq.1.1, pq.1.2))⁻¹ *
            (c * U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
              U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
                (Function.update ξ pq.1.1 false), pq.1.2) *
              (farTrans σ₀ U (shiftSite4D X pq.1.1, pq.1.2)
                (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false))⁻¹)) - 1) +
        2 * frobNorm (R.ρ (W (shiftSite4D X pq.1.2, pq.1.1)) - 1) *
          frobNorm (R.ρ ((V (X, pq.1.1) * V (shiftSite4D X pq.1.1, pq.1.2))⁻¹ *
            (c * U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
              U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
                (Function.update ξ pq.1.1 false), pq.1.2) *
              (farTrans σ₀ U (shiftSite4D X pq.1.2, pq.1.1)
                (Function.update (Function.update ξ pq.1.2 false) pq.1.1 false))⁻¹)) - 1) +
        2 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) *
          frobNorm (R.ρ ((V (X, pq.1.1) * V (shiftSite4D X pq.1.1, pq.1.2) *
              (V (shiftSite4D X pq.1.2, pq.1.1))⁻¹)⁻¹ *
            (c * U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
              U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
                (Function.update ξ pq.1.1 false), pq.1.2) *
              (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
                (Function.update ξ pq.1.2 false), pq.1.1))⁻¹ *
              (farTrans σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false))⁻¹)) - 1) := by
  have hp := plaquetteHolonomy4D_transMove_corner hNf σ₀ W U X ξ pq ha hb
  have h0 : plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
          U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
            (Function.update ξ pq.1.1 false), pq.1.2) *
        (U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.2)
            (Function.update ξ pq.1.2 false), pq.1.1))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ := by
    rw [plaquetteHolonomy4D_pair U, shiftSite4D_blockSite4D_true_lbrc hNf X ha,
      shiftSite4D_blockSite4D_true_lbrc hNf X hb]
  have hq : plaquetteHolonomy4D (V * W) (X, pq) =
      V (X, pq.1.1) * W (X, pq.1.1) *
          (V (shiftSite4D X pq.1.1, pq.1.2) * W (shiftSite4D X pq.1.1, pq.1.2)) *
        (V (shiftSite4D X pq.1.2, pq.1.1) * W (shiftSite4D X pq.1.2, pq.1.1))⁻¹ *
        (V (X, pq.1.2) * W (X, pq.1.2))⁻¹ := rfl
  have hq0 := plaquetteHolonomy4D_pair V X pq
  exact frobNorm_rho_cornerWord_firstDifference_le R c hp h0 hq hq0

/-! ### The other classes: the first difference in matrix distance -/

/-- The group commutator `w g w⁻¹ g⁻¹` is at the distance of the matrix commutator
    `ρ(w) ρ(g) - ρ(g) ρ(w)` from the unit. -/
private lemma frobNorm_rho_groupCommutator_sub_one {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (w g : G) :
    frobNorm (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) = frobNorm (R.ρ w * R.ρ g - R.ρ g * R.ρ w) := by
  have e1 : g * w * (w⁻¹ * g⁻¹) = 1 := by group
  have e2 : w * g * w⁻¹ * g⁻¹ = w * g * (w⁻¹ * g⁻¹) := by group
  have h1 : R.ρ g * R.ρ w * R.ρ (w⁻¹ * g⁻¹) = 1 := by
    rw [← R.ρ_mul g w, ← R.ρ_mul (g * w) (w⁻¹ * g⁻¹), e1, R.ρ_one]
  have hid : R.ρ (w * g * w⁻¹ * g⁻¹) - 1 =
      (R.ρ w * R.ρ g - R.ρ g * R.ρ w) * R.ρ (w⁻¹ * g⁻¹) := by
    rw [e2, R.ρ_mul (w * g) (w⁻¹ * g⁻¹), R.ρ_mul w g, sub_mul, h1]
  rw [hid]
  exact frobNorm_unitary_mul_right (R.ρ w * R.ρ g - R.ρ g * R.ρ w) (rhoUnitary R (w⁻¹ * g⁻¹))

/-- A word `A C A⁻¹ p` is at the distance of `C` from the unit away from `p`. -/
private lemma frobNorm_rho_conj_mul_sub {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (A C p : G) :
    frobNorm (R.ρ (A * C * A⁻¹ * p) - R.ρ p) = frobNorm (R.ρ C - 1) := by
  have h := frobNorm_rho_mul_inv_sub_one R (A * C * A⁻¹ * p) p
  have e : A * C * A⁻¹ * p * p⁻¹ = A * C * A⁻¹ := by group
  rw [e, frobNorm_rho_conj_left_sub_one R A C] at h
  exact h.symm

/-- **`WAT7` (`frobNorm_rho_transMove_interior_firstDifference`).** A fine plaquette with no
    exit link is kept by the move: its first difference in matrix distance is zero. -/
theorem frobNorm_rho_transMove_interior_firstDifference {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = false) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) = 0 := by
  rw [plaquetteHolonomy4D_transMove_interior hNf σ₀ W U X ξ pq ha hb, sub_self, frobNorm_zero]

/-- **`WAT7` (`frobNorm_rho_transMove_exitFst_firstDifference`).** A PLAQUETTE WITH EXIT LINKS IN
    ITS FIRST DIRECTION ALONE: its first difference in matrix distance IS the Frobenius norm of
    the matrix commutator of the turn `W (X, a)` with the loop `farEdgeLoop` of the far cell. -/
theorem frobNorm_rho_transMove_exitFst_firstDifference {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) =
      frobNorm (R.ρ (W (X, pq.1.1)) *
          R.ρ (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2) -
        R.ρ (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2) *
          R.ρ (W (X, pq.1.1))) := by
  rw [plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb,
    frobNorm_rho_conj_mul_sub R, frobNorm_rho_groupCommutator_sub_one R]

/-- **`WAT7` (`frobNorm_rho_transMove_exitFst_firstDifference_le`).** The same class: at most
    twice the size of the turn `W (X, a)` times the distance of the far loop from the unit. -/
theorem frobNorm_rho_transMove_exitFst_firstDifference_le {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ≤
      2 * frobNorm (R.ρ (W (X, pq.1.1)) - 1) *
        frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.1)
          (Function.update ξ pq.1.1 false) pq.1.2) - 1) := by
  rw [plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb,
    frobNorm_rho_conj_mul_sub R]
  exact frobNorm_rho_commutator_sub_one_le R _ _

/-- **`WAT7` (`frobNorm_rho_transMove_exitSnd_firstDifference`).** A PLAQUETTE WITH EXIT LINKS IN
    ITS SECOND DIRECTION ALONE: its first difference in matrix distance IS the Frobenius norm of
    the matrix commutator of the turn `W (X, b)` with the inverse of the loop `farEdgeLoop`. -/
theorem frobNorm_rho_transMove_exitSnd_firstDifference {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) =
      frobNorm (R.ρ (W (X, pq.1.2)) *
          R.ρ ((farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹) -
        R.ρ ((farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹) *
          R.ρ (W (X, pq.1.2))) := by
  rw [plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W U X ξ pq ha hb,
    frobNorm_rho_conj_mul_sub R, frobNorm_rho_groupCommutator_sub_one R]

/-- **`WAT7` (`frobNorm_rho_transMove_exitSnd_firstDifference_le`).** The same class: at most
    twice the size of the turn `W (X, b)` times the distance of the far loop from the unit. -/
theorem frobNorm_rho_transMove_exitSnd_firstDifference_le {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ≤
      2 * frobNorm (R.ρ (W (X, pq.1.2)) - 1) *
        frobNorm (R.ρ (farEdgeLoop σ₀ U (X, pq.1.2)
          (Function.update ξ pq.1.2 false) pq.1.1) - 1) := by
  rw [plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W U X ξ pq ha hb,
    frobNorm_rho_conj_mul_sub R]
  have h := frobNorm_rho_commutator_sub_one_le R (W (X, pq.1.2))
    (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹
  rw [frobNorm_rho_inv_sub_one R
    (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)] at h
  exact h

end

end Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
