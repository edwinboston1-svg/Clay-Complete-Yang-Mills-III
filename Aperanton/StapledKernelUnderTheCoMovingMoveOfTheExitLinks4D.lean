/-
  Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
  The co-moving move of the fine field by a coarse field `W`: the exit links of the wires of
  every coarse link `ℓ` are multiplied on the right by `W ℓ` (the right move by the library's
  canonical fine field of `W`). The move preserves the Haar measure of the fine links, no
  transport reads it, and the kernel of a coarse link reads `W ℓ` conjugated by the transport
  of the far cell, path by path. Where those transports commute with `W` the right translation
  of the coarse field by `W` cancels the move exactly: the stapled block kernel is unchanged,
  the response of the integrated slice to the coarse field is the fibre mean of the ratio of
  Wilson's weights along the move, and its second difference is at most the fibre mean of the
  second difference of Wilson's action.
-/
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
import Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
import Batteries.Tactic.OpenPrivate

set_option linter.style.header false

/-!
# The stapled kernel under the co-moving move of the exit links

## What it binds

The stapled path `stapledPathHolonomy` of a coarse link (the transport `fwdTransPath` of the
near cell, the two links `longTwoStep` of a wire, the inverse transport of the far cell), the
stapled link action `stapledLinkAct`, its normaliser `stapledLinkNorm`, the link kernel
`stapledLinkKer` and the block kernel `stapledBlockKer`; the canonical fine field
`canonicalFineField` of a coarse field (root 936 and the module of its definition); the
product Haar measure `linkHaar4D` of the fine links and the right move `configRightMul` of a
configuration (root 995); Wilson's action `wilsonAction4D`, Wilson's expectation
`ymExpect4D`, the fibre mean `softFibreMean` and the second difference along a lift under
Wilson's measure (root 998).

## What the module proves

* `CMV0` (`exitLink`, `exitLink_eq_blockSite`, `exitMove`, `exitMove_apply`,
  `exitMove_intra`, `exitMove_exitLink`, `continuous_exitMove`,
  `measurePreserving_exitMove_linkHaar4D`). THE MOVE: the exit link of the wire `η` of a coarse
  link `ℓ` is the second link of that wire; `exitMove hNf W` multiplies the exit links of the
  eight wires of every coarse link `ℓ` on the right by `W ℓ` and keeps every fine link inside a
  block. It is the right move by the canonical fine field of `W`, continuous, and it preserves
  the Haar measure of the fine links.
* `CMV2` (`condStepHol_exitMove_blockSite`, `fwdTransPath_exitMove`, `longTwoStep_exitMove`).
  NO TRANSPORT READS THE MOVE; the two links of a wire of `ℓ` gain the factor `W ℓ` on the
  right.
* `CMV3` (`stapledPathHolonomy_exitMove`). THE STAPLED PATH: the path of `ℓ` is multiplied on
  the right by `F (W ℓ) F⁻¹`, `F` the transport of the far cell along the path's order.
* `CMV4` (`stapledLinkAct_exitMove`, `stapledLinkAct_exitMove_comoving`). THE ACTION: for a
  class function `s` the action of `ℓ` at the moved field is the sum over the paths of
  `s (path⁻¹ * (v * (F (W ℓ)⁻¹ F⁻¹)))`; FROM `F (W ℓ) = (W ℓ) F` for the far transports of
  `ℓ`, the action of the moved field at `v (W ℓ)` is the action of the field at `v`.
* `CMV5` (`stapledLinkNorm_exitMove`, `stapledBlockKer_exitMove_comoving`,
  `stapledBlockKer_exitMove_comoving_of_central`, `stapledBlockKer_exitMove_comoving_of_comm`,
  `mul_update_one`, `update_one_central`, `stapledBlockKer_exitMove_comoving_single`). THE
  KERNEL IS UNCHANGED BY THE CO-MOVING MOVE: FROM `F (W ℓ) = (W ℓ) F` for the far transports
  of every coarse link, the stapled block kernel at the moved fine field and at the coarse
  field `V W` is the kernel at the two fields. For a coarse field `W` with central values this
  holds at every fine field; in a commutative group at every `W`, every fine field and every
  function `s`; for one coarse link and a central `g` the coarse field `V W` is `V` with that
  link multiplied by `g`.
* `CMV6` (`ymExpect4D_stapledBlockKer_comoved_of_central`,
  `ymExpect4D_stapledBlockKer_comoved_ratio_of_central`). THE RESPONSE OF THE INTEGRATED SLICE
  TO A CO-MOVED COARSE FIELD IS EXACT: for `W` with central values, Wilson's mean of the kernel
  at the coarse field `V W` is Wilson's mean of the kernel at `V` times
  `exp (A (exitMove hNf W U) − A U)`, `A` Wilson's action; the ratio of the two integrated
  slices is the fibre mean of that ratio of Wilson's weights.
* `CMV7` (`central_inv`, `stapled_integratedSlice_secondDifference_le_wilson_of_central`,
  `stapled_integratedSlice_secondDifference_le_wilson_of_comm`). THE SECOND DIFFERENCE WITH THE
  KERNEL GONE: for `W` with central values, the second difference of the free energy of the
  integrated slice between the coarse fields `V W`, `V W⁻¹` and `V` is at most the fibre mean
  of `2 A U − A (exitMove hNf W U) − A (exitMove hNf W⁻¹ U)`; in a commutative group at every
  `W` and every continuous `s`.

## How it meets the other roots

Root 936 holds that at the canonical fine field of a coarse field every one of the 192 stapled
paths of a coarse link is the coarse link: that is `CMV3` at the unit fine field. Here the
canonical fine field multiplies any fine field, and the path reads the conjugate by the far
transport. Root 997 holds, for a linear block map and the Gaussian kernel, that the kernel is
not in the joint derivative along a lift; roots 995 and 998 hold the lift law and the second
difference on the lattice's own measure for every move that preserves the Haar measure, with
the kernel inside the right side. This is the lift on the lattice for a whole coarse field: a
move that preserves the measure (`CMV0`) and under which the stapled kernel is exactly
unchanged where the transports of the far cells commute with the turns (`CMV5`), so that the
kernel leaves the right side of root 998 (`CMV7`) and the response is an exact fibre mean
(`CMV6`). In a general group the kernel reads the conjugates `F (W ℓ) F⁻¹` (`CMV4`): the whole
defect of the move is in the transports of the far cells, which run along links inside a
cell; root 1000 bounds those by the squares of the intra-block links. Part (d1) of the rung
tool (Task B1 of the plan of the seven statements) asks, first, a lift of the coarse modes
under which the kernel is unchanged up to a defect: this is that statement, with the defect in
closed form. The count read from root 961 stays seven.

## Its strength

Identities under one move of the fine field, and one inequality from root 998. In a general
group the law of `CMV4` holds at every coarse field `W` and carries the conjugates in closed
form. `CMV5` takes the commuting of the far transports with `W` as a hypothesis on the fine
field; `CMV6` and `CMV7` hold for `W` with central values in every group and for every `W` in
a commutative group. The right sides of `CMV6` and `CMV7` are fibre means of Wilson's action
along the move, read as they are.

## The domain of the theorems

Every group for `CMV0`, `CMV2`, `CMV3`; every class function `s` (`s (x y) = s (y x)`) for
`CMV4` and `CMV5`; every doubled four-dimensional torus; every coarse field `W`, every fine
and coarse field; `CMV5` to `CMV7` for every compact second countable Hausdorff group with its
Haar probability, `CMV6` and `CMV7` at every coupling, every sharpness and every continuous
class function.
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

open private condStepSite_blockSite4D_false_lbrc shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open private canonicalFineField_blockSite4D_apply
  from Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

noncomputable section

/-! ## Section 0 (`CMV0`). The move -/

/-- **`CMV0` (`exitLink`).** The exit link of the wire `η` of a coarse link `ℓ`: the second of
    the two fine links of the wire, which leaves the block of `ℓ.1` in the direction `ℓ.2`. -/
def exitLink {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool) : Link4D Nf :=
  (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)

/-- **`CMV0` (`exitLink_eq_blockSite`).** The exit link of the wire `η` starts at the site of
    the block whose offset is `η` with the direction of the link set to `true`. -/
theorem exitLink_eq_blockSite {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) {η : Fin 4 → Bool}
    (hη : η ∈ faceOffsets4D ℓ.2) :
    exitLink (Nf := Nf) ℓ η =
      (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true), ℓ.2) := by
  have h : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  unfold exitLink
  rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 h]

/-- **`CMV0` (`exitMove`).** THE CO-MOVING MOVE BY A COARSE FIELD `W`: the right move of the
    fine configuration by the canonical fine field of `W`. The exit links of every coarse link
    `ℓ` are multiplied on the right by `W ℓ`; every fine link inside a block is kept. -/
def exitMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) : Link4D Nf → G :=
  configRightMul (canonicalFineField hNf W) U

/-- **`CMV0` (`exitMove_apply`).** The move at one fine link. -/
theorem exitMove_apply {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (e : Link4D Nf) :
    exitMove hNf W U e = U e * canonicalFineField hNf W e :=
  rfl

/-- **`CMV0` (`exitMove_intra`).** A fine link that starts at an offset `false` in its own
    direction (a link inside a block) is kept by the move. -/
theorem exitMove_intra {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) :
    exitMove hNf W U (blockSite4D (Nf := Nf) z ζ, ν) = U (blockSite4D (Nf := Nf) z ζ, ν) := by
  have h := canonicalFineField_blockSite4D_apply hNf W z ζ ν
  rw [hζ] at h
  rw [exitMove_apply, h]
  exact mul_one _

/-- **`CMV0` (`exitMove_exitLink`).** At an exit link of the coarse link `ℓ` the move
    multiplies on the right by `W ℓ`. -/
theorem exitMove_exitLink {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    exitMove hNf W U (exitLink (Nf := Nf) ℓ η) = U (exitLink (Nf := Nf) ℓ η) * W ℓ := by
  have h := canonicalFineField_blockSite4D_apply hNf W ℓ.1 (Function.update η ℓ.2 true) ℓ.2
  rw [Function.update_self] at h
  rw [exitMove_apply, exitLink_eq_blockSite ℓ hη]
  exact congrArg
    (fun x : G ↦ U (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true), ℓ.2) * x) h

/-- **`CMV0` (`continuous_exitMove`).** The move is continuous in the configuration. -/
theorem continuous_exitMove {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) :
    Continuous (exitMove hNf W : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_configRightMul (canonicalFineField hNf W)

/-- **`CMV0` (`measurePreserving_exitMove_linkHaar4D`).** THE MOVE PRESERVES THE HAAR MEASURE
    OF THE FINE LINKS. -/
theorem measurePreserving_exitMove_linkHaar4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) :
    MeasurePreserving (exitMove hNf W) (linkHaar4D G Nf) (linkHaar4D G Nf) :=
  measurePreserving_configRightMul_linkHaar4D (canonicalFineField hNf W)

/-! ## Section 2 (`CMV2`). The transports and the wires under the move -/

/-- **`CMV2` (`condStepHol_exitMove_blockSite`).** One step of a transport that starts at an
    offset `false` in its direction does not read the move. -/
theorem condStepHol_exitMove_blockSite {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Link4D Nc → G) (U : Link4D Nf → G) (z : Site4D Nc) (ζ : Fin 4 → Bool) (ν : Fin 4)
    (b : Bool) (hb : b = true → ζ ν = false) :
    condStepHol (exitMove hNf W U) (blockSite4D (Nf := Nf) z ζ) ν b =
      condStepHol U (blockSite4D (Nf := Nf) z ζ) ν b := by
  cases b
  · rfl
  · change exitMove hNf W U (blockSite4D (Nf := Nf) z ζ, ν) =
      U (blockSite4D (Nf := Nf) z ζ, ν)
    exact exitMove_intra hNf W U z (hb rfl)

/-- **`CMV2` (`fwdTransPath_exitMove`).** NO TRANSPORT READS THE MOVE: the transport of a cell
    from its doubled site to an offset, along any order, is the same at the moved field. -/
theorem fwdTransPath_exitMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Link4D Nc → G) (U : Link4D Nf → G) (z : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (exitMove hNf W U) (dblSite4D (Nf := Nf) z) η σ =
      fwdTransPath U (dblSite4D (Nf := Nf) z) η σ := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have hz1 : ζ1 (σ 1) = false := Function.update_of_ne hne10 _ _
  have hz2 : ζ2 (σ 2) = false := by
    dsimp only [ζ2, ζ1, ζ0]
    rw [Function.update_of_ne hne21, Function.update_of_ne hne20]
  have hz3 : ζ3 (σ 3) = false := by
    dsimp only [ζ3, ζ2, ζ1, ζ0]
    rw [Function.update_of_ne hne32, Function.update_of_ne hne31,
      Function.update_of_ne hne30]
  have hy0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z ζ0 :=
    (blockSite4D_zeroParity z).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) z ζ0) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) z ζ1 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 0)) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) z ζ1) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) z ζ2 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 1)) (fun _ ↦ hz1)
  have hs2 : condStepSite (blockSite4D (Nf := Nf) z ζ2) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) z ζ3 :=
    condStepSite_blockSite4D_false_lbrc z (η (σ 2)) (fun _ ↦ hz2)
  have e0 := condStepHol_exitMove_blockSite hNf W U z ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
  have e1 := condStepHol_exitMove_blockSite hNf W U z ζ1 (σ 1) (η (σ 1)) (fun _ ↦ hz1)
  have e2 := condStepHol_exitMove_blockSite hNf W U z ζ2 (σ 2) (η (σ 2)) (fun _ ↦ hz2)
  have e3 := condStepHol_exitMove_blockSite hNf W U z ζ3 (σ 3) (η (σ 3)) (fun _ ↦ hz3)
  simp only [fwdTransPath]
  rw [hy0, hs0, hs1, hs2, e0, e1, e2, e3]

/-- **`CMV2` (`longTwoStep_exitMove`).** The two links of a wire of the coarse link `ℓ` gain
    the factor `W ℓ` on the right. -/
theorem longTwoStep_exitMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool}
    (hη : η ∈ faceOffsets4D ℓ.2) :
    longTwoStep (exitMove hNf W U) (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
      longTwoStep U (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 * W ℓ := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have h1 : exitMove hNf W U (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) =
      U (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) := exitMove_intra hNf W U ℓ.1 hημ
  have h2 : exitMove hNf W U (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) =
      U (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) * W ℓ :=
    exitMove_exitLink hNf W U ℓ hη
  unfold longTwoStep
  rw [h1, h2, mul_assoc]

/-! ## Section 3 (`CMV3`). The stapled path under the move -/

/-- **`CMV3` (`stapledPathHolonomy_exitMove`).** THE STAPLED PATH UNDER THE MOVE: the path of
    the coarse link `ℓ` is multiplied on the right by `F (W ℓ) F⁻¹`, `F` the transport of the
    far cell along the order of the path. -/
theorem stapledPathHolonomy_exitMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool}
    (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (exitMove hNf W U) ℓ η σ =
      stapledPathHolonomy U ℓ η σ *
        (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * W ℓ *
          (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹) := by
  unfold stapledPathHolonomy
  rw [fwdTransPath_exitMove hNf W U ℓ.1 η σ,
    fwdTransPath_exitMove hNf W U (shiftSite4D ℓ.1 ℓ.2) η σ,
    longTwoStep_exitMove hNf W U ℓ hη]
  group

/-! ## Section 4 (`CMV4`). The stapled link action under the move -/

/-- **`CMV4` (`stapledLinkAct_exitMove`).** THE ACTION AT THE MOVED FIELD: for a class function
    `s` it is the sum over the paths of `s` at the inverse path times the coarse link times the
    conjugate `F (W ℓ)⁻¹ F⁻¹` of the far transport of the path. -/
theorem stapledLinkAct_exitMove {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (exitMove hNf W U) ℓ v =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ *
          (v * (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * (W ℓ)⁻¹ *
            (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹))) := by
  have key : ∀ H F g : G,
      s ((H * (F * g * F⁻¹))⁻¹ * v) = s (H⁻¹ * (v * (F * g⁻¹ * F⁻¹))) := by
    intro H F g
    have e : (H * (F * g * F⁻¹))⁻¹ * v = (F * g⁻¹ * F⁻¹) * (H⁻¹ * v) := by group
    rw [e, hs (F * g⁻¹ * F⁻¹) (H⁻¹ * v), mul_assoc H⁻¹ v (F * g⁻¹ * F⁻¹)]
  rw [stapledLinkAct_def]
  refine congrArg ((a / 192) * ·) ?_
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_exitMove hNf W U ℓ hη σ]
  exact key _ _ _

/-- **`CMV4` (`stapledLinkAct_exitMove_comoving`).** THE ACTION UNDER THE CO-MOVING MOVE: FROM
    `F (W ℓ) = (W ℓ) F` for the far transports of the paths of `ℓ`, the action of the moved
    field at the coarse link `v (W ℓ)` is the action of the field at `v`. -/
theorem stapledLinkAct_exitMove_comoving {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G)
    (hF : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * W ℓ =
        W ℓ * fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ) :
    stapledLinkAct s a (exitMove hNf W U) ℓ (v * W ℓ) = stapledLinkAct s a U ℓ v := by
  have key : ∀ F g : G, F * g = g * F → v * g * (F * g⁻¹ * F⁻¹) = v := by
    intro F g hFg
    have hc : F * g⁻¹ * F⁻¹ = g⁻¹ := by
      calc F * g⁻¹ * F⁻¹ = g⁻¹ * (g * F) * g⁻¹ * F⁻¹ := by group
        _ = g⁻¹ * (F * g) * g⁻¹ * F⁻¹ := by rw [hFg]
        _ = g⁻¹ := by group
    rw [hc]
    group
  rw [stapledLinkAct_exitMove hNf hs a W U ℓ (v * W ℓ), stapledLinkAct_def]
  refine congrArg ((a / 192) * ·) ?_
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [key _ _ (hF η hη σ)]

/-! ## Section 5 (`CMV5`). The normaliser and the block kernel under the co-moving move -/

/-- **`CMV5` (`stapledLinkNorm_exitMove`).** FROM `F (W ℓ) = (W ℓ) F` for the far transports of
    `ℓ`, the normaliser of `ℓ` is unchanged by the move (the Haar measure of the coarse link is
    invariant under the right translation by `W ℓ`). -/
theorem stapledLinkNorm_exitMove (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (hF : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * W ℓ =
        W ℓ * fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ) :
    stapledLinkNorm G s a (exitMove hNf W U) ℓ = stapledLinkNorm G s a U ℓ := by
  have h1 := integral_mul_right_eq_self (μ := probHaar G)
    (fun v : G ↦ Real.exp (stapledLinkAct s a (exitMove hNf W U) ℓ v)) (W ℓ)
  have h2 : (fun v : G ↦ Real.exp (stapledLinkAct s a (exitMove hNf W U) ℓ (v * W ℓ))) =
      fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) :=
    funext fun v ↦ congrArg Real.exp
      (stapledLinkAct_exitMove_comoving hNf hs a W U ℓ v hF)
  calc stapledLinkNorm G s a (exitMove hNf W U) ℓ
      = ∫ v : G, Real.exp (stapledLinkAct s a (exitMove hNf W U) ℓ (v * W ℓ)) ∂(probHaar G) :=
        h1.symm
    _ = stapledLinkNorm G s a U ℓ :=
        congrArg (fun f : G → ℝ ↦ ∫ v : G, f v ∂(probHaar G)) h2

/-- **`CMV5` (`stapledBlockKer_exitMove_comoving`).** THE KERNEL IS UNCHANGED BY THE CO-MOVING
    MOVE: FROM `F (W ℓ) = (W ℓ) F` for the far transports of the paths of every coarse link
    `ℓ`, the stapled block kernel at the moved fine field and at the coarse field `V W` is the
    kernel at the two fields. -/
theorem stapledBlockKer_exitMove_comoving (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (V : Link4D Nc → G)
    (hF : ∀ ℓ : Link4D Nc, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ * W ℓ =
        W ℓ * fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ) :
    stapledBlockKer G s a (exitMove hNf W U) (V * W) = stapledBlockKer G s a U V := by
  unfold stapledBlockKer
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  change stapledLinkKer G s a (exitMove hNf W U) ℓ (V ℓ * W ℓ) = stapledLinkKer G s a U ℓ (V ℓ)
  unfold stapledLinkKer
  rw [stapledLinkAct_exitMove_comoving hNf hs a W U ℓ (V ℓ) (hF ℓ),
    stapledLinkNorm_exitMove G hNf hs a W U ℓ (hF ℓ)]

/-- **`CMV5` (`stapledBlockKer_exitMove_comoving_of_central`).** FOR A COARSE FIELD WITH
    CENTRAL VALUES THE CO-MOVING MOVE LEAVES THE KERNEL UNCHANGED AT EVERY FINE FIELD. -/
theorem stapledBlockKer_exitMove_comoving_of_central (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) {W : Link4D Nc → G}
    (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x) (U : Link4D Nf → G)
    (V : Link4D Nc → G) :
    stapledBlockKer G s a (exitMove hNf W U) (V * W) = stapledBlockKer G s a U V :=
  stapledBlockKer_exitMove_comoving G hNf hs a W U V (fun ℓ _ _ _ ↦ hW ℓ _)

/-- **`CMV5` (`stapledBlockKer_exitMove_comoving_of_comm`).** IN A COMMUTATIVE GROUP THE
    CO-MOVING MOVE LEAVES THE KERNEL UNCHANGED AT EVERY FIELD, for every coarse field `W` and
    every function `s`. -/
theorem stapledBlockKer_exitMove_comoving_of_comm (G : Type*) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a : ℝ) (W : Link4D Nc → G) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (exitMove hNf W U) (V * W) = stapledBlockKer G s a U V :=
  stapledBlockKer_exitMove_comoving_of_central G hNf (fun x y ↦ by rw [mul_comm]) a
    (fun ℓ x ↦ mul_comm x (W ℓ)) U V

/-- **`CMV5` (`mul_update_one`).** The coarse field `V W` for the coarse field `W` that is `g`
    at one coarse link and the unit elsewhere: `V` with that link multiplied on the right by
    `g`. -/
theorem mul_update_one {G : Type*} [Group G] {Nc : Fin 4 → ℕ} (V : Link4D Nc → G)
    (ℓ₀ : Link4D Nc) (g : G) :
    V * Function.update (fun _ ↦ (1 : G)) ℓ₀ g = Function.update V ℓ₀ (V ℓ₀ * g) := by
  funext ℓ
  by_cases h : ℓ = ℓ₀
  · subst h
    simp only [Pi.mul_apply, Function.update_self]
  · simp only [Pi.mul_apply, Function.update_of_ne h, mul_one]

/-- **`CMV5` (`update_one_central`).** The coarse field that is a central `g` at one coarse
    link and the unit elsewhere has central values. -/
theorem update_one_central {G : Type*} [Group G] {Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) {g : G}
    (hg : ∀ x : G, x * g = g * x) (ℓ : Link4D Nc) (x : G) :
    x * Function.update (fun _ ↦ (1 : G)) ℓ₀ g ℓ =
      Function.update (fun _ ↦ (1 : G)) ℓ₀ g ℓ * x := by
  by_cases h : ℓ = ℓ₀
  · subst h
    simp only [Function.update_self]
    exact hg x
  · simp only [Function.update_of_ne h, mul_one, one_mul]

/-- **`CMV5` (`stapledBlockKer_exitMove_comoving_single`).** ONE COARSE LINK AND A CENTRAL `g`:
    the kernel at the fine field with the exit links of `ℓ₀` multiplied by `g` and at the
    coarse field with `ℓ₀` multiplied by `g` is the kernel at the two fields. -/
theorem stapledBlockKer_exitMove_comoving_single (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (ℓ₀ : Link4D Nc) {g : G}
    (hg : ∀ x : G, x * g = g * x) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (exitMove hNf (Function.update (fun _ ↦ (1 : G)) ℓ₀ g) U)
        (Function.update V ℓ₀ (V ℓ₀ * g)) =
      stapledBlockKer G s a U V := by
  rw [← mul_update_one V ℓ₀ g]
  exact stapledBlockKer_exitMove_comoving_of_central G hNf hs a (update_one_central ℓ₀ hg) U V

/-! ## Section 6 (`CMV6`). The exact response of the integrated slice -/

/-- **`CMV6` (`ymExpect4D_stapledBlockKer_comoved_of_central`).** THE INTEGRATED SLICE AT THE
    CO-MOVED COARSE FIELD: for `W` with central values, Wilson's mean of the kernel at the
    coarse field `V W` is Wilson's mean of the kernel at `V` times
    `exp (A (exitMove hNf W U) − A U)`, `A` Wilson's action. -/
theorem ymExpect4D_stapledBlockKer_comoved_of_central (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) (a β : ℝ)
    {W : Link4D Nc → G} (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x)
    (V : Link4D Nc → G) :
    ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W)) =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Real.exp (wilsonAction4D s β (exitMove hNf W U) - wilsonAction4D s β U)) := by
  have hcont : Continuous fun U : Link4D Nf → G ↦ wilsonBoltzmann4D s β U *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W) :=
    (continuous_wilsonBoltzmann4D G hs β).mul
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)
  have hpt : ∀ U : Link4D Nf → G,
      wilsonBoltzmann4D s β (exitMove hNf W U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (exitMove hNf W U) (V * W) =
        wilsonBoltzmann4D s β U *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
            Real.exp (wilsonAction4D s β (exitMove hNf W U) - wilsonAction4D s β U)) := by
    intro U
    have he : Real.exp (wilsonAction4D s β (exitMove hNf W U)) =
        Real.exp (wilsonAction4D s β U) *
          Real.exp (wilsonAction4D s β (exitMove hNf W U) - wilsonAction4D s β U) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [stapledBlockKer_exitMove_comoving_of_central G hNf hcl a hW U V]
    unfold wilsonBoltzmann4D
    rw [he]
    ring
  have hL : (∫ U : Link4D Nf → G, wilsonBoltzmann4D s β U *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W) ∂(linkHaar4D G Nf)) =
      ∫ U : Link4D Nf → G, wilsonBoltzmann4D s β U *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Real.exp (wilsonAction4D s β (exitMove hNf W U) - wilsonAction4D s β U))
        ∂(linkHaar4D G Nf) := by
    rw [← integral_comp_of_measurePreserving
      (measurePreserving_exitMove_linkHaar4D G hNf W) hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact hpt U
  unfold ymExpect4D
  exact congrArg (fun x : ℝ ↦ x / wilsonPartition4D G s β Nf) hL

/-- **`CMV6` (`ymExpect4D_stapledBlockKer_comoved_ratio_of_central`).** THE RESPONSE OF THE
    INTEGRATED SLICE TO A CO-MOVED COARSE FIELD IS EXACT: for `W` with central values, the
    ratio of the integrated slices at the coarse fields `V W` and `V` is the fibre mean of the
    ratio `exp (A (exitMove hNf W U) − A U)` of Wilson's weights. -/
theorem ymExpect4D_stapledBlockKer_comoved_ratio_of_central (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) (a β : ℝ)
    {W : Link4D Nc → G} (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x)
    (V : Link4D Nc → G) :
    ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W)) /
        ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ Real.exp (wilsonAction4D s β (exitMove hNf W U) - wilsonAction4D s β U)) := by
  rw [ymExpect4D_stapledBlockKer_comoved_of_central G hNf hs hcl a β hW V]
  rfl

/-! ## Section 7 (`CMV7`). The second difference with the kernel gone -/

/-- **`CMV7` (`central_inv`).** The inverse of a central element is central. -/
theorem central_inv {G : Type*} [Group G] {g : G} (hg : ∀ x : G, x * g = g * x) (x : G) :
    x * g⁻¹ = g⁻¹ * x := by
  calc x * g⁻¹ = g⁻¹ * (g * x) * g⁻¹ := by group
    _ = g⁻¹ * (x * g) * g⁻¹ := by rw [hg x]
    _ = g⁻¹ * x := by group

/-- **`CMV7` (`stapled_integratedSlice_secondDifference_le_wilson_of_central`).** THE SECOND
    DIFFERENCE WITH THE KERNEL GONE: for a coarse field `W` with central values, the second
    difference of the free energy of the integrated slice between the coarse fields `V W`,
    `V W⁻¹` and `V` is at most the fibre mean of
    `2 A U − A (exitMove hNf W U) − A (exitMove hNf W⁻¹ U)`, `A` Wilson's action. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_of_central (G : Type*) [Group G]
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
        (fun U ↦ 2 * wilsonAction4D s β U - wilsonAction4D s β (exitMove hNf W U) -
          wilsonAction4D s β (exitMove hNf W⁻¹ U)) := by
  have hWi : ∀ (ℓ : Link4D Nc) (x : G), x * W⁻¹ ℓ = W⁻¹ ℓ * x :=
    fun ℓ x ↦ central_inv (hW ℓ) x
  have hc : ∀ Y : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Y
  have hp : ∀ (Y : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y U ↦ stapledBlockKer_pos G hs a U Y
  have hw : ∀ Y : Link4D Nf → G, wilsonBoltzmann4D s β Y ≠ 0 :=
    fun Y ↦ (wilsonBoltzmann4D_pos s β Y).ne'
  have hlog : ∀ Y : Link4D Nf → G,
      Real.log (wilsonBoltzmann4D s β Y) = wilsonAction4D s β Y := fun Y ↦ by
    unfold wilsonBoltzmann4D
    exact Real.log_exp _
  have kp : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (exitMove hNf W U) (V * W) =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_exitMove_comoving_of_central G hNf hcl a hW U V
  have km : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (exitMove hNf W⁻¹ U) (V * W⁻¹) =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_exitMove_comoving_of_central G hNf hcl a hWi U V
  have h := neg_log_ymExpect4D_secondDifference_le_of_lift hs β
    (hc (V * W)) (hc (V * W⁻¹)) (hc V) (hp (V * W)) (hp (V * W⁻¹)) (hp V)
    (Tp := exitMove hNf W) (Tm := exitMove hNf W⁻¹)
    (continuous_exitMove hNf W) (continuous_exitMove hNf W⁻¹)
    (measurePreserving_exitMove_linkHaar4D G hNf W)
    (measurePreserving_exitMove_linkHaar4D G hNf W⁻¹)
  have hpt : ∀ U : Link4D Nf → G,
      -Real.log (wilsonBoltzmann4D s β (exitMove hNf W U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (exitMove hNf W U) (V * W)) +
        -Real.log (wilsonBoltzmann4D s β (exitMove hNf W⁻¹ U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (exitMove hNf W⁻¹ U) (V * W⁻¹)) -
          2 * -Real.log (wilsonBoltzmann4D s β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
        2 * wilsonAction4D s β U - wilsonAction4D s β (exitMove hNf W U) -
          wilsonAction4D s β (exitMove hNf W⁻¹ U) := by
    intro U
    have hK := (hp V U).ne'
    rw [kp U, km U, Real.log_mul (hw (exitMove hNf W U)) hK,
      Real.log_mul (hw (exitMove hNf W⁻¹ U)) hK, Real.log_mul (hw U) hK,
      hlog (exitMove hNf W U), hlog (exitMove hNf W⁻¹ U), hlog U]
    ring
  exact h.trans_eq (congrArg
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
    (funext hpt))

/-- **`CMV7` (`stapled_integratedSlice_secondDifference_le_wilson_of_comm`).** IN A COMMUTATIVE
    GROUP THE SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD IS AT MOST THE
    FIBRE MEAN OF THE SECOND DIFFERENCE OF WILSON'S ACTION UNDER THE CO-MOVING MOVE, at every
    coarse field `W`, every coupling, every sharpness and every continuous `s`. -/
theorem stapled_integratedSlice_secondDifference_le_wilson_of_comm (G : Type*) [CommGroup G]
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
        (fun U ↦ 2 * wilsonAction4D s β U - wilsonAction4D s β (exitMove hNf W U) -
          wilsonAction4D s β (exitMove hNf W⁻¹ U)) :=
  stapled_integratedSlice_secondDifference_le_wilson_of_central G hNf hs
    (fun x y ↦ by rw [mul_comm]) a β (fun ℓ x ↦ mul_comm x (W ℓ)) V

end

end Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
