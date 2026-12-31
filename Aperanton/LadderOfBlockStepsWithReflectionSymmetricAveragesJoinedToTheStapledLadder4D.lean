/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
import Aperanton.CovarianceOfTheStapledBlockKernelUnderThePermutationsOfTheAxes4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D

/-!
# The ladder of block steps with reflection-symmetric averages, joined to the stapled ladder

Namespace
`Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D`.

## What it binds

`stepPot`, `avgStepFree`, `CarriesChange`, `carriesChange_step`, `carriedFlux`, `stapledMean`,
`betweenAverages`, `QuatFrame`, `QuatHom` (root 2792): a block step with any smooth average and the
change it carries; `stapledPathHolonomy`, `coarseGaugeOf`, `fineLiftGauge` (root 469) and
`stapledPathHolonomy_push` (root 2534): the stapled paths under the gauge changes and under the
permutations of the axes; `SignedPerm4`, `actConf`: the 384 signed permutations of the axes on the
fields of a box; `wilsonFieldPotential` (root 2702): Wilson's action on matrix fields;
`towerLevelWeight` (root 845): the weight of a level of the tower; `GaugeFun` (root 2688).

## What it proves

1. MOVES OF THE LINKS (`LinkMove`). A move takes every link of a box to a link, read forwards or
   backwards, with an element of the group on each side. The moves compose and keep the Haar
   measure (`LinkMove.measurePreserving_act`). THE RULE (`moveInvariant_stepPot`): when the block
   average carries a fine move to a coarse one (`CarriesMove`) and the fine potential is left alone
   by the fine move, the potential after the step is left alone by the coarse one.
2. THE MOVES OF A BOX: the shifts, the gauge changes, the reflections about the planes of the sites,
   the permutations and the signed permutations of the axes. The stapled average carries the shift
   by `2 v` to the shift by `v`, a gauge change to its values at the doubled sites and every
   permutation of the axes to itself (`carriesMove_stapledMean_shift`, `_gauge`, `_perm`).
3. THE MEAN OVER THE REFLECTIONS (`symMean`): the mean over the 16 sets of axes of the stapled
   average of the field reflected in the axes of the set, reflected back. It carries the same moves
   and every reflection to itself (`carriesMove_symMean_flip`). `mixMean a t` is `1 - t` times the
   mean over the reflections plus `t` times the stapled average, a smooth family of averages with
   values in the frame.
4. LADDERS READ FROM THE COARSE END (`climbPot`, `climbMove`, `climbFlux`), for any averages: every
   level is smooth, is left alone by the moves that the averages carry (`climbPot_invariant`), and
   when the averages move with a parameter the levels move by the divergence of one field
   (`climb_carriesChange`).
5. THE FAMILY OF LADDERS (`mixPot`, `mixPath`, `mixFlux`) with Wilson's action at the finest level,
   at every share `t`, depth and level: unchanged by the shifts and the gauge changes over every
   box, over a box with equal sides by the permutations of the axes, and at `t = 0` by the 384
   signed permutations (`mixPot_signed`). At `t = 1` the ladder is the tower
   (`towerLevelWeight_eq_exp_neg_mixPot`), and the two ladders differ at every level by the integral
   over the share of the divergence of one smooth field (`mixPot_sub_eq_integral`).
6. SU(2) (`su2_tower_joined_to_symmetric_ladder`), and the same on the cubic torus of a level in the
   letters of the kernels at the unit field (`JoinedOnCube`, `su2_mixPath_joinedOnCube`,
   `su2_towerLevelWeight_onCube`).

## The proof

One step: in the integral over the fine field the change of the variables by the fine move keeps the
Haar measure and the fine potential; the block average of the moved field is the moved block
average, and the pairing of a link with its average and the normaliser of the link do not see a
reversal of both or a product of both with group elements. The mean over the reflections: a
reflection permutes the 16 sets of axes. The rest is one induction over the levels from the finest
one and root 2792.

## The row

Root 2792 joins two ladders with one first potential; root 2534 has the permutations of the axes for
the kernel of the stapled step; a reflection takes the corner of a block that the stapled average
reads to another corner, and the mean over the 16 reflections reads all of them.

## The constants at the values the hypotheses force

The statements are identities: they carry no constant.

## The controls

At the unit field both averages are `a` times the unit, for every share. With zero steps above the
level the family is Wilson's action at every share and its field is zero. The forged claim states
the invariance under the reflections at the share one, that of the stapled ladder.

## The field it works towards

The second invariant `margAniso` (root 2782) of the quadratic form of a level at the unit field, of
the member `form` of `LevelBounds` (root 2727): it is zero for a form that every reflection leaves
alone, and the integral over the share compares the stapled ladder with one of that kind. Through
`su2_chartModulusOfLevelWeights` (root 2727) for the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371),
the second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`LinkMove`; `LinkMove.act`; `LinkMove.comp`; `LinkMove.act_comp`; `LinkMove.turn`;
`LinkMove.turn_group`; `LinkMove.turn_comp`; `LinkMove.turn_sum_smul`; `LinkMove.turn_between`;
`linkEquiv`; `linkEquiv_apply`; `measurePreserving_linkEquiv`; `LinkMove.actEquiv`;
`LinkMove.actEquiv_apply`; `LinkMove.measurePreserving_act`; `lpair_turn`; `linkMass_turn`;
`linkLog_turn`; `sum_linkLog_turn`; `CarriesMove`; `MoveInvariant`; `CarriesMove.turned`;
`CarriesMove.sum_smul`; `CarriesMove.between`; `moveInvariant_stepPot`; `shiftMove`;
`shiftMove_act`; `shiftMove_act_eq`; `gaugeMove`; `gaugeMove_act`; `signedMove`; `signedMove_act`;
`signedMove_comp`; `signedMove_congr`; `flipSite`; `flipSite_flipSite`; `flipSite_sub`;
`flipSite_shift`; `backSite_sub`; `shiftSite4D_sub`; `flipLink`; `pullLink_signElem`; `flipMove`;
`flip_comp_shift`; `flip_comp_gauge`; `flip_comp_flip`; `permMove`; `flip_comp_perm`;
`signedMove_eq`; `flipField`; `turn_flipMove`; `dblSite4D_flipSite`; `stapledMean_group`;
`condStepSite_sub`; `fwdTransPath_shiftMove`; `stapledPathHolonomy_shiftMove`;
`carriesMove_stapledMean_shift`; `carriesMove_stapledMean_gauge`; `mem_pathTerms`;
`stapledMean_push`; `carriesMove_stapledMean_perm`; `flipMean`; `symMean`; `mixMean`;
`mixMean_zero`; `mixMean_one`; `flipMean_eq_turn`; `carriesMove_symMean`;
`carriesMove_symMean_shift`; `carriesMove_symMean_gauge`; `carriesMove_symMean_perm`;
`flipShuffle`; `carriesMove_symMean_flip`; `carriesMove_mixMean_shift`;
`carriesMove_mixMean_gauge`; `carriesMove_mixMean_perm`; `contDiff_flipField`; `flipField_mem`;
`frameMap_symMean`; `frameAverage_mixMean`; `climbPot`; `climbMove`; `climbFlux`; `climbMove_eq`;
`climbPot_invariant`; `contDiff_stepPot`; `contDiff_climbPot`; `climb_carriesChange`;
`climbPot_sub_eq_integral`; `MoveInvariant.comp`; `wilson_shift`; `wilson_gauge`; `wilson_signed`;
`mixPot`; `mixPath`; `mixFlux`; `mixPath_succ`; `mixFlux_succ`; `mixPath_eq`; `mixPot_shift`;
`mixPot_gauge`; `mixPot_perm`; `mixPot_flip`; `mixPot_signed`; `mixPath_moves`; `contDiff_mixPot`;
`towerLevelWeight_eq_exp_neg_mixPot`; `mixPot_sub_eq_integral`; `mixPath_spec`;
`tower_joined_to_symmetric_ladder`; `su2_trace_comm`; `su2_trace_star`;
`su2_tower_joined_to_symmetric_ladder`; `hom_inv_exp`; `gaugeFun_of_moves`; `permMove_cube`;
`shift_of_moves`; `perm_of_moves`; `signed_of_moves`; `castLink`; `onBox`; `fluxOnBox`;
`JoinedOnCube`; `joinedOnCube_of_moves`; `su2_mixPath_joinedOnCube`;
`su2_towerLevelWeight_onCube`.

## The domain of the statements

Sections 1 to 8: every finite-dimensional normed algebra with an involution, every compact group
with a homomorphism into it that turns inverses into adjoints and a real functional that is a trace
and does not see the involution; for the smoothness, the tower and the joining field a frame of
quaternions. The permutations of the axes over boxes with equal sides, the rest over every box
`Nc`; every depth, every coupling, every sequence of sharpnesses. Sections 9 and 10: SU(2).
-/

set_option autoImplicit false

namespace Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D (dblSite4D_add_even)
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.StapledBlockKernelUnderThePermutationsOfTheAxes4D
  (pushSite stapledPathHolonomy_push)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (towerLevelWeight towerLevelWeight_top towerLevelWeight_step)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (potMean potFree)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (paramFree paramMean contDiff_paramFree)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (fieldWordVal wilsonFieldPotential contDiff_wilsonFieldPotential wilsonFieldPotential_group)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
open Aperanton.ABlockStepOfSU2CarriesAChangeOfTheFineFieldToAChangeOfTheCoarseField4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (gaugeExp GaugeInvariantOn brk)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (carrierSet)

noncomputable section

/-! ## Section 1. The moves of the links -/

section Moves

variable {K G M : Type*}

/-- **A move of the fields of links**: the link `ℓ` takes the value of the link `link ℓ`, read
    backwards where `back ℓ` is true, between the elements `left ℓ` and `right ℓ` of the group.
    Shifts, gauge changes, permutations of the axes and reflections are moves. -/
@[ext]
structure LinkMove (K G : Type*) where
  link : K ≃ K
  back : K → Bool
  left : K → G
  right : K → G

variable [Group G]

/-- The move on the fields of the group. -/
def LinkMove.act (m : LinkMove K G) (U : K → G) (ℓ : K) : G :=
  m.left ℓ * (bif m.back ℓ then (U (m.link ℓ))⁻¹ else U (m.link ℓ)) * m.right ℓ

/-- One move after another: first `n`, then `m`. -/
def LinkMove.comp (m n : LinkMove K G) : LinkMove K G where
  link := m.link.trans n.link
  back ℓ := (m.back ℓ).xor (n.back (m.link ℓ))
  left ℓ := m.left ℓ * bif m.back ℓ then (n.right (m.link ℓ))⁻¹ else n.left (m.link ℓ)
  right ℓ := (bif m.back ℓ then (n.left (m.link ℓ))⁻¹ else n.right (m.link ℓ)) * m.right ℓ

theorem LinkMove.act_comp (m n : LinkMove K G) (U : K → G) :
    (m.comp n).act U = m.act (n.act U) := by
  funext ℓ
  unfold LinkMove.act LinkMove.comp
  dsimp only [Equiv.trans_apply]
  cases m.back ℓ <;> cases n.back (m.link ℓ) <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.cond_true,
      Bool.cond_false, _root_.mul_inv_rev, inv_inv, mul_assoc]

variable [NormedRing M] [StarRing M]

/-- The move on the matrix fields. -/
def LinkMove.turn (ρ : G →* M) (m : LinkMove K G) (X : K → M) (ℓ : K) : M :=
  ρ (m.left ℓ) * (bif m.back ℓ then star (X (m.link ℓ)) else X (m.link ℓ)) * ρ (m.right ℓ)

/-- At the fields of the group the two moves agree. -/
theorem LinkMove.turn_group {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (m : LinkMove K G)
    (U : K → G) : m.turn ρ (fun ℓ ↦ ρ (U ℓ)) = fun ℓ ↦ ρ (m.act U ℓ) := by
  funext ℓ
  unfold LinkMove.turn LinkMove.act
  cases m.back ℓ <;> simp only [Bool.cond_true, Bool.cond_false, map_mul, hρ]

theorem LinkMove.turn_comp {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (m n : LinkMove K G)
    (X : K → M) : (m.comp n).turn ρ X = m.turn ρ (n.turn ρ X) := by
  funext ℓ
  unfold LinkMove.turn LinkMove.comp
  dsimp only [Equiv.trans_apply]
  cases m.back ℓ <;> cases n.back (m.link ℓ) <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.cond_true,
      Bool.cond_false, map_mul, hρ, star_mul, star_star, mul_assoc]

variable [NormedAlgebra ℝ M] [StarModule ℝ M]

/-- The move on the matrix fields is linear. -/
theorem LinkMove.turn_sum_smul {ι : Type*} (ρ : G →* M) (m : LinkMove K G) (s : Finset ι)
    (w : ι → ℝ) (X : ι → K → M) :
    m.turn ρ (fun ℓ ↦ ∑ i ∈ s, w i • X i ℓ) = fun ℓ ↦ ∑ i ∈ s, w i • m.turn ρ (X i) ℓ := by
  funext ℓ
  unfold LinkMove.turn
  cases m.back ℓ <;>
    simp only [Bool.cond_true, Bool.cond_false, star_sum, star_smul, star_trivial, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem LinkMove.turn_between (ρ : G →* M) (m : LinkMove K G) (r t : ℝ) (X Y : K → M) :
    m.turn ρ (r • X + t • Y) = r • m.turn ρ X + t • m.turn ρ Y := by
  funext ℓ
  change ρ (m.left ℓ) * (bif m.back ℓ then star (r • X (m.link ℓ) + t • Y (m.link ℓ)) else
      r • X (m.link ℓ) + t • Y (m.link ℓ)) * ρ (m.right ℓ) =
    r • (ρ (m.left ℓ) * (bif m.back ℓ then star (X (m.link ℓ)) else X (m.link ℓ)) *
      ρ (m.right ℓ)) +
    t • (ρ (m.left ℓ) * (bif m.back ℓ then star (Y (m.link ℓ)) else Y (m.link ℓ)) *
      ρ (m.right ℓ))
  cases m.back ℓ <;>
    simp only [Bool.cond_true, Bool.cond_false, star_add, star_smul, star_trivial, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc]

end Moves

/-! ## Section 2. The Haar measure and the logarithm of the density of a link under a move -/

section Haar

variable {K : Type*} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The map `g ↦ l g r`, or `g ↦ l g⁻¹ r`, as a measurable equivalence. -/
def linkEquiv (s : Bool) (l r : G) : G ≃ᵐ G :=
  ((bif s then Homeomorph.inv G else Homeomorph.refl G).trans
    ((Homeomorph.mulLeft l).trans (Homeomorph.mulRight r))).toMeasurableEquiv

omit [CompactSpace G] in
theorem linkEquiv_apply (s : Bool) (l r g : G) :
    linkEquiv s l r g = l * (bif s then g⁻¹ else g) * r := by
  cases s <;> rfl

theorem measurePreserving_linkEquiv (s : Bool) (l r : G) :
    MeasurePreserving (linkEquiv s l r) (probHaar G) (probHaar G) := by
  cases s with
  | false => exact measurePreserving_bilateral_mul G l r
  | true =>
    have h1 : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
      ⟨continuous_inv.measurable, probHaar_inv G⟩
    exact (measurePreserving_bilateral_mul G l r).comp h1

/-- A move of the fields of the group as a measurable equivalence. -/
def LinkMove.actEquiv (m : LinkMove K G) : (K → G) ≃ᵐ (K → G) :=
  (MeasurableEquiv.piCongrLeft (fun _ : K ↦ G) m.link.symm).trans
    (MeasurableEquiv.piCongrRight fun ℓ ↦ linkEquiv (m.back ℓ) (m.left ℓ) (m.right ℓ))

omit [CompactSpace G] in
theorem LinkMove.actEquiv_apply (m : LinkMove K G) (U : K → G) : m.actEquiv U = m.act U := by
  funext ℓ
  change linkEquiv (m.back ℓ) (m.left ℓ) (m.right ℓ)
    (Equiv.piCongrLeft (fun _ : K ↦ G) m.link.symm U ℓ) = _
  have h1 := Equiv.piCongrLeft_apply_apply (fun _ : K ↦ G) m.link.symm U (m.link ℓ)
  rw [Equiv.symm_apply_apply] at h1
  rw [h1, linkEquiv_apply]
  rfl

/-- **A move keeps the product of the Haar measures.** -/
theorem LinkMove.measurePreserving_act [Fintype K] (m : LinkMove K G) :
    MeasurePreserving m.actEquiv (Measure.pi fun _ : K ↦ probHaar G)
      (Measure.pi fun _ : K ↦ probHaar G) :=
  (measurePreserving_pi (fun _ : K ↦ probHaar G) (fun _ : K ↦ probHaar G) fun ℓ ↦
    measurePreserving_linkEquiv (m.back ℓ) (m.left ℓ) (m.right ℓ)).comp
      (measurePreserving_piCongrLeft (fun _ : K ↦ probHaar G) m.link.symm)

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] {φ : M →L[ℝ] ℝ} {ρ : G →* M}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The pairing of two elements that are moved together does not change. -/
theorem lpair_turn (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (l r : G) (s : Bool) (b v : M) :
    lpair φ (ρ l * (bif s then star b else b) * ρ r) (ρ l * (bif s then star v else v) * ρ r) =
      lpair φ b v := by
  have h1 : ∀ x y : M, lpair φ (ρ l * x * ρ r) (ρ l * y * ρ r) = lpair φ x y := fun x y ↦ by
    unfold lpair
    have h3 : ρ l⁻¹ * ρ l = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h4 : ρ r * ρ r⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : star (ρ l * x * ρ r) * (ρ l * y * ρ r) = ρ r⁻¹ * (star x * y * ρ r) := by
      rw [star_mul, star_mul, ← hρ, ← hρ]
      calc ρ r⁻¹ * (star x * ρ l⁻¹) * (ρ l * y * ρ r) =
          ρ r⁻¹ * (star x * (ρ l⁻¹ * ρ l) * y * ρ r) := by simp only [mul_assoc]
        _ = _ := by rw [h3, mul_one]
    rw [h2, hφ, mul_assoc, h4, mul_one]
  cases s with
  | false => exact h1 b v
  | true =>
    refine (h1 (star b) (star v)).trans ?_
    unfold lpair
    rw [star_star, hφ, ← hs, star_mul, star_star]

/-- The normaliser of the density of a link does not change when its average is moved. -/
theorem linkMass_turn (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (l r : G) (s : Bool) (b : M) :
    linkMass φ ρ (ρ l * (bif s then star b else b) * ρ r) = linkMass φ ρ b := by
  unfold linkMass
  rw [← (measurePreserving_linkEquiv s l r).integral_comp' fun g ↦
    Real.exp (lpair φ (ρ l * (bif s then star b else b) * ρ r) (ρ g))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have h : ρ (linkEquiv s l r g) = ρ l * (bif s then star (ρ g) else ρ g) * ρ r := by
    rw [linkEquiv_apply]
    cases s <;> simp only [Bool.cond_true, Bool.cond_false, map_mul, hρ]
  rw [h, lpair_turn hφ hs hρ]

theorem linkLog_turn (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (l r : G) (s : Bool) (b v : M) :
    linkLog φ ρ (ρ l * (bif s then star b else b) * ρ r,
      ρ l * (bif s then star v else v) * ρ r) = linkLog φ ρ (b, v) := by
  unfold linkLog
  dsimp only
  rw [lpair_turn hφ hs hρ, linkMass_turn hφ hs hρ]

/-- **THE SUM OF THE LOGARITHMS OF THE DENSITIES OF THE LINKS DOES NOT CHANGE** when the averages
    and the variables are moved together. -/
theorem sum_linkLog_turn [Fintype K] (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (m : LinkMove K G) (B : K → M)
    (V : K → G) : ∑ ℓ, linkLog φ ρ (m.turn ρ B ℓ, ρ (m.act V ℓ)) =
      ∑ ℓ, linkLog φ ρ (B ℓ, ρ (V ℓ)) := by
  rw [← Equiv.sum_comp m.link fun ℓ ↦ linkLog φ ρ (B ℓ, ρ (V ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← congrFun (m.turn_group hρ V) ℓ]
  exact linkLog_turn hφ hs hρ _ _ _ _ _

end Haar

/-! ## Section 3. A block step of a potential that a move leaves alone -/

section Step

variable {M : Type} [NormedRing M] [StarRing M] {G : Type*} [Group G]

/-- **A block average carries the move `m` of the fine field to the move `m'` of the coarse
    field**, at every field of the group. -/
def CarriesMove {J K : Type*} (ρ : G →* M) (b : (J → M) → K → M) (m : LinkMove J G)
    (m' : LinkMove K G) : Prop :=
  ∀ U : J → G, b (fun j ↦ ρ (m.act U j)) = m'.turn ρ (b fun j ↦ ρ (U j))

/-- **A function of matrix fields that a move leaves alone**, at every field of the group. -/
def MoveInvariant {K : Type*} (ρ : G →* M) (F : (K → M) → ℝ) (m : LinkMove K G) : Prop :=
  ∀ U : K → G, F (fun ℓ ↦ ρ (m.act U ℓ)) = F fun ℓ ↦ ρ (U ℓ)

/-- The average conjugated by two moves carries the conjugated moves. -/
theorem CarriesMove.turned {J K : Type*} {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g))
    {b : (J → M) → K → M} {m₁ : LinkMove J G} {m₁' : LinkMove K G} (hb : CarriesMove ρ b m₁ m₁')
    {f m : LinkMove J G} {c m' : LinkMove K G} (h₁ : f.comp m = m₁.comp f)
    (h₂ : c.comp m₁' = m'.comp c) :
    CarriesMove ρ (fun U ↦ c.turn ρ (b (f.turn ρ U))) m m' := by
  intro U
  have e1 : f.turn ρ (fun j ↦ ρ (m.act U j)) = fun j ↦ ρ (m₁.act (f.act U) j) := by
    rw [LinkMove.turn_group hρ, ← LinkMove.act_comp, h₁, LinkMove.act_comp]
  change c.turn ρ (b (f.turn ρ fun j ↦ ρ (m.act U j))) =
    m'.turn ρ (c.turn ρ (b (f.turn ρ fun j ↦ ρ (U j))))
  rw [e1, hb, ← LinkMove.turn_comp hρ, h₂, LinkMove.turn_comp hρ, LinkMove.turn_group hρ]

variable [NormedAlgebra ℝ M] [StarModule ℝ M]

theorem CarriesMove.sum_smul {J K ι : Type*} {ρ : G →* M} {m : LinkMove J G} {m' : LinkMove K G}
    (s : Finset ι) (w : ι → ℝ) {b : ι → (J → M) → K → M}
    (h : ∀ i ∈ s, CarriesMove ρ (b i) m m') :
    CarriesMove ρ (fun U ℓ ↦ ∑ i ∈ s, w i • b i U ℓ) m m' := by
  intro U
  rw [LinkMove.turn_sum_smul]
  funext ℓ
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi U]

theorem CarriesMove.between {J K : Type} {ρ : G →* M} {m : LinkMove J G} {m' : LinkMove K G}
    {b₀ b₁ : (J → M) → K → M} (h₀ : CarriesMove ρ b₀ m m') (h₁ : CarriesMove ρ b₁ m m') (t : ℝ) :
    CarriesMove ρ (fun U ↦ betweenAverages b₀ b₁ (t, U)) m m' := by
  intro U
  change (1 - t) • b₀ (fun j ↦ ρ (m.act U j)) + t • b₁ (fun j ↦ ρ (m.act U j)) =
    m'.turn ρ ((1 - t) • b₀ (fun j ↦ ρ (U j)) + t • b₁ fun j ↦ ρ (U j))
  rw [h₀ U, h₁ U, LinkMove.turn_between]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

omit [StarModule ℝ M] in
/-- **THE POTENTIAL AFTER A BLOCK STEP IS LEFT ALONE BY THE COARSE MOVE**, when the fine potential
    is left alone by a fine move and the block average carries the one to the other. -/
theorem moveInvariant_stepPot {J K : Type} [Fintype J] [Fintype K] {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {b : (J → M) → K → M} {F : (J → M) → ℝ} {m : LinkMove J G}
    {m' : LinkMove K G} (hb : CarriesMove ρ b m m') (hF : MoveInvariant ρ F m) :
    MoveInvariant ρ (stepPot φ ρ b F) m' := by
  intro V
  have key : ∀ U : J → G, F (fun j ↦ ρ (m.act U j)) -
      ∑ ℓ, linkLog φ ρ (b (fun j ↦ ρ (m.act U j)) ℓ, ρ (m'.act V ℓ)) =
      F (fun j ↦ ρ (U j)) - ∑ ℓ, linkLog φ ρ (b (fun j ↦ ρ (U j)) ℓ, ρ (V ℓ)) := fun U ↦ by
    rw [hF U, hb U, sum_linkLog_turn hφ hs hρ]
  have h1 := m.measurePreserving_act.integral_comp' fun U : J → G ↦
    Real.exp (-(F (fun j ↦ ρ (U j)) -
      ∑ ℓ, linkLog φ ρ (b (fun j ↦ ρ (U j)) ℓ, ρ (m'.act V ℓ))))
  simp only [LinkMove.actEquiv_apply, key] at h1
  change -Real.log (∫ U : J → G, Real.exp (-(F (fun j ↦ ρ (U j)) -
      ∑ ℓ, linkLog φ ρ (b (fun j ↦ ρ (U j)) ℓ, ρ (m'.act V ℓ))))
        ∂(Measure.pi fun _ : J ↦ probHaar G)) =
    -Real.log (∫ U : J → G, Real.exp (-(F (fun j ↦ ρ (U j)) -
      ∑ ℓ, linkLog φ ρ (b (fun j ↦ ρ (U j)) ℓ, ρ (V ℓ))))
        ∂(Measure.pi fun _ : J ↦ probHaar G))
  rw [← h1]

end Step

/-! ## Section 4. The shifts, the gauge changes and the signed permutations of the axes as moves -/

section LatticeMoves

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- The shift of the fields of a box by the site `v`. -/
def shiftMove (v : Site4D N) : LinkMove (Link4D N) G where
  link := (Equiv.subRight v).prodCongr (Equiv.refl (Fin 4))
  back _ := false
  left _ := 1
  right _ := 1

theorem shiftMove_act (v : Site4D N) (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) :
    (shiftMove v).act U (x, μ) = U (x - v, μ) := by
  change 1 * U (x - v, μ) * 1 = U (x - v, μ)
  rw [one_mul, mul_one]

theorem shiftMove_act_eq [MeasurableSpace G] (v : Site4D N) (U : Link4D N → G) :
    (shiftMove v).act U = shiftConfig v U := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  have h := shiftConfig_apply v U (x - v) μ
  rw [sub_add_cancel] at h
  rw [h, shiftMove_act]

/-- The gauge change of the fields of a box by the function `γ` of the sites. -/
def gaugeMove (γ : Site4D N → G) : LinkMove (Link4D N) G where
  link := Equiv.refl _
  back _ := false
  left ℓ := γ ℓ.1
  right ℓ := (γ (shiftSite4D ℓ.1 ℓ.2))⁻¹

theorem gaugeMove_act (γ : Site4D N → G) (U : Link4D N → G) :
    (gaugeMove γ).act U = gaugeTransform4D γ U := rfl

/-- The signed permutation `g` of the axes on the fields of a box whose sides it leaves alone. -/
def signedMove (g : SignedPerm4) (h : ∀ μ, N (g.perm μ) = N μ) : LinkMove (Link4D N) G where
  link := pullLinkEquiv g h
  back ℓ := g.neg ℓ.2
  left _ := 1
  right _ := 1

theorem signedMove_act (g : SignedPerm4) (h : ∀ μ, N (g.perm μ) = N μ) (U : Link4D N → G) :
    (signedMove g h).act U = actConf g h U := by
  funext ℓ
  change 1 * (bif g.neg ℓ.2 then (U (pullLink g h ℓ))⁻¹ else U (pullLink g h ℓ)) * 1 =
    if g.neg ℓ.2 then (U (pullLink g h ℓ))⁻¹ else U (pullLink g h ℓ)
  rw [one_mul, mul_one]
  cases g.neg ℓ.2 <;> rfl

theorem signedMove_comp (g k : SignedPerm4) (hg : ∀ μ, N (g.perm μ) = N μ)
    (hk : ∀ μ, N (k.perm μ) = N μ) : (signedMove g hg : LinkMove (Link4D N) G).comp
      (signedMove k hk) = signedMove (g * k) (mulCompat hk hg) := by
  refine LinkMove.ext (Equiv.ext fun ℓ ↦ (pullLink_mul g k hk hg ℓ).symm) (funext fun ℓ ↦ ?_)
    (funext fun ℓ ↦ ?_) (funext fun ℓ ↦ ?_)
  · change (g.neg ℓ.2).xor (k.neg (pullLink g hg ℓ).2) = (g * k).neg ℓ.2
    rw [pullLink_snd]
    rfl
  · change (1 : G) * (bif g.neg ℓ.2 then (1 : G)⁻¹ else 1) = 1
    cases g.neg ℓ.2 <;> simp only [Bool.cond_true, Bool.cond_false, inv_one, mul_one]
  · change (bif g.neg ℓ.2 then (1 : G)⁻¹ else 1) * (1 : G) = 1
    cases g.neg ℓ.2 <;> simp only [Bool.cond_true, Bool.cond_false, inv_one, mul_one]

theorem signedMove_congr {g₁ g₂ : SignedPerm4} (h : g₁ = g₂) (h₁ : ∀ μ, N (g₁.perm μ) = N μ)
    (h₂ : ∀ μ, N (g₂.perm μ) = N μ) :
    (signedMove g₁ h₁ : LinkMove (Link4D N) G) = signedMove g₂ h₂ := by
  subst h
  rfl

/-- The reflection of the sites in the axes where `f` is true. -/
def flipSite (f : Fin 4 → Bool) (x : Site4D N) : Site4D N := fun μ ↦ bif f μ then -x μ else x μ

theorem flipSite_flipSite (f : Fin 4 → Bool) (x : Site4D N) : flipSite f (flipSite f x) = x := by
  funext μ
  change (bif f μ then -(bif f μ then -x μ else x μ) else bif f μ then -x μ else x μ) = x μ
  cases f μ
  · rfl
  · exact neg_neg (x μ)

theorem flipSite_sub (f : Fin 4 → Bool) (x y : Site4D N) :
    flipSite f (x - y) = flipSite f x - flipSite f y := by
  funext μ
  change (bif f μ then -(x μ - y μ) else x μ - y μ) =
    (bif f μ then -x μ else x μ) - (bif f μ then -y μ else y μ)
  cases f μ
  · rfl
  · change -(x μ - y μ) = -x μ - -y μ
    ring

theorem flipSite_shift (f : Fin 4 → Bool) (x : Site4D N) (μ : Fin 4) :
    flipSite f (shiftSite4D x μ) =
      bif f μ then backSite (flipSite f x) μ else shiftSite4D (flipSite f x) μ := by
  cases h : f μ with
  | false =>
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp only [flipSite, shiftSite4D, Function.update_self, h, Bool.cond_false]
    · simp only [flipSite, shiftSite4D, Function.update_of_ne hν, Bool.cond_false]
  | true =>
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp only [flipSite, shiftSite4D, backSite, Function.update_self, h, Bool.cond_true]
      ring
    · simp only [flipSite, shiftSite4D, backSite, Function.update_of_ne hν, Bool.cond_true]

theorem backSite_sub (x v : Site4D N) (μ : Fin 4) : backSite (x - v) μ = backSite x μ - v := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [backSite, Function.update_self, Pi.sub_apply]
    ring
  · simp only [backSite, Function.update_of_ne hν, Pi.sub_apply]

theorem shiftSite4D_sub (x v : Site4D N) (μ : Fin 4) :
    shiftSite4D (x - v) μ = shiftSite4D x μ - v := by
  have h := shiftSite4D_add (x - v) v μ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The link that the reflection carries to `ℓ`. -/
def flipLink (f : Fin 4 → Bool) (ℓ : Link4D N) : Link4D N :=
  (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1, ℓ.2)

theorem pullLink_signElem (f : Fin 4 → Bool) (ℓ : Link4D N) :
    pullLink (signElem f) (signElemCompat f N) ℓ = flipLink f ℓ := by
  have hx : actSite (signElem f)⁻¹ (invCompat (signElemCompat f N)) ℓ.1 = flipSite f ℓ.1 := by
    funext μ
    rw [actSite_apply]
    change (if f μ then -(ℓ.1 μ) else ℓ.1 μ) = bif f μ then -(ℓ.1 μ) else ℓ.1 μ
    cases f μ <;> rfl
  unfold pullLink
  dsimp only
  rw [hx]
  change (if f ℓ.2 then (backSite (flipSite f ℓ.1) ℓ.2, ℓ.2) else (flipSite f ℓ.1, ℓ.2)) =
    (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1, ℓ.2)
  cases f ℓ.2 <;> rfl

/-- **The reflection of the fields of a box** in the axes where `f` is true, about the planes of the
    sites with the coordinate zero. -/
def flipMove (f : Fin 4 → Bool) : LinkMove (Link4D N) G :=
  signedMove (signElem f) (signElemCompat f N)

/-- A reflection after a shift is the reflected shift after the reflection. -/
theorem flip_comp_shift (f : Fin 4 → Bool) (v : Site4D N) :
    (flipMove f : LinkMove (Link4D N) G).comp (shiftMove v) =
      (shiftMove (flipSite f v)).comp (flipMove f) := by
  refine LinkMove.ext (Equiv.ext fun ℓ ↦ ?_) (funext fun ℓ ↦ ?_) (funext fun ℓ ↦ ?_)
    (funext fun ℓ ↦ ?_)
  · change ((pullLink (signElem f) (signElemCompat f N) ℓ).1 - v,
        (pullLink (signElem f) (signElemCompat f N) ℓ).2) =
      pullLink (signElem f) (signElemCompat f N) (ℓ.1 - flipSite f v, ℓ.2)
    rw [pullLink_signElem, pullLink_signElem]
    refine Prod.ext ?_ rfl
    change (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1) - v =
      bif f ℓ.2 then backSite (flipSite f (ℓ.1 - flipSite f v)) ℓ.2
        else flipSite f (ℓ.1 - flipSite f v)
    rw [flipSite_sub, flipSite_flipSite]
    cases f ℓ.2
    · rfl
    · exact (backSite_sub _ _ _).symm
  · change (f ℓ.2).xor false = false.xor (f ℓ.2)
    cases f ℓ.2 <;> rfl
  · change (1 : G) * (bif f ℓ.2 then (1 : G)⁻¹ else 1) = 1 * 1
    cases f ℓ.2 <;> simp only [Bool.cond_true, Bool.cond_false, inv_one]
  · change (bif f ℓ.2 then (1 : G)⁻¹ else 1) * (1 : G) = 1 * 1
    cases f ℓ.2 <;> simp only [Bool.cond_true, Bool.cond_false, inv_one]

/-- A reflection after a gauge change is the reflected gauge change after the reflection. -/
theorem flip_comp_gauge (f : Fin 4 → Bool) (γ : Site4D N → G) :
    (flipMove f).comp (gaugeMove γ) =
      (gaugeMove fun x ↦ γ (flipSite f x)).comp (flipMove f) := by
  refine LinkMove.ext (Equiv.ext fun ℓ ↦ rfl) (funext fun ℓ ↦ ?_) (funext fun ℓ ↦ ?_)
    (funext fun ℓ ↦ ?_)
  · change (f ℓ.2).xor false = false.xor (f ℓ.2)
    cases f ℓ.2 <;> rfl
  · change 1 * (bif f ℓ.2 then
        ((γ (shiftSite4D (pullLink (signElem f) (signElemCompat f N) ℓ).1
          (pullLink (signElem f) (signElemCompat f N) ℓ).2))⁻¹)⁻¹
        else γ (pullLink (signElem f) (signElemCompat f N) ℓ).1) = γ (flipSite f ℓ.1) * 1
    rw [pullLink_signElem]
    change 1 * (bif f ℓ.2 then ((γ (shiftSite4D
        (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1) ℓ.2))⁻¹)⁻¹
        else γ (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1)) =
      γ (flipSite f ℓ.1) * 1
    cases f ℓ.2
    · simp only [Bool.cond_false, one_mul, mul_one]
    · simp only [Bool.cond_true, one_mul, mul_one, inv_inv, shiftSite4D_backSite]
  · change (bif f ℓ.2 then (γ (pullLink (signElem f) (signElemCompat f N) ℓ).1)⁻¹
        else (γ (shiftSite4D (pullLink (signElem f) (signElemCompat f N) ℓ).1
          (pullLink (signElem f) (signElemCompat f N) ℓ).2))⁻¹) * 1 =
      1 * (γ (flipSite f (shiftSite4D ℓ.1 ℓ.2)))⁻¹
    rw [pullLink_signElem, flipSite_shift]
    change (bif f ℓ.2 then
        (γ (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1))⁻¹
        else (γ (shiftSite4D
          (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2 else flipSite f ℓ.1) ℓ.2))⁻¹) * 1 =
      1 * (γ (bif f ℓ.2 then backSite (flipSite f ℓ.1) ℓ.2
        else shiftSite4D (flipSite f ℓ.1) ℓ.2))⁻¹
    cases f ℓ.2 <;> simp only [Bool.cond_true, Bool.cond_false, one_mul, mul_one]

theorem flip_comp_flip (f j : Fin 4 → Bool) :
    (flipMove f : LinkMove (Link4D N) G).comp (flipMove j) =
      flipMove fun μ ↦ (f μ).xor (j μ) :=
  (signedMove_comp (signElem f) (signElem j) _ _).trans
    (signedMove_congr (SignedPerm4.ext rfl rfl) _ _)

/-- The permutation `τ` of the axes on the fields of a box whose sides it leaves alone. -/
def permMove (τ : Equiv.Perm (Fin 4)) (h : ∀ μ, N (τ μ) = N μ) : LinkMove (Link4D N) G :=
  signedMove (ofPerm τ) h

theorem flip_comp_perm (f : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4)) (h : ∀ μ, N (τ μ) = N μ) :
    (flipMove f : LinkMove (Link4D N) G).comp (permMove τ h) =
      (permMove τ h).comp (flipMove fun μ ↦ f (τ.symm μ)) := by
  refine (signedMove_comp (signElem f) (ofPerm τ) _ _).trans ((signedMove_congr ?_ _ _).trans
    (signedMove_comp (ofPerm τ) (signElem fun μ ↦ f (τ.symm μ)) _ _).symm)
  refine SignedPerm4.ext ?_ (funext fun μ ↦ ?_)
  · change τ * 1 = 1 * τ
    rw [mul_one, one_mul]
  · change (f μ).xor false = false.xor (f (τ.symm (τ μ)))
    rw [Equiv.symm_apply_apply, Bool.xor_false, Bool.false_xor]

/-- A signed permutation is a permutation followed by a reflection. -/
theorem signedMove_eq (g : SignedPerm4) (h : ∀ μ, N (g.perm μ) = N μ) :
    (signedMove g h : LinkMove (Link4D N) G) = (flipMove g.neg).comp (permMove g.perm h) :=
  (signedMove_congr (signedPerm4_eq_signElem_mul_ofPerm g) _ _).trans
    (signedMove_comp (signElem g.neg) (ofPerm g.perm) _ _).symm

variable {M : Type*} [NormedRing M] [StarRing M]

/-- The reflection of a matrix field. -/
def flipField (f : Fin 4 → Bool) (X : Link4D N → M) (ℓ : Link4D N) : M :=
  bif f ℓ.2 then star (X (flipLink f ℓ)) else X (flipLink f ℓ)

theorem turn_flipMove (ρ : G →* M) (f : Fin 4 → Bool) (X : Link4D N → M) :
    (flipMove f).turn ρ X = flipField f X := by
  funext ℓ
  change ρ 1 * (bif f ℓ.2 then star (X (pullLink (signElem f) (signElemCompat f N) ℓ))
    else X (pullLink (signElem f) (signElemCompat f N) ℓ)) * ρ 1 = _
  rw [map_one, one_mul, mul_one, pullLink_signElem]
  rfl

end LatticeMoves

/-! ## Section 5. The stapled average under the moves -/

section StapledMoves

variable {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  {G : Type*} [Group G] {ρ : G →* M}

/-- The doubled site of a reflected site is the reflected doubled site. -/
theorem dblSite4D_flipSite [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (f : Fin 4 → Bool) (v : Site4D Nc) :
    dblSite4D (Nf := Nf) (flipSite f v) = flipSite f (dblSite4D (Nf := Nf) v) := by
  funext μ
  have h1 := congrFun (dblSite4D_add_even hNf (flipSite f v) v) μ
  cases h : f μ with
  | false =>
    change ((2 * ZMod.val (bif f μ then -v μ else v μ) : ℕ) : ZMod (Nf μ)) =
      bif f μ then -((2 * ZMod.val (v μ) : ℕ) : ZMod (Nf μ))
        else ((2 * ZMod.val (v μ) : ℕ) : ZMod (Nf μ))
    rw [h]
    rfl
  | true =>
    have h2 : (flipSite f v + v) μ = 0 := by
      change (bif f μ then -v μ else v μ) + v μ = 0
      rw [h]
      exact neg_add_cancel (v μ)
    have h3 : dblSite4D (Nf := Nf) (flipSite f v + v) μ = 0 := by
      change ((2 * ZMod.val ((flipSite f v + v) μ) : ℕ) : ZMod (Nf μ)) = 0
      rw [h2, ZMod.val_zero, mul_zero, Nat.cast_zero]
    rw [h3] at h1
    change dblSite4D (Nf := Nf) (flipSite f v) μ =
      bif f μ then -(dblSite4D (Nf := Nf) v μ) else dblSite4D (Nf := Nf) v μ
    rw [h]
    exact eq_neg_of_add_eq_zero_left h1.symm

/-- The stapled average at a field of the group. -/
theorem stapledMean_group (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) : stapledMean a (fun e ↦ ρ (U e)) ℓ =
      (a / 192) • ∑ t ∈ pathTerms ℓ.2, ρ (stapledPathHolonomy U ℓ t.1 t.2) := by
  unfold stapledMean
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ fieldWordVal_pathWord (f := fun e ↦ ρ (U e))
    (j := fun e ↦ e) hρ (fun _ ↦ rfl) ℓ t

theorem condStepSite_sub (y d : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite (y - d) ν b = condStepSite y ν b - d := by
  cases b
  · rfl
  · exact shiftSite4D_sub y d ν

theorem fwdTransPath_shiftMove (d : Site4D Nf) (U : Link4D Nf → G) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath ((shiftMove d).act U) z η σ = fwdTransPath U (z - d) η σ := by
  have h : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepHol ((shiftMove d).act U) y ν b = condStepHol U (y - d) ν b := fun y ν b ↦ by
    cases b
    · rfl
    · exact shiftMove_act d U y ν
  unfold fwdTransPath
  simp only [condStepSite_sub, h]

theorem stapledPathHolonomy_shiftMove [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (v : Site4D Nc) (U : Link4D Nf → G) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy ((shiftMove (dblSite4D (Nf := Nf) v)).act U) (x, μ) η σ =
      stapledPathHolonomy U (x - v, μ) η σ := by
  have hdbl : ∀ y : Site4D Nc, dblSite4D (Nf := Nf) (y - v) =
      dblSite4D (Nf := Nf) y - dblSite4D (Nf := Nf) v := fun y ↦ by
    have h := dblSite4D_add_even hNf (y - v) v
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  unfold stapledPathHolonomy longTwoStep blockSite4D
  dsimp only
  rw [shiftSite4D_sub, hdbl, hdbl, fwdTransPath_shiftMove, fwdTransPath_shiftMove, shiftMove_act,
    shiftMove_act, sub_add_eq_add_sub, shiftSite4D_sub]

/-- **The stapled average carries the shift by a doubled site to the shift by the site.** -/
theorem carriesMove_stapledMean_shift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (v : Site4D Nc) :
    CarriesMove ρ (stapledMean (Nf := Nf) (Nc := Nc) a) (shiftMove (dblSite4D (Nf := Nf) v))
      (shiftMove v) := by
  intro U
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  rw [stapledMean_group hρ]
  change _ = ρ 1 * stapledMean a (fun j ↦ ρ (U j)) (x - v, μ) * ρ 1
  rw [map_one, one_mul, mul_one, stapledMean_group hρ]
  simp only [stapledPathHolonomy_shiftMove hNf]

/-- **The stapled average carries a gauge change to its values at the doubled sites.** -/
theorem carriesMove_stapledMean_gauge [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (γ : Site4D Nf → G) :
    CarriesMove ρ (stapledMean (Nf := Nf) (Nc := Nc) a) (gaugeMove γ)
      (gaugeMove (coarseGaugeOf γ)) := by
  intro U
  funext ℓ
  rw [stapledMean_group hρ]
  change _ = ρ (coarseGaugeOf γ ℓ.1) * stapledMean a (fun j ↦ ρ (U j)) ℓ *
    ρ (coarseGaugeOf γ (shiftSite4D ℓ.1 ℓ.2))⁻¹
  rw [stapledMean_group hρ, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [gaugeMove_act, stapledPathHolonomy_gaugeTransform hNf, map_mul, map_mul]

theorem mem_pathTerms {μ : Fin 4} {t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)} :
    t ∈ pathTerms μ ↔ t.1 μ = false := by
  unfold pathTerms faceOffsets4D
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]

theorem stapledMean_push {Lf Lc : ℕ} (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ)
    (τ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ : Fin 4 ↦ Lf) → G)
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) (ν : Fin 4) :
    stapledMean a (fun e ↦ ρ (actConfIso G (ofPerm τ) U e))
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) =
      stapledMean a (fun e ↦ ρ (U e)) ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) := by
  rw [stapledMean_group hρ, stapledMean_group hρ]
  congr 1
  symm
  refine Finset.sum_bij' (fun t _ ↦ (fun κ ↦ t.1 (τ κ), τ⁻¹ * t.2))
    (fun t _ ↦ (fun κ ↦ t.1 (τ.symm κ), τ * t.2)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have h1 : t.1 (τ ν) = false := mem_pathTerms.mp ht
    exact mem_pathTerms.mpr h1
  · intro t ht
    refine mem_pathTerms.mpr ?_
    change t.1 (τ.symm (τ ν)) = false
    rw [Equiv.symm_apply_apply]
    exact mem_pathTerms.mp ht
  · intro t _
    refine Prod.ext (funext fun κ ↦ ?_) ?_
    · change t.1 (τ (τ.symm κ)) = t.1 κ
      rw [Equiv.apply_symm_apply]
    · change τ * (τ⁻¹ * t.2) = t.2
      rw [mul_inv_cancel_left]
  · intro t _
    refine Prod.ext (funext fun κ ↦ ?_) ?_
    · change t.1 (τ.symm (τ κ)) = t.1 κ
      rw [Equiv.symm_apply_apply]
    · change τ⁻¹ * (τ * t.2) = t.2
      rw [inv_mul_cancel_left]
  · intro t _
    change ρ (stapledPathHolonomy U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) t.1 t.2) =
      ρ (stapledPathHolonomy (actConfIso G (ofPerm τ) U)
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) (fun κ ↦ t.1 (τ κ)) (τ⁻¹ * t.2))
    rw [stapledPathHolonomy_push, mul_inv_cancel_left]

/-- **The stapled average between two boxes with equal sides carries a permutation of the axes to
    itself.** -/
theorem carriesMove_stapledMean_perm {Lf Lc : ℕ} (hf : Nf = fun _ ↦ Lf) (hc : Nc = fun _ ↦ Lc)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (τ : Equiv.Perm (Fin 4))
    (h : ∀ μ, Nf (τ μ) = Nf μ) (h' : ∀ μ, Nc (τ μ) = Nc μ) :
    CarriesMove ρ (stapledMean (Nf := Nf) (Nc := Nc) a) (permMove τ h) (permMove τ h') := by
  subst hf
  subst hc
  intro U
  funext ℓ
  obtain ⟨y, ν⟩ := ℓ
  obtain ⟨x, rfl⟩ : ∃ x : Site4D (fun _ : Fin 4 ↦ Lc), pushSite τ x = y :=
    ⟨actSite (ofPerm τ)⁻¹ (invCompat (isoCompat Lc (ofPerm τ))) y,
      actSite_inv_right (ofPerm τ) (isoCompat Lc (ofPerm τ)) y⟩
  have h1 : pullLink (N := fun _ : Fin 4 ↦ Lc) (N' := fun _ : Fin 4 ↦ Lc) (ofPerm τ)
      (isoCompat Lc (ofPerm τ)) (pushSite τ x, ν) = (x, τ ν) := by
    unfold pullLink pushSite
    simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, ofPerm_perm, actSite_inv_left]
  have h2 : (permMove τ h : LinkMove (Link4D (fun _ : Fin 4 ↦ Lf)) G).act U =
      actConfIso G (ofPerm τ) U := signedMove_act _ _ U
  rw [h2, stapledMean_push hρ]
  change _ = ρ 1 * stapledMean a (fun j ↦ ρ (U j)) (pullLink (N := fun _ : Fin 4 ↦ Lc)
    (N' := fun _ : Fin 4 ↦ Lc) (ofPerm τ) (isoCompat Lc (ofPerm τ)) (pushSite τ x, ν)) * ρ 1
  rw [h1, map_one, one_mul, mul_one]

end StapledMoves

/-! ## Section 6. The mean of the stapled averages over the reflections of the axes -/

section Averages

variable {Nc Nf : Fin 4 → ℕ} {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

/-- The stapled average seen in the box reflected in the axes where `f` is true. -/
def flipMean (f : Fin 4 → Bool) (a : ℝ) (U : Link4D Nf → M) : Link4D Nc → M :=
  flipField f (stapledMean a (flipField f U))

/-- **THE MEAN OF THE STAPLED AVERAGES OVER THE SIXTEEN REFLECTIONS OF THE AXES**: the staples of a
    coarse link leave its corners in the positive and in the negative directions with equal
    weights. -/
def symMean (a : ℝ) (U : Link4D Nf → M) (ℓ : Link4D Nc) : M :=
  ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • flipMean f a U ℓ

/-- **The averages between the mean over the reflections and the stapled average**: the share `t` of
    the stapled average, the share `1 - t` of the mean. -/
def mixMean (a t : ℝ) (U : Link4D Nf → M) : Link4D Nc → M :=
  betweenAverages (symMean a) (stapledMean a) (t, U)

theorem mixMean_zero (a : ℝ) : mixMean (Nf := Nf) (Nc := Nc) (M := M) a 0 = symMean a := by
  funext U
  change (1 - (0 : ℝ)) • symMean a U + (0 : ℝ) • stapledMean a U = symMean a U
  rw [sub_zero, one_smul, zero_smul, add_zero]

theorem mixMean_one (a : ℝ) : mixMean (Nf := Nf) (Nc := Nc) (M := M) a 1 = stapledMean a := by
  funext U
  change (1 - (1 : ℝ)) • symMean a U + (1 : ℝ) • stapledMean a U = stapledMean a U
  rw [sub_self, zero_smul, zero_add, one_smul]

variable {G : Type*} [Group G] {ρ : G →* M}

theorem flipMean_eq_turn (ρ : G →* M) (f : Fin 4 → Bool) (a : ℝ) (U : Link4D Nf → M) :
    flipMean (Nc := Nc) f a U =
      (flipMove f).turn ρ (stapledMean a ((flipMove f).turn ρ U)) := by
  unfold flipMean
  rw [turn_flipMove, turn_flipMove]

variable [StarModule ℝ M]

/-- When a move carries the reflected averages into one another by a relabelling of the reflections,
    it is carried by their mean. -/
theorem carriesMove_symMean {m : LinkMove (Link4D Nf) G} {m' : LinkMove (Link4D Nc) G} (a : ℝ)
    (e : (Fin 4 → Bool) ≃ (Fin 4 → Bool))
    (h : ∀ (f : Fin 4 → Bool) (U : Link4D Nf → G), flipMean f a (fun j ↦ ρ (m.act U j)) =
      m'.turn ρ (flipMean (e f) a fun j ↦ ρ (U j))) :
    CarriesMove ρ (symMean (Nf := Nf) (Nc := Nc) a) m m' := by
  intro U
  change (fun ℓ ↦ ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • flipMean f a (fun j ↦ ρ (m.act U j)) ℓ) =
    m'.turn ρ fun ℓ ↦ ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • flipMean f a (fun j ↦ ρ (U j)) ℓ
  rw [LinkMove.turn_sum_smul]
  funext ℓ
  rw [← Equiv.sum_comp e fun f ↦ (1 / 16 : ℝ) •
    m'.turn ρ (flipMean f a fun j ↦ ρ (U j)) ℓ]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [h f U]

/-- **The mean over the reflections carries the shift by a doubled site to the shift by the
    site.** -/
theorem carriesMove_symMean_shift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (v : Site4D Nc) :
    CarriesMove ρ (symMean (Nf := Nf) (Nc := Nc) a) (shiftMove (dblSite4D (Nf := Nf) v))
      (shiftMove v) := by
  refine carriesMove_symMean a (Equiv.refl _) fun f U ↦ ?_
  have h1 : (flipMove f : LinkMove (Link4D Nf) G).comp (shiftMove (dblSite4D (Nf := Nf) v)) =
      (shiftMove (dblSite4D (Nf := Nf) (flipSite f v))).comp (flipMove f) := by
    rw [flip_comp_shift, dblSite4D_flipSite hNf]
  have h2 : (flipMove f : LinkMove (Link4D Nc) G).comp (shiftMove (flipSite f v)) =
      (shiftMove v).comp (flipMove f) := by
    rw [flip_comp_shift, flipSite_flipSite]
  have h3 := CarriesMove.turned hρ (carriesMove_stapledMean_shift hNf hρ a (flipSite f v)) h1 h2 U
  dsimp only at h3
  rw [flipMean_eq_turn ρ, h3, Equiv.refl_apply, flipMean_eq_turn ρ]

/-- **The mean over the reflections carries a gauge change to its values at the doubled sites.** -/
theorem carriesMove_symMean_gauge [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (γ : Site4D Nf → G) :
    CarriesMove ρ (symMean (Nf := Nf) (Nc := Nc) a) (gaugeMove γ)
      (gaugeMove (coarseGaugeOf γ)) := by
  refine carriesMove_symMean a (Equiv.refl _) fun f U ↦ ?_
  have h2 : (flipMove f : LinkMove (Link4D Nc) G).comp
      (gaugeMove (coarseGaugeOf fun x ↦ γ (flipSite f x))) =
      (gaugeMove (coarseGaugeOf γ)).comp (flipMove f) := by
    rw [flip_comp_gauge]
    congr 2
    funext x
    change γ (flipSite f (dblSite4D (Nf := Nf) (flipSite f x))) = γ (dblSite4D (Nf := Nf) x)
    rw [dblSite4D_flipSite hNf, flipSite_flipSite]
  have h3 := CarriesMove.turned hρ
    (carriesMove_stapledMean_gauge hNf hρ a fun x ↦ γ (flipSite f x)) (flip_comp_gauge f γ) h2 U
  dsimp only at h3
  rw [flipMean_eq_turn ρ, h3, Equiv.refl_apply, flipMean_eq_turn ρ]

/-- **The mean over the reflections carries a permutation of the axes to itself**, between two boxes
    with equal sides. -/
theorem carriesMove_symMean_perm {Lf Lc : ℕ} (hf : Nf = fun _ ↦ Lf) (hc : Nc = fun _ ↦ Lc)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (τ : Equiv.Perm (Fin 4))
    (h : ∀ μ, Nf (τ μ) = Nf μ) (h' : ∀ μ, Nc (τ μ) = Nc μ) :
    CarriesMove ρ (symMean (Nf := Nf) (Nc := Nc) a) (permMove τ h) (permMove τ h') := by
  refine carriesMove_symMean a (Equiv.arrowCongr τ (Equiv.refl Bool)) fun f U ↦ ?_
  change flipMean f a (fun j ↦ ρ ((permMove τ h).act U j)) =
    (permMove τ h').turn ρ (flipMean (fun μ ↦ f (τ.symm μ)) a fun j ↦ ρ (U j))
  rw [flipMean_eq_turn ρ, flipMean_eq_turn ρ, LinkMove.turn_group hρ, ← LinkMove.act_comp,
    flip_comp_perm, LinkMove.act_comp, carriesMove_stapledMean_perm hf hc hρ a τ h h',
    ← LinkMove.turn_comp hρ, flip_comp_perm, LinkMove.turn_comp hρ, LinkMove.turn_group hρ]

/-- The reflections composed with a fixed one. -/
def flipShuffle (j : Fin 4 → Bool) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun f μ := (f μ).xor (j μ)
  invFun f μ := (f μ).xor (j μ)
  left_inv f := by
    funext μ
    change ((f μ).xor (j μ)).xor (j μ) = f μ
    cases f μ <;> cases j μ <;> rfl
  right_inv f := by
    funext μ
    change ((f μ).xor (j μ)).xor (j μ) = f μ
    cases f μ <;> cases j μ <;> rfl

/-- **THE MEAN OVER THE REFLECTIONS CARRIES EVERY REFLECTION TO ITSELF.** -/
theorem carriesMove_symMean_flip (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a : ℝ) (j : Fin 4 → Bool) :
    CarriesMove ρ (symMean (Nf := Nf) (Nc := Nc) a) (flipMove j) (flipMove j) := by
  refine carriesMove_symMean a (flipShuffle j) fun f U ↦ ?_
  change flipMean f a (fun k ↦ ρ ((flipMove j).act U k)) =
    (flipMove j).turn ρ (flipMean (fun μ ↦ (f μ).xor (j μ)) a fun k ↦ ρ (U k))
  have h1 : (flipMove j : LinkMove (Link4D Nc) G).comp (flipMove fun μ ↦ (f μ).xor (j μ)) =
      flipMove f := by
    rw [flip_comp_flip]
    congr 1
    funext μ
    cases f μ <;> cases j μ <;> rfl
  rw [flipMean_eq_turn ρ, flipMean_eq_turn ρ, LinkMove.turn_group hρ, ← LinkMove.act_comp,
    flip_comp_flip, ← LinkMove.turn_comp hρ, h1, LinkMove.turn_group hρ]

/-! ### The averages between the two -/

theorem carriesMove_mixMean_shift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a t : ℝ) (v : Site4D Nc) :
    CarriesMove ρ (mixMean (Nf := Nf) (Nc := Nc) a t) (shiftMove (dblSite4D (Nf := Nf) v))
      (shiftMove v) :=
  (carriesMove_symMean_shift hNf hρ a v).between (carriesMove_stapledMean_shift hNf hρ a v) t

theorem carriesMove_mixMean_gauge [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = 2 * Nc μ)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a t : ℝ) (γ : Site4D Nf → G) :
    CarriesMove ρ (mixMean (Nf := Nf) (Nc := Nc) a t) (gaugeMove γ)
      (gaugeMove (coarseGaugeOf γ)) :=
  (carriesMove_symMean_gauge hNf hρ a γ).between (carriesMove_stapledMean_gauge hNf hρ a γ) t

theorem carriesMove_mixMean_perm {Lf Lc : ℕ} (hf : Nf = fun _ ↦ Lf) (hc : Nc = fun _ ↦ Lc)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (a t : ℝ) (τ : Equiv.Perm (Fin 4))
    (h : ∀ μ, Nf (τ μ) = Nf μ) (h' : ∀ μ, Nc (τ μ) = Nc μ) :
    CarriesMove ρ (mixMean (Nf := Nf) (Nc := Nc) a t) (permMove τ h) (permMove τ h') :=
  (carriesMove_symMean_perm hf hc hρ a τ h h').between
    (carriesMove_stapledMean_perm hf hc hρ a τ h h') t

variable [NormedStarGroup M] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M}

theorem contDiff_flipField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (f : Fin 4 → Bool) :
    ContDiff ℝ ∞ (flipField f : (Link4D N → M) → Link4D N → M) := by
  refine contDiff_pi.mpr fun ℓ ↦ ?_
  have h1 : ContDiff ℝ ∞ fun X : Link4D N → M ↦ X (flipLink f ℓ) :=
    contDiff_apply ℝ (fun _ : Link4D N ↦ M) (flipLink f ℓ)
  cases h : f ℓ.2 with
  | false =>
    have h2 : (fun X : Link4D N → M ↦ flipField f X ℓ) = fun X ↦ X (flipLink f ℓ) :=
      funext fun X ↦ by
        change (bif f ℓ.2 then _ else _) = _
        rw [h]
        rfl
    rw [h2]
    exact h1
  | true =>
    have h2 : (fun X : Link4D N → M ↦ flipField f X ℓ) = fun X ↦ star (X (flipLink f ℓ)) :=
      funext fun X ↦ by
        change (bif f ℓ.2 then _ else _) = _
        rw [h]
        rfl
    rw [h2]
    exact (starL' ℝ : M ≃L[ℝ] M).contDiff.comp h1

omit [NormedStarGroup M] [StarModule ℝ M] in
theorem flipField_mem {N : Fin 4 → ℕ} (hq : QuatFrame φ e Q) (f : Fin 4 → Bool)
    {X : Link4D N → M} (hX : ∀ ℓ, X ℓ ∈ Q) (ℓ : Link4D N) : flipField f X ℓ ∈ Q := by
  unfold flipField
  cases f ℓ.2
  · exact hX _
  · exact hq.star (hX _)

/-- **The mean over the reflections is a smooth block average of the frame.** -/
theorem frameMap_symMean [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hq : QuatFrame φ e Q)
    (a : ℝ) : FrameMap (J := Link4D Nf) (K := Link4D Nc) Q (symMean a) where
  smooth := by
    refine contDiff_pi.mpr fun ℓ ↦ ?_
    change ContDiff ℝ ∞ fun U : Link4D Nf → M ↦
      ∑ f : Fin 4 → Bool, (1 / 16 : ℝ) • flipMean f a U ℓ
    refine ContDiff.sum fun f _ ↦ ContDiff.const_smul _ ?_
    exact (contDiff_apply ℝ (fun _ : Link4D Nc ↦ M) ℓ).comp ((contDiff_flipField f).comp
      ((frameMap_stapledMean hq a).smooth.comp (contDiff_flipField f)))
  mem U hU ℓ := Q.sum_mem fun f _ ↦ Q.smul_mem _ (flipField_mem hq f
    ((frameMap_stapledMean hq a).mem _ (flipField_mem hq f hU)) ℓ)

/-- **The averages between the two are a smooth family of block averages of the frame.** -/
theorem frameAverage_mixMean [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hq : QuatFrame φ e Q)
    (a : ℝ) : FrameAverage (J := Link4D Nf) (K := Link4D Nc) Q fun x ↦ mixMean a x.1 x.2 :=
  frameAverage_between (frameMap_symMean hq a) (frameMap_stapledMean hq a)

end Averages

/-! ## Section 7. The levels of a ladder read from the coarse end -/

section Climb

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {J : ℕ → Type} [∀ k, Fintype (J k)]

/-- **The potential of the level `k` with `n` block steps above it**: the links of the level `k + 1`
    are finer than those of the level `k`, `F₀ k` is the first potential on the links of the level
    `k`, and `b k` is the block average from the level `k + 1` to the level `k`. -/
def climbPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ k, (J (k + 1) → M) → J k → M)
    (F₀ : ∀ k, (J k → M) → ℝ) : ℕ → ∀ k : ℕ, (J k → M) → ℝ
  | 0, k => F₀ k
  | n + 1, k => stepPot φ ρ (b k) (climbPot φ ρ b F₀ n (k + 1))

/-- The same potential when the averages move with a parameter. -/
def climbMove (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ k, ℝ × (J (k + 1) → M) → J k → M)
    (F₀ : ∀ k, (J k → M) → ℝ) : ℕ → ∀ k : ℕ, ℝ × (J k → M) → ℝ
  | 0, k => fun x ↦ F₀ k x.2
  | n + 1, k => avgStepFree φ ρ (b k) (climbMove φ ρ b F₀ n (k + 1))

/-- **The field that carries the levels along the parameter.** -/
def climbFlux [∀ k, DecidableEq (J k)] (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M)
    (b : ∀ k, ℝ × (J (k + 1) → M) → J k → M) (F₀ : ∀ k, (J k → M) → ℝ) :
    ℕ → ∀ k : ℕ, J k → Fin 3 → ℝ × (J k → M) → ℝ
  | 0, _ => fun _ _ _ ↦ 0
  | n + 1, k => carriedFlux φ e ρ (b k) (climbMove φ ρ b F₀ n (k + 1))
      (climbFlux φ e ρ b F₀ n (k + 1))

theorem climbMove_eq (φ : M →L[ℝ] ℝ) (ρ : G →* M) (b : ∀ k, ℝ × (J (k + 1) → M) → J k → M)
    (F₀ : ∀ k, (J k → M) → ℝ) (t : ℝ) : ∀ (n k : ℕ) (V : J k → M),
    climbMove φ ρ b F₀ n k (t, V) = climbPot φ ρ (fun k U ↦ b k (t, U)) F₀ n k V
  | 0, _, _ => rfl
  | n + 1, k, V => by
    change stepPot φ ρ (fun U ↦ b k (t, U)) (fun U ↦ climbMove φ ρ b F₀ n (k + 1) (t, U)) V =
      stepPot φ ρ (fun U ↦ b k (t, U))
        (climbPot φ ρ (fun k U ↦ b k (t, U)) F₀ n (k + 1)) V
    rw [show (fun U ↦ climbMove φ ρ b F₀ n (k + 1) (t, U)) =
      climbPot φ ρ (fun k U ↦ b k (t, U)) F₀ n (k + 1) from
        funext fun U ↦ climbMove_eq φ ρ b F₀ t n (k + 1) U]

/-- **EVERY LEVEL IS LEFT ALONE BY A CLASS OF MOVES** when the first potentials are and every move
    of the class at a level is the image under the block average of one at the level above. -/
theorem climbPot_invariant {φ : M →L[ℝ] ℝ} {ρ : G →* M}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {b : ∀ k, (J (k + 1) → M) → J k → M}
    {F₀ : ∀ k, (J k → M) → ℝ} (S : ∀ k, LinkMove (J k) G → Prop)
    (hb : ∀ k m', S k m' → ∃ m, S (k + 1) m ∧ CarriesMove ρ (b k) m m')
    (hF : ∀ k m, S k m → MoveInvariant ρ (F₀ k) m) :
    ∀ (n k : ℕ) (m : LinkMove (J k) G), S k m → MoveInvariant ρ (climbPot φ ρ b F₀ n k) m
  | 0, k, m, hm => hF k m hm
  | n + 1, k, m', hm' => by
    obtain ⟨m, hm, hc⟩ := hb k m' hm'
    exact moveInvariant_stepPot hφ hs hρ hc
      (climbPot_invariant hφ hs hρ S hb hF n (k + 1) m hm)

variable [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G]
  [∀ k, DecidableEq (J k)] {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M} {ρ : G →* M}

omit [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] in
/-- The potential after one block step is smooth. -/
theorem contDiff_stepPot {J₁ K₁ : Type} [Fintype J₁] [Fintype K₁] (hρ : Continuous ρ)
    {b : (J₁ → M) → K₁ → M} (hb : ContDiff ℝ ∞ b) {F : (J₁ → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (stepPot φ ρ b F) := by
  have h1 : ContDiff ℝ ∞ fun z : (K₁ → M) × (J₁ → M) ↦
      F z.2 - ∑ ℓ, linkLog φ ρ (b z.2 ℓ, z.1 ℓ) := by
    refine (hF.comp contDiff_snd).sub (ContDiff.sum fun ℓ _ ↦ (contDiff_linkLog hρ).comp ?_)
    exact ((contDiff_apply ℝ (fun _ : K₁ ↦ M) ℓ).comp (hb.comp contDiff_snd)).prodMk
      ((contDiff_apply ℝ (fun _ : K₁ ↦ M) ℓ).comp contDiff_fst)
  exact contDiff_paramFree (continuous_pi fun j ↦ hρ.comp (continuous_apply j)) h1

omit [∀ k, DecidableEq (J k)] in
/-- The potential of every level is smooth. -/
theorem contDiff_climbPot (hρ : Continuous ρ) {b : ∀ k, (J (k + 1) → M) → J k → M}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) {F₀ : ∀ k, (J k → M) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F₀ k)) :
    ∀ n k : ℕ, ContDiff ℝ ∞ (climbPot φ ρ b F₀ n k)
  | 0, k => hF k
  | n + 1, k => contDiff_stepPot hρ (hb k) (contDiff_climbPot hρ hb hF n (k + 1))

/-- **EVERY LEVEL CARRIES THE CHANGE OF THE AVERAGES**: the derivative of its potential in the
    parameter is the divergence of the field of the level. -/
theorem climb_carriesChange (hq : QuatFrame φ e Q) (hρ : QuatHom e Q ρ)
    {b : ∀ k, ℝ × (J (k + 1) → M) → J k → M} (hb : ∀ k, FrameAverage Q (b k))
    {F₀ : ∀ k, (J k → M) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F₀ k)) :
    ∀ n k : ℕ, ContDiff ℝ ∞ (climbMove φ ρ b F₀ n k) ∧
      CarriesChange e ρ (climbMove φ ρ b F₀ n k) (climbFlux φ e ρ b F₀ n k) fun _ ↦ 0
  | 0, k => ⟨(hF k).comp contDiff_snd, carriesChange_const (hF k)⟩
  | n + 1, k => by
    have ih := climb_carriesChange hq hρ hb hF n (k + 1)
    refine ⟨contDiff_avgStepFree hρ.cont (hb k).smooth ih.1, ?_⟩
    have h := carriesChange_step hq hρ (hb k) ih.1 ih.2
    have h0 : carriedRest φ ρ (b k) (climbMove φ ρ b F₀ n (k + 1)) (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext x
      change paramMean (Measure.pi fun _ : J (k + 1) ↦ probHaar G) (fun U j ↦ ρ (U j))
        (avgStepPot φ ρ (b k) (climbMove φ ρ b F₀ n (k + 1))) (fun _ ↦ 0) x = 0
      unfold paramMean potMean
      simp only [mul_zero, integral_zero, zero_div]
    rw [h0] at h
    exact h

/-- **TWO LADDERS READ FROM THE COARSE END**: with averages that move from `b₀` to `b₁` the
    potentials of every level differ, at every field of the group, by the integral over the
    parameter of the divergence of the field of the level. -/
theorem climbPot_sub_eq_integral (hq : QuatFrame φ e Q) (hρ : QuatHom e Q ρ)
    {b : ∀ k, ℝ × (J (k + 1) → M) → J k → M} (hb : ∀ k, FrameAverage Q (b k))
    {F₀ : ∀ k, (J k → M) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F₀ k)) (t₀ t₁ : ℝ) (n k : ℕ)
    (U : J k → G) :
    climbPot φ ρ (fun k U ↦ b k (t₁, U)) F₀ n k (fun j ↦ ρ (U j)) -
      climbPot φ ρ (fun k U ↦ b k (t₀, U)) F₀ n k (fun j ↦ ρ (U j)) =
      ∫ t in t₀..t₁, fieldDiv e (climbMove φ ρ b F₀ n k) (climbFlux φ e ρ b F₀ n k)
        (t, fun j ↦ ρ (U j)) := by
  obtain ⟨h1, h2⟩ := climb_carriesChange hq hρ hb hF n k
  have h3 := h2.sub_eq_integral h1 U t₀ t₁
  simp only [add_zero] at h3
  rw [climbMove_eq, climbMove_eq] at h3
  exact h3

end Climb

/-! ## Section 8. The two ladders over a box and the symmetries of their levels -/

section Box

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

omit [NormedAlgebra ℝ M] [StarRing M] in
theorem MoveInvariant.comp {K G : Type*} [Group G] {ρ : G →* M} {F : (K → M) → ℝ}
    {m n : LinkMove K G} (hm : MoveInvariant ρ F m) (hn : MoveInvariant ρ F n) :
    MoveInvariant ρ F (m.comp n) := by
  intro U
  rw [LinkMove.act_comp, hm (n.act U), hn U]

section Wilson

variable {G : Type*} [Group G] {φ : M →L[ℝ] ℝ} {ρ : G →* M} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Wilson's potential does not change under a shift. -/
theorem wilson_shift [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [CompactSpace G] (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (β : ℝ) (v : Site4D N) :
    MoveInvariant ρ (wilsonFieldPotential (N := N) β φ) (shiftMove v) := by
  intro U
  rw [wilsonFieldPotential_group β φ ρ hρ, wilsonFieldPotential_group β φ ρ hρ,
    shiftMove_act_eq v U]
  exact congrArg Neg.neg (Real.exp_injective (wilsonBoltzmann4D_shiftConfig _ β v U))

/-- Wilson's potential does not change under a gauge change. -/
theorem wilson_gauge (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (β : ℝ)
    (γ : Site4D N → G) :
    MoveInvariant ρ (wilsonFieldPotential (N := N) β φ) (gaugeMove γ) := by
  intro U
  rw [wilsonFieldPotential_group β φ ρ hρ, wilsonFieldPotential_group β φ ρ hρ, gaugeMove_act,
    wilsonAction4D_gauge_invariant (fun g ↦ φ (ρ g)) (phi_conj hφ ρ)]

/-- Wilson's potential does not change under a signed permutation of the axes. -/
theorem wilson_signed (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (β : ℝ) (g : SignedPerm4) (h : ∀ μ, N (g.perm μ) = N μ) :
    MoveInvariant ρ (wilsonFieldPotential (N := N) β φ) (signedMove g h) := by
  intro U
  rw [wilsonFieldPotential_group β φ ρ hρ, wilsonFieldPotential_group β φ ρ hρ, signedMove_act,
    wilsonAction4D_actConf g h (fun g ↦ φ (ρ g)) (phi_conj hφ ρ)
      fun u ↦ (congrArg φ (hρ u)).trans (hs (ρ u))]

end Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The potential of the level `k` of the ladder over the box `Nc`**, `n` block steps below the
    finest level, for the averages `mixMean (aSeq k) t` and Wilson's potential at the coupling
    `β` on the finest links. At `t = 1` it is the ladder of the stapled averages, at `t = 0` the
    ladder of their means over the reflections. -/
def mixPot (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (t : ℝ) (n k : ℕ) : (Link4D (scaleBox4D k Nc) → M) → ℝ :=
  climbPot (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ (fun k ↦ mixMean (aSeq k) t)
    (fun _ ↦ wilsonFieldPotential β φ) n k

/-- The same potential as a function of the share `t` and of the field. -/
def mixPath (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) : ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ :=
  climbMove (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ (fun k x ↦ mixMean (aSeq k) x.1 x.2)
    (fun _ ↦ wilsonFieldPotential β φ) n k

/-- **The field that carries the levels of the one ladder to those of the other.** -/
def mixFlux (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) :
    Link4D (scaleBox4D k Nc) → Fin 3 → ℝ × (Link4D (scaleBox4D k Nc) → M) → ℝ :=
  climbFlux (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ e ρ
    (fun k x ↦ mixMean (aSeq k) x.1 x.2) (fun _ ↦ wilsonFieldPotential β φ) n k

variable {φ : M →L[ℝ] ℝ} {e : Fin 3 → M} {Q : Submodule ℝ M} {ρ : G →* M}

/-- One more block step at the coarse end. -/
theorem mixPath_succ (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) : mixPath φ ρ aSeq β Nc (n + 1) k =
      avgStepFree φ ρ (fun x ↦ mixMean (aSeq k) x.1 x.2) (mixPath φ ρ aSeq β Nc n (k + 1)) := rfl

theorem mixFlux_succ (φ : M →L[ℝ] ℝ) (e : Fin 3 → M) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) : mixFlux φ e ρ aSeq β Nc (n + 1) k =
      carriedFlux φ e ρ (fun x ↦ mixMean (aSeq k) x.1 x.2) (mixPath φ ρ aSeq β Nc n (k + 1))
        (mixFlux φ e ρ aSeq β Nc n (k + 1)) := rfl

/-- The value of the path at the share `t` is the potential of the ladder with that share. -/
theorem mixPath_eq (φ : M →L[ℝ] ℝ) (ρ : G →* M) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) (t : ℝ) (V : Link4D (scaleBox4D k Nc) → M) :
    mixPath φ ρ aSeq β Nc n k (t, V) = mixPot φ ρ aSeq β Nc t n k V :=
  climbMove_eq (J := fun k ↦ Link4D (scaleBox4D k Nc)) φ ρ
    (fun k x ↦ mixMean (aSeq k) x.1 x.2) (fun _ ↦ wilsonFieldPotential β φ) t n k V

section Symmetries

variable [StarModule ℝ M]

/-- **EVERY LEVEL OF BOTH LADDERS, AND OF THOSE BETWEEN THEM, IS UNCHANGED BY THE SHIFTS OF ITS
    BOX.** -/
theorem mixPot_shift (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (t : ℝ) (n k : ℕ) (v : Site4D (scaleBox4D k Nc)) :
    MoveInvariant ρ (mixPot φ ρ aSeq β Nc t n k) (shiftMove v) := by
  refine climbPot_invariant (J := fun k ↦ Link4D (scaleBox4D k Nc)) hφ hs hρ
    (fun k m ↦ ∃ v : Site4D (scaleBox4D k Nc), m = shiftMove v) (fun k m' h ↦ ?_)
    (fun k m h ↦ ?_) n k _ ⟨v, rfl⟩
  · obtain ⟨w, rfl⟩ := h
    exact ⟨shiftMove (dblSite4D (Nf := scaleBox4D (k + 1) Nc) w), ⟨_, rfl⟩,
      carriesMove_mixMean_shift (fun _ ↦ rfl) hρ (aSeq k) t w⟩
  · obtain ⟨w, rfl⟩ := h
    exact wilson_shift hρ β w

/-- **EVERY LEVEL OF BOTH LADDERS, AND OF THOSE BETWEEN THEM, IS UNCHANGED BY THE GAUGE CHANGES OF
    ITS BOX.** -/
theorem mixPot_gauge (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (t : ℝ) (n k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G) :
    MoveInvariant ρ (mixPot φ ρ aSeq β Nc t n k) (gaugeMove γ) := by
  refine climbPot_invariant (J := fun k ↦ Link4D (scaleBox4D k Nc)) hφ hs hρ
    (fun k m ↦ ∃ γ : Site4D (scaleBox4D k Nc) → G, m = gaugeMove γ) (fun k m' h ↦ ?_)
    (fun k m h ↦ ?_) n k _ ⟨γ, rfl⟩
  · obtain ⟨w, rfl⟩ := h
    have hNf : ∀ μ, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ := fun _ ↦ rfl
    refine ⟨gaugeMove (fineLiftGauge (Nf := scaleBox4D (k + 1) Nc) w), ⟨_, rfl⟩, ?_⟩
    have h1 := carriesMove_mixMean_gauge (Nc := scaleBox4D k Nc) hNf hρ (aSeq k) t
      (fineLiftGauge (Nf := scaleBox4D (k + 1) Nc) w)
    rwa [coarseGaugeOf_fineLiftGauge hNf] at h1
  · obtain ⟨w, rfl⟩ := h
    exact wilson_gauge hφ hρ β w

/-- **OVER A BOX WITH EQUAL SIDES EVERY LEVEL OF BOTH LADDERS, AND OF THOSE BETWEEN THEM, IS
    UNCHANGED BY THE PERMUTATIONS OF THE AXES.** -/
theorem mixPot_perm (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (t : ℝ) (n k : ℕ)
    (τ : Equiv.Perm (Fin 4))
    (h : ∀ μ, scaleBox4D k (fun _ ↦ L) (τ μ) = scaleBox4D k (fun _ ↦ L) μ) :
    MoveInvariant ρ (mixPot φ ρ aSeq β (fun _ ↦ L) t n k) (permMove τ h) := by
  have hbox : ∀ k, scaleBox4D k (fun _ ↦ L) = fun _ ↦ 2 ^ k * L := fun k ↦
    funext fun μ ↦ scaleBox4D_apply k (fun _ ↦ L) μ
  refine climbPot_invariant (J := fun k ↦ Link4D (scaleBox4D k fun _ ↦ L)) hφ hs hρ
    (fun k m ↦ ∃ h : ∀ μ, scaleBox4D k (fun _ ↦ L) (τ μ) = scaleBox4D k (fun _ ↦ L) μ,
      m = permMove τ h) (fun k m' h ↦ ?_) (fun k m h ↦ ?_) n k _ ⟨h, rfl⟩
  · obtain ⟨w, rfl⟩ := h
    have h1 : ∀ μ, scaleBox4D (k + 1) (fun _ ↦ L) (τ μ) = scaleBox4D (k + 1) (fun _ ↦ L) μ :=
      fun μ ↦ by rw [hbox]
    exact ⟨permMove τ h1, ⟨h1, rfl⟩,
      carriesMove_mixMean_perm (hbox (k + 1)) (hbox k) hρ (aSeq k) t τ h1 w⟩
  · obtain ⟨w, rfl⟩ := h
    exact wilson_signed hφ hs hρ β (ofPerm τ) w

/-- **EVERY LEVEL OF THE LADDER OF THE MEANS OVER THE REFLECTIONS IS UNCHANGED BY THE REFLECTIONS OF
    THE AXES.** -/
theorem mixPot_flip (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (n k : ℕ) (f : Fin 4 → Bool) :
    MoveInvariant ρ (mixPot φ ρ aSeq β Nc 0 n k) (flipMove f) := by
  refine climbPot_invariant (J := fun k ↦ Link4D (scaleBox4D k Nc)) hφ hs hρ
    (fun _ m ↦ m = flipMove f) (fun k m' h ↦ ?_) (fun k m h ↦ ?_) n k _ rfl
  · subst h
    refine ⟨flipMove f, rfl, ?_⟩
    rw [mixMean_zero]
    exact carriesMove_symMean_flip hρ (aSeq k) f
  · subst h
    exact wilson_signed hφ hs hρ β (signElem f) _

/-- **OVER A BOX WITH EQUAL SIDES EVERY LEVEL OF THE LADDER OF THE MEANS OVER THE REFLECTIONS IS
    UNCHANGED BY THE 384 SIGNED PERMUTATIONS OF THE AXES.** -/
theorem mixPot_signed (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ)
    (g : SignedPerm4)
    (h : ∀ μ, scaleBox4D k (fun _ ↦ L) (g.perm μ) = scaleBox4D k (fun _ ↦ L) μ) :
    MoveInvariant ρ (mixPot φ ρ aSeq β (fun _ ↦ L) 0 n k) (signedMove g h) := by
  rw [signedMove_eq]
  exact (mixPot_flip hφ hs hρ aSeq β _ n k g.neg).comp
    (mixPot_perm hφ hs hρ aSeq β L 0 n k g.perm h)

/-- **THE SYMMETRIES OF THE PATH**: over a box with equal sides the path of the potentials is
    unchanged, at every share, by the shifts, the gauge changes and the permutations of the axes,
    and at the share zero by the 384 signed permutations. -/
theorem mixPath_moves (hφ : ∀ x y, φ (x * y) = φ (y * x)) (hs : ∀ x, φ (star x) = φ x)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ) :
    (∀ t v, MoveInvariant ρ (fun U ↦ mixPath φ ρ aSeq β (fun _ ↦ L) n k (t, U))
      (shiftMove v)) ∧
    (∀ t γ, MoveInvariant ρ (fun U ↦ mixPath φ ρ aSeq β (fun _ ↦ L) n k (t, U))
      (gaugeMove γ)) ∧
    (∀ t τ h, MoveInvariant ρ (fun U ↦ mixPath φ ρ aSeq β (fun _ ↦ L) n k (t, U))
      (permMove τ h)) ∧
    ∀ g h, MoveInvariant ρ (fun U ↦ mixPath φ ρ aSeq β (fun _ ↦ L) n k (0, U))
      (signedMove g h) := by
  have hF : ∀ t : ℝ, (fun U ↦ mixPath φ ρ aSeq β (fun _ ↦ L) n k (t, U)) =
      mixPot φ ρ aSeq β (fun _ ↦ L) t n k := fun t ↦
    funext fun V ↦ mixPath_eq φ ρ aSeq β (fun _ ↦ L) n k t V
  refine ⟨fun t v ↦ ?_, fun t γ ↦ ?_, fun t τ h ↦ ?_, fun g h ↦ ?_⟩
  · rw [hF]
    exact mixPot_shift hφ hs hρ aSeq β _ t n k v
  · rw [hF]
    exact mixPot_gauge hφ hs hρ aSeq β _ t n k γ
  · rw [hF]
    exact mixPot_perm hφ hs hρ aSeq β L t n k τ h
  · rw [hF]
    exact mixPot_signed hφ hs hρ aSeq β L n k g h

end Symmetries

variable [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] [SecondCountableTopology G]

/-- The potential of every level of every ladder of the family is smooth. -/
theorem contDiff_mixPot (hq : QuatFrame φ e Q) (hρ : Continuous ρ) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (t : ℝ) (n k : ℕ) :
    ContDiff ℝ ∞ (mixPot φ ρ aSeq β Nc t n k) :=
  contDiff_climbPot (J := fun k ↦ Link4D (scaleBox4D k Nc)) hρ
    (fun k ↦ (frameAverage_mixMean hq (aSeq k)).smooth.comp (contDiff_const.prodMk contDiff_id))
    (fun _ ↦ contDiff_wilsonFieldPotential β φ) n k

/-- **THE LADDER OF THE STAPLED AVERAGES IS THE TOWER**: the weight of the level `k` of the tower of
    depth `k + n` is the exponential of minus the potential of the level at the share one. -/
theorem towerLevelWeight_eq_exp_neg_mixPot (hq : QuatFrame φ e Q) (hu : UnitaryHom ρ)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) : ∀ n k : ℕ,
    k + n = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      towerLevelWeight G (fun g ↦ φ (ρ g)) aSeq β Nc r k V =
        Real.exp (-mixPot φ ρ aSeq β Nc 1 n k fun ℓ ↦ ρ (V ℓ)) := by
  intro n
  induction n with
  | zero =>
    intro k hk V
    obtain rfl : k = r := by omega
    rw [towerLevelWeight_top]
    change Real.exp _ = Real.exp (-wilsonFieldPotential β φ fun ℓ ↦ ρ (V ℓ))
    rw [wilsonFieldPotential_group β φ ρ hu.inv V, neg_neg]
  | succ n ih =>
    intro k hk V
    have hlt : k < r := by omega
    have h1 := ih (k + 1) (by omega)
    rw [towerLevelWeight_step _ _ _ _ _ hlt,
      stepStapledWeight_eq_exp_neg_stepFree hu (aSeq k) φ (contDiff_mixPot hq hu.cont aSeq β Nc 1
        n (k + 1)) h1 V, stepFree_eq_stepPot]
    change _ = Real.exp (-stepPot φ ρ (mixMean (aSeq k) 1) (mixPot φ ρ aSeq β Nc 1 n (k + 1))
      fun ℓ ↦ ρ (V ℓ))
    rw [mixMean_one]

/-- **THE TWO LADDERS ARE JOINED BY ONE FIELD AT EVERY LEVEL**: the potential of the level with the
    stapled averages less the one with their means over the reflections is, at every field of the
    group, the integral over the share of the divergence of the field of the level. -/
theorem mixPot_sub_eq_integral (hq : QuatFrame φ e Q) (hρ : QuatHom e Q ρ) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ)
    (V : Link4D (scaleBox4D k Nc) → G) :
    mixPot φ ρ aSeq β Nc 1 n k (fun ℓ ↦ ρ (V ℓ)) - mixPot φ ρ aSeq β Nc 0 n k (fun ℓ ↦ ρ (V ℓ)) =
      ∫ t in (0 : ℝ)..1, fieldDiv e (mixPath φ ρ aSeq β Nc n k) (mixFlux φ e ρ aSeq β Nc n k)
        (t, fun ℓ ↦ ρ (V ℓ)) :=
  climbPot_sub_eq_integral (J := fun k ↦ Link4D (scaleBox4D k Nc)) hq hρ
    (fun k ↦ frameAverage_mixMean hq (aSeq k)) (fun _ ↦ contDiff_wilsonFieldPotential β φ) 0 1 n k V

/-- The path of the potentials is smooth in the share and in the field, its value at the share `t`
    is the potential of the ladder with that share, and its field is smooth. -/
theorem mixPath_spec (hq : QuatFrame φ e Q) (hρ : QuatHom e Q ρ) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n k : ℕ) :
    ContDiff ℝ ∞ (mixPath φ ρ aSeq β Nc n k) ∧
    (∀ t V, mixPath φ ρ aSeq β Nc n k (t, V) = mixPot φ ρ aSeq β Nc t n k V) ∧
    CarriesChange e ρ (mixPath φ ρ aSeq β Nc n k) (mixFlux φ e ρ aSeq β Nc n k) fun _ ↦ 0 := by
  obtain ⟨h1, h2⟩ := climb_carriesChange (J := fun k ↦ Link4D (scaleBox4D k Nc)) hq hρ
    (fun k ↦ frameAverage_mixMean hq (aSeq k)) (fun _ ↦ contDiff_wilsonFieldPotential β φ) n k
  exact ⟨h1, fun t V ↦ mixPath_eq φ ρ aSeq β Nc n k t V, h2⟩

/-- **THE TOWER AND A LADDER WITH ALL THE SYMMETRIES OF THE LATTICE, JOINED BY ONE FIELD AT EVERY
    LEVEL**, for a group with a frame of quaternions; `s` is the plaquette function. -/
theorem tower_joined_to_symmetric_ladder (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hs : ∀ x, φ (star x) = φ x) (hq : QuatFrame φ e Q) (hu : UnitaryHom ρ) (hρ : QuatHom e Q ρ)
    {s : G → ℝ} (hp : ∀ g, s g = φ (ρ g)) (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ) :
    ∃ (F : ℝ × (Link4D (scaleBox4D k fun _ ↦ L) → M) → ℝ)
      (Y : Link4D (scaleBox4D k fun _ ↦ L) → Fin 3 →
        ℝ × (Link4D (scaleBox4D k fun _ ↦ L) → M) → ℝ),
      ContDiff ℝ ∞ F ∧ (CarriesChange e ρ F Y fun _ ↦ 0) ∧
      (∀ V : Link4D (scaleBox4D k fun _ ↦ L) → G,
        towerLevelWeight G s aSeq β (fun _ ↦ L) (k + n) k V =
          Real.exp (-F (1, fun ℓ ↦ ρ (V ℓ)))) ∧
      (∀ t v, MoveInvariant ρ (fun U ↦ F (t, U)) (shiftMove v)) ∧
      (∀ t γ, MoveInvariant ρ (fun U ↦ F (t, U)) (gaugeMove γ)) ∧
      (∀ t τ h, MoveInvariant ρ (fun U ↦ F (t, U)) (permMove τ h)) ∧
      (∀ g h, MoveInvariant ρ (fun U ↦ F (0, U)) (signedMove g h)) ∧
      ∀ V : Link4D (scaleBox4D k fun _ ↦ L) → G,
        F (1, fun ℓ ↦ ρ (V ℓ)) - F (0, fun ℓ ↦ ρ (V ℓ)) =
          ∫ t in (0 : ℝ)..1, fieldDiv e F Y (t, fun ℓ ↦ ρ (V ℓ)) := by
  obtain rfl : s = fun g ↦ φ (ρ g) := funext hp
  obtain ⟨h1, h2, h3⟩ := mixPath_spec hq hρ aSeq β (fun _ ↦ L) n k
  obtain ⟨m1, m2, m3, m4⟩ := mixPath_moves hφ hs hu.inv aSeq β L n k
  refine ⟨mixPath φ ρ aSeq β (fun _ ↦ L) n k, mixFlux φ e ρ aSeq β (fun _ ↦ L) n k, h1, h3,
    fun V ↦ ?_, m1, m2, m3, m4, fun V ↦ ?_⟩
  · rw [h2]
    exact towerLevelWeight_eq_exp_neg_mixPot hq hu aSeq β (fun _ ↦ L) (k + n) n k rfl V
  · rw [h2, h2]
    exact mixPot_sub_eq_integral hq hρ aSeq β (fun _ ↦ L) n k V

end Box

/-! ## Section 9. SU(2) -/

section Su2

theorem su2_trace_comm (x y : Mat2) : reTraceCLM 2 (x * y) = reTraceCLM 2 (y * x) := by
  rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.trace_mul_comm]

theorem su2_trace_star (x : Mat2) : reTraceCLM 2 (star x) = reTraceCLM 2 x := by
  rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
    Complex.star_def, Complex.conj_re]

/-- **THE TOWER OF SU(2) AND A LADDER WITH ALL THE SYMMETRIES OF THE LATTICE, JOINED BY ONE FIELD AT
    EVERY LEVEL.** For sharpnesses `aSeq`, a coupling `β` and a box with the side `L`, at the level
    `k` of the tower of depth `k + n`:
    (1) the weight of the tower is the exponential of minus the smooth potential `F (1, ·)` of the
    ladder of the stapled averages;
    (2) every `F (t, ·)` is unchanged by the shifts, the gauge changes and the permutations of the
    axes, and the potential `F (0, ·)` of the ladder of the means over the reflections by the 384
    signed permutations;
    (3) the change of `F` in `t` is the divergence of one smooth field against it, so that
    `F (1, ·) - F (0, ·)` is its integral over `[0, 1]` at every field of the group. -/
theorem su2_tower_joined_to_symmetric_ladder (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (n k : ℕ) :
    ∃ (F : ℝ × (Link4D (scaleBox4D k fun _ ↦ L) → Mat2) → ℝ)
      (Y : Link4D (scaleBox4D k fun _ ↦ L) → Fin 3 →
        ℝ × (Link4D (scaleBox4D k fun _ ↦ L) → Mat2) → ℝ),
      ContDiff ℝ ∞ F ∧ (CarriesChange su2Dir su2Hom F Y fun _ ↦ 0) ∧
      (∀ V : Link4D (scaleBox4D k fun _ ↦ L) → carrierRange su2Lie,
        towerLevelWeight (carrierRange su2Lie) (matrixPlaq su2Lie) aSeq β (fun _ ↦ L) (k + n) k V =
          Real.exp (-F (1, fun ℓ ↦ su2Hom (V ℓ)))) ∧
      (∀ t v, MoveInvariant su2Hom (fun U ↦ F (t, U)) (shiftMove v)) ∧
      (∀ t γ, MoveInvariant su2Hom (fun U ↦ F (t, U)) (gaugeMove γ)) ∧
      (∀ t τ h, MoveInvariant su2Hom (fun U ↦ F (t, U)) (permMove τ h)) ∧
      (∀ g h, MoveInvariant su2Hom (fun U ↦ F (0, U)) (signedMove g h)) ∧
      ∀ V : Link4D (scaleBox4D k fun _ ↦ L) → carrierRange su2Lie,
        F (1, fun ℓ ↦ su2Hom (V ℓ)) - F (0, fun ℓ ↦ su2Hom (V ℓ)) =
          ∫ t in (0 : ℝ)..1, fieldDiv su2Dir F Y (t, fun ℓ ↦ su2Hom (V ℓ)) :=
  tower_joined_to_symmetric_ladder su2_trace_comm su2_trace_star quatFrame_su2 unitaryHom_su2
    quatHom_su2 su2_plaq_eq aSeq β L n k

end Su2

/-! ## Section 10. The levels on a cubic torus, in the letters of the kernels at the unit field -/

section Gauge

variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] {G : Type*} [Group G]
  {ρ : G →* M}

/-- The value at the inverse of an element whose value is an exponential. -/
theorem hom_inv_exp {h : G} {x : M} (hx : ρ h = NormedSpace.exp x) :
    ρ h⁻¹ = NormedSpace.exp (-x) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  have k1 : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl x).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  have k2 : ρ h⁻¹ * NormedSpace.exp x = 1 := by
    rw [← hx, ← map_mul, inv_mul_cancel, map_one]
  have k3 : ρ h⁻¹ * (NormedSpace.exp x * NormedSpace.exp (-x)) = NormedSpace.exp (-x) := by
    rw [← mul_assoc, k2, one_mul]
  rwa [k1, mul_one] at k3

/-- **A smooth function that the gauge changes leave alone at the fields of the group is a gauge
    function** in the sense of root 2688. -/
theorem gaugeFun_of_moves [StarRing M] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hg : ∀ γ : Site4D N → G, MoveInvariant ρ F (gaugeMove γ)) {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hS : ∀ m, m ∈ S₀ ↔ ∃ g, ρ g = m) (hT : ∀ x ∈ T₀, ∃ g, ρ g = NormedSpace.exp x)
    (hbrk : ∀ x ∈ T₀, ∀ y ∈ T₀, brk x y ∈ T₀) : GaugeFun F S₀ T₀ where
  smooth := hF
  move := fun u hu x hx t ↦ by
    obtain ⟨g, rfl⟩ := (hS u).mp hu
    obtain ⟨h, hh⟩ := hT (t • x) (T₀.smul_mem t hx)
    exact (hS _).mpr ⟨g * h, by rw [map_mul, hh]⟩
  inv := fun U hU ψ hψ r ↦ by
    choose V hV using fun ℓ ↦ (hS (U ℓ)).mp (hU ℓ)
    choose g hgx using fun x ↦ hT (r • ψ x) (T₀.smul_mem r (hψ x))
    have e1 : (fun ℓ ↦ ρ (V ℓ)) = U := funext hV
    have e2 : gaugeExp ψ r U = fun ℓ ↦ ρ ((gaugeMove g).act V ℓ) := funext fun ℓ ↦ by
      change NormedSpace.exp (r • ψ ℓ.1) * U ℓ *
        NormedSpace.exp (-(r • ψ (shiftSite4D ℓ.1 ℓ.2))) =
          ρ (g ℓ.1 * V ℓ * (g (shiftSite4D ℓ.1 ℓ.2))⁻¹)
      rw [map_mul, map_mul, hgx, hV, hom_inv_exp (hgx (shiftSite4D ℓ.1 ℓ.2))]
    rw [e2, hg g V, e1]
  brk_mem := hbrk

end Gauge

section CubeMoves

variable {M : Type} [NormedRing M] {G : Type*} [Group G] {ρ : G →* M} {m : ℕ}

/-- The permutation of the axes on the fields of a cube. -/
theorem permMove_cube (π : Equiv.Perm (Fin 4)) (h : ∀ μ, cube4 m (π μ) = cube4 m μ)
    (U : Link4D (cube4 m) → G) (e : Link4D (cube4 m)) :
    (permMove π h).act U e = U (fun ν ↦ e.1 (π.symm ν), π e.2) :=
  (congrFun (signedMove_act (ofPerm π) h U) e).trans rfl

/-- At the fields with values in the image of the group a function that the shifts leave alone does
    not change under a translation of the links. -/
theorem shift_of_moves {F : (Link4D (cube4 m) → M) → ℝ} {S₀ : Set M}
    (hS : ∀ x, x ∈ S₀ ↔ ∃ g, ρ g = x) (h : ∀ v, MoveInvariant ρ F (shiftMove v))
    (z : Site4D (cube4 m)) {U : Link4D (cube4 m) → M} (hU : ∀ e, U e ∈ S₀) :
    F (fun e ↦ U (e.1 + z, e.2)) = F U := by
  choose V hV using fun e ↦ (hS (U e)).mp (hU e)
  have e1 : (fun e ↦ ρ (V e)) = U := funext hV
  have e2 : (fun e ↦ ρ ((shiftMove (-z)).act V e)) = fun e ↦ U (e.1 + z, e.2) :=
    funext fun e ↦ by
      obtain ⟨x, μ⟩ := e
      change ρ ((shiftMove (-z)).act V (x, μ)) = U (x + z, μ)
      rw [shiftMove_act, sub_neg_eq_add, hV]
  exact (congrArg F e2.symm).trans ((h (-z) V).trans (congrArg F e1))

/-- The same for the permutations of the axes. -/
theorem perm_of_moves {F : (Link4D (cube4 m) → M) → ℝ} {S₀ : Set M}
    (hS : ∀ x, x ∈ S₀ ↔ ∃ g, ρ g = x) (h : ∀ τ h, MoveInvariant ρ F (permMove τ h))
    (π : Equiv.Perm (Fin 4)) {U : Link4D (cube4 m) → M} (hU : ∀ e, U e ∈ S₀) :
    F (fun e ↦ U (fun ν ↦ e.1 (π.symm ν), π e.2)) = F U := by
  choose V hV using fun e ↦ (hS (U e)).mp (hU e)
  have e1 : (fun e ↦ ρ (V e)) = U := funext hV
  have e2 : (fun e ↦ ρ ((permMove π fun _ ↦ rfl).act V e)) =
      fun e ↦ U (fun ν ↦ e.1 (π.symm ν), π e.2) :=
    funext fun e ↦ (congrArg ρ (permMove_cube π (fun _ ↦ rfl) V e)).trans (hV _)
  exact (congrArg F e2.symm).trans ((h π (fun _ ↦ rfl) V).trans (congrArg F e1))

/-- The same for the signed permutations of the axes, at the fields of the group. -/
theorem signed_of_moves {F : (Link4D (cube4 m) → M) → ℝ}
    (h : ∀ g h, MoveInvariant ρ F (signedMove g h)) (g : SignedPerm4)
    (U : Link4D (cube4 m) → G) :
    F (fun e ↦ ρ (actConfIso G g U e)) = F fun e ↦ ρ (U e) := by
  have e2 : (fun e ↦ ρ ((signedMove (N := cube4 m) g fun _ ↦ rfl).act U e)) =
      fun e ↦ ρ (actConfIso G g U e) :=
    funext fun e ↦ congrArg ρ (congrFun (signedMove_act (N := cube4 m) g (fun _ ↦ rfl) U) e)
  exact (congrArg F e2.symm).trans (h g (fun _ ↦ rfl) U)

end CubeMoves

section Cube

/-- The links of a box read as the links of a box with the same sides. -/
def castLink {N N' : Fin 4 → ℕ} (h : N = N') : Link4D N ≃ Link4D N' :=
  Equiv.cast (congrArg Link4D h)

/-- A function of a number and of a matrix field, read on a box with the same sides. -/
def onBox {N N' : Fin 4 → ℕ} (h : N = N') (F : ℝ × (Link4D N → Mat2) → ℝ)
    (x : ℝ × (Link4D N' → Mat2)) : ℝ :=
  F (x.1, fun ℓ ↦ x.2 (castLink h ℓ))

/-- A field of such functions, read on a box with the same sides. -/
def fluxOnBox {N N' : Fin 4 → ℕ} (h : N = N')
    (Y : Link4D N → Fin 3 → ℝ × (Link4D N → Mat2) → ℝ) (ℓ : Link4D N') (i : Fin 3) :
    ℝ × (Link4D N' → Mat2) → ℝ :=
  onBox h (Y ((castLink h).symm ℓ) i)

/-- **POTENTIALS OF SU(2) ON A CUBIC TORUS JOINED BY A FIELD**: the change of `F` in the number `t`
    is the divergence of `Y` against `F`; every `F (t, ·)` is a gauge function and is unchanged at
    the fields of SU(2) by the translations and by the permutations of the axes; and `F (0, ·)` is
    unchanged at the fields of SU(2) by the 384 signed permutations of the axes. -/
structure JoinedOnCube {m : ℕ} [NeZero m] (F : ℝ × (Link4D (cube4 m) → Mat2) → ℝ)
    (Y : Link4D (cube4 m) → Fin 3 → ℝ × (Link4D (cube4 m) → Mat2) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  carries : CarriesChange su2Dir su2Hom F Y fun _ ↦ 0
  gauge : ∀ t, GaugeFun (fun U ↦ F (t, U)) (carrierSet su2Lie)
    (lieTangent (carrierRange su2Lie) (isClosed_carrierRange su2Lie))
  shift : ∀ (t : ℝ) (z : Site4D (cube4 m)) (U : Link4D (cube4 m) → Mat2),
    (∀ e, U e ∈ carrierSet su2Lie) → F (t, fun e ↦ U (e.1 + z, e.2)) = F (t, U)
  perm : ∀ (t : ℝ) (π : Equiv.Perm (Fin 4)) (U : Link4D (cube4 m) → Mat2),
    (∀ e, U e ∈ carrierSet su2Lie) →
      F (t, fun e ↦ U (fun ν ↦ e.1 (π.symm ν), π e.2)) = F (t, U)
  signed : ∀ (g : SignedPerm4) (U : Link4D (cube4 m) → carrierRange su2Lie),
    F (0, fun e ↦ su2Hom (actConfIso (carrierRange su2Lie) g U e)) = F (0, fun e ↦ su2Hom (U e))

/-- The moves of a box with the sides of a cube, in the letters of the cube. -/
theorem joinedOnCube_of_moves {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m : ℕ} [NeZero m]
    (hN : N = cube4 m) {F : ℝ × (Link4D N → Mat2) → ℝ}
    {Y : Link4D N → Fin 3 → ℝ × (Link4D N → Mat2) → ℝ} (h1 : ContDiff ℝ ∞ F)
    (h2 : CarriesChange su2Dir su2Hom F Y fun _ ↦ 0)
    (h3 : ∀ t v, MoveInvariant su2Hom (fun U ↦ F (t, U)) (shiftMove v))
    (h4 : ∀ t γ, MoveInvariant su2Hom (fun U ↦ F (t, U)) (gaugeMove γ))
    (h5 : ∀ t τ h, MoveInvariant su2Hom (fun U ↦ F (t, U)) (permMove τ h))
    (h6 : ∀ g h, MoveInvariant su2Hom (fun U ↦ F (0, U)) (signedMove g h)) :
    JoinedOnCube (onBox hN F) (fluxOnBox hN Y) := by
  subst hN
  change JoinedOnCube F Y
  obtain ⟨hS, hT, hbrk⟩ := carrier_letters su2Lie
  exact ⟨h1, h2, fun t ↦ gaugeFun_of_moves (ρ := su2Hom)
    (h1.comp (contDiff_const.prodMk contDiff_id)) (h4 t) hS hT hbrk,
    fun t z _ hU ↦ shift_of_moves (ρ := su2Hom) hS (h3 t) z hU,
    fun t π _ hU ↦ perm_of_moves (ρ := su2Hom) hS (h5 t) π hU,
    fun g U ↦ signed_of_moves (ρ := su2Hom) h6 g U⟩

set_option maxHeartbeats 1000000 in
-- the matrices of the frame carry two paths to one norm, and every hypothesis is read on both
/-- **THE TOWER OF SU(2) AND ITS LADDER WITH THE SYMMETRIES OF THE LATTICE, JOINED ON THE CUBIC
    TORUS OF EVERY LEVEL**: for the level `k` over the cube of the side `L`, with the side `m`, the
    path of the potentials and its field have every property of `JoinedOnCube`. -/
theorem su2_mixPath_joinedOnCube (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ) {m : ℕ}
    [NeZero m] (hm : scaleBox4D k (fun _ ↦ L) = cube4 m) :
    JoinedOnCube (onBox hm (mixPath (reTraceCLM 2) su2Hom aSeq β (fun _ ↦ L) n k))
      (fluxOnBox hm (mixFlux (reTraceCLM 2) su2Dir su2Hom aSeq β (fun _ ↦ L) n k)) := by
  obtain ⟨h1, -, h3⟩ := mixPath_spec quatFrame_su2 quatHom_su2 aSeq β (fun _ ↦ L) n k
  obtain ⟨m1, m2, m3, m4⟩ :=
    mixPath_moves su2_trace_comm su2_trace_star unitaryHom_su2.inv aSeq β L n k
  exact joinedOnCube_of_moves hm h1 h3 m1 m2 m3 m4

/-- **The weight of the level `k` of the tower of depth `k + n`** at a field `V` of the cube is the
    exponential of minus the value of the path at the share one. -/
theorem su2_towerLevelWeight_onCube (aSeq : ℕ → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (n k : ℕ) {m : ℕ}
    (hm : scaleBox4D k (fun _ ↦ L) = cube4 m) (V : Link4D (cube4 m) → carrierRange su2Lie) :
    towerLevelWeight (carrierRange su2Lie) (matrixPlaq su2Lie) aSeq β (fun _ ↦ L) (k + n) k
        (fun e ↦ V (castLink hm e)) =
      Real.exp (-onBox hm (mixPath (reTraceCLM 2) su2Hom aSeq β (fun _ ↦ L) n k)
        (1, fun e ↦ su2Hom (V e))) := by
  have h2 := (mixPath_spec quatFrame_su2 quatHom_su2 aSeq β (fun _ ↦ L) n k).2.1 1
    fun ℓ ↦ su2Hom (V (castLink hm ℓ))
  change _ = Real.exp (-mixPath (reTraceCLM 2) su2Hom aSeq β (fun _ ↦ L) n k
    (1, fun ℓ ↦ su2Hom (V (castLink hm ℓ))))
  rw [h2]
  exact towerLevelWeight_eq_exp_neg_mixPot quatFrame_su2 unitaryHom_su2 aSeq β (fun _ ↦ L)
    (k + n) n k rfl fun e ↦ V (castLink hm e)

end Cube

end

end Aperanton.LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D
