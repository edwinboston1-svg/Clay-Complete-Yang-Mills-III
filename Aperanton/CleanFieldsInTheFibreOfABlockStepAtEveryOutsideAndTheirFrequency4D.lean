/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HealingOfAStepAtEveryOutsideFromTheCleaningBoundOfItsFineWeight4D
import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Clean fields in the fibre of a block step at every outside, and their frequency

Namespace `Aperanton.CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D`.

## What it binds

The step of root 2860: a fine field `U` on the links, a coarse field `V` on the links of the lattice
of the blocks, the law of the links of a set `S` with the density `kernel (U, V) W U` given `V` and
the links off `S`; `cellEnergy R V z U`, the sum of the deficits of the 96 plaquettes based in the
block of `z` and of the four outgoing coarse links from the corner paths; `coarseSize R V z`, the
deficits of these four coarse links from the unit; the tree gauge, `U t = 1` at the tree links of
the blocks. THE CLEAN EVENT OF A CELL is `cellEnergy R V z U < e₀`; the links of `S` move, all
others are frozen.

## What it holds

1. ONE MOVABLE LINK (`oneLinkField`, `oneLinkField_zero`, `oneLinkField_ne`, `oneLinkField_off`,
   `plaquette_ahead`, `plaquette_behind`, `oneLink_pair_deficits`, `oneLinkField_tree`,
   `su2_charPlaq_mul_negOne_inv`, `eq_oneLinkField`, `sixPlaq`, `sixPlaq_injective`,
   `sixPlaq_mem`, `oneLink_cellEnergy_ge`): the frozen links are in the tree gauge, with a value `c`
   that turns the sign of the character at three links. The six plaquettes at the movable link have
   together the deficit `6 d` at every value of it, and all six are based in one block: the clean
   event of that cell is empty for every `e₀ ≤ 6 d`, at every coarse field.
2. THE LINKS OF THE BLOCKS WITHIN THE DISTANCE ONE OF THE CELL MOVE (`patch_unit_eq_one`,
   `cellEnergy_unit_eq_coarseSize`): at EVERY outside in the tree gauge the fibre holds a field
   whose cell has the energy `coarseSize R V z`, so the clean event is met whenever the coarse field
   has at the cell a size below `e₀`. The two fibres of one outside of SU(2) side by side
   (`su2_oneLink_against_ball`): the links that carry `-1` in 1 belong to the block of the cell and
   move in the second fibre. A coarse plaquette of a deficit greater than `88 e` has no fine field
   above it with the energy `e` in its three cells, however many links move (`coarse_plaqDef_le`,
   `no_clean_field_above_a_rough_plaquette`).
3. A POSITIVE INFIMUM OVER ALL OUTSIDES, BY COMPACTNESS (`exists_pos_le_measureReal`,
   `exists_pos_le_ratio`, `continuous_cellEnergy_pair`, `outsides`, `isCompact_outsides`,
   `exists_uniform_clean_mean`): a strict continuous event that is met at every point of a compact
   class has masses with a positive infimum, and so has its share under a law with a continuous
   positive density. The outsides of a cell are a closed class: a coarse field of size at most
   `τ < e₀` at the cell and any fine field in the tree gauge. So the clean event has a positive
   infimum over them, at a fixed torus, sharpness and weight.
4. THE FREQUENCY (`tendsto_pow_mul_exp`, `exists_clean_frequency`): for a weight with the cleaning
   bound of root 2860 and the links of the blocks within the distance `k₀` moving, the clean event
   has at every outside at least the frequency `1 - q`, for every `q > 0`, once the sharpness is at
   least a number `κ₀` that reads neither the torus nor the weight nor the outside.

## The names that this module holds

`oneLinkField`; `oneLinkField_zero`; `oneLinkField_ne`; `oneLinkField_off`; `plaquette_ahead`;
`plaquette_behind`; `oneLink_pair_deficits`; `oneLinkField_tree`; `su2_charPlaq_mul_negOne_inv`;
`eq_oneLinkField`; `sixPlaq`; `sixPlaq_injective`; `sixPlaq_mem`; `oneLink_cellEnergy_ge`;
`patch_unit_eq_one`; `cellEnergy_unit_eq_coarseSize`; `coarse_plaqDef_le`;
`no_clean_field_above_a_rough_plaquette`; `su2_oneLink_against_ball`; `exists_pos_le_measureReal`;
`exists_pos_le_ratio`; `continuous_cellEnergy_pair`; `outsides`; `isCompact_outsides`;
`exists_uniform_clean_mean`; `tendsto_pow_mul_exp`; `exists_clean_frequency`.

## The domain of the statement

1: every group with a unitary representation and an element that turns the sign of its character,
SU(2) with `-1` among them; every torus of blocks. 2: every group with a unitary representation. 3:
every compact group with a second countable Hausdorff topology, every kernel function, every
continuous positive fine weight. 4: every compact connected simple Lie group with its carrier.

## The proof

1: the plaquette ahead of the link in a plane `(0, ν)` is `g c⁻¹` and the one behind it `g⁻¹`, with
opposite characters. 2: a plaquette based in the block of the cell reads links of the blocks within
the distance one alone, and these are the unit, by the gauge or by the choice of the field. 3: near
a point of the class one open set of inside fields serves for all points, and finitely many such
neighbourhoods cover the class. 4: the bound of root 2860 is a power of the sharpness times an
exponential of minus the sharpness.

## The constants at the values the hypotheses force

THE THRESHOLD: root 2860 asks the weighted size of the coarse field below
`τ₀ = a₀ e₀ / (2064 Λ₁)`, at `a₀ = 1 / 1024`, `ρ = 1 / 2` and Wilson's weight `Λ₁ = 6151` and
`τ₀ = 7.7 10^(-11) e₀`: in the domain of 4 the hypothesis `τ < e₀` of 3 holds with much room. THE
COST: at the same values the depth of 4 is `k₀ = 10^15.5` blocks at `e₀ = 1`, and the bound falls
below one from the sharpness `10^72` on. AGAINST THE QUANTITY IT IS USED WITH: the infimum of 3 is
at most of the order of `exp (- κ D)`, `D` the oscillation of the energy of the movable links, and
falls to zero with the sharpness, while a chain of steps asks the share of the fields that are NOT
clean to be small: that is 4, whose links move to the depth `k₀`.

## The row

Root 2761 (1) bounds an event by a cleaning on a region the field chooses: the resampling of the
region from fixed balls is a probability kernel from the event into the clean fields, and
`∑ 1 / m ^ #(R j)` bounds the mass of its image against the reference law. Root 2860 has the event
`e₀ ≤ cellEnergy` of a cell with it. Root 927 has the bound of a coarse plaquette by its cells. Here
stand the event of the clean fields itself, the outside at which one movable link does not meet it,
and the infimum over the closed class of the outsides.

## The controls

With `e₀ ≤ coarseSize` the field of 2 is not clean. With one movable link the share of the clean
event is zero at the outside of 1. With the class of the outsides not closed the infimum can be zero
although each outside has a clean field. The forged claim has `0 e` in the place of `88 e` for a
coarse plaquette; every coarse field with a plaquette of a positive deficit refutes it, with `e` the
largest energy of the three cells at the unit fine field.

## The field it works towards

The clean collars of the levels of a ladder (`RareRuns.dirty` of the module
ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D): the share of the fields of a
level that are not clean, from every near field, whatever it is elsewhere; for the four-point member
and the moment clause of the second premise of the end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D

open MeasureTheory Filter Topology Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.KoteckyPreissSymanzikDress4D (cellPlaqFinset)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D
  fineBlock4D_blockSite4D)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
  (fineBlock4D_shiftSite4D_siteInfDist_le_one)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit pairDeficit_nonneg
  fineBlock4D_of_mem_cellPlaqFinset)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_pos
  patchLinks_of_neg)
open Aperanton.OneRungFourPointRatioEnlargement4D (stepSetIntegral continuous_patchLinks_pair)
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D (plaqFourLinks)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_add stepSetCondExpectW_const)
open Aperanton.CleaningOnABallTheFieldChooses4D (stepSetIntegral_zero_eq)
open Aperanton.HealingOfAStepFromTheCleaningBound4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D (coarsePlaquette_deficit_le_of_cell)
open Aperanton.OneLoopBackgroundDetShift4D (not_mem_treeLinkFinset_of_exit)

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. One movable link: an outside at which no value of the link is clean -/

section OneLink

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}

private lemma shift_ne (y : Site4D N) {ν : Fin 4} (h : 1 < N ν) : shiftSite4D y ν ≠ y := by
  intro e
  have k := congrFun e ν
  unfold shiftSite4D at k
  rw [Function.update_self] at k
  have : Fact (1 < N ν) := ⟨h⟩
  exact one_ne_zero (add_eq_left.mp k)

private lemma shift_ne_shift (y : Site4D N) {ν : Fin 4} (hν : (0 : Fin 4) < ν) (h : 1 < N ν) :
    shiftSite4D y 0 ≠ shiftSite4D y ν := by
  intro e
  have k := congrFun e ν
  unfold shiftSite4D at k
  rw [Function.update_of_ne hν.ne', Function.update_self] at k
  have : Fact (1 < N ν) := ⟨h⟩
  exact one_ne_zero (left_eq_add.mp k)

open Classical in
/-- **(1) `oneLinkField`.** THE FIELD WITH ONE MOVABLE LINK: the value `g` at the link `(x, 0)`,
    the value `c` at the links `(x, 1)`, `(x, 2)`, `(x, 3)`, the unit at every other link. -/
def oneLinkField (c g : G) (x : Site4D N) : Link4D N → G := fun e ↦
  if e.1 = x then if e.2 = 0 then g else c else 1

theorem oneLinkField_zero (c g : G) (x : Site4D N) : oneLinkField c g x (x, 0) = g := by
  unfold oneLinkField
  simp

theorem oneLinkField_ne (c g : G) (x : Site4D N) {μ : Fin 4} (hμ : μ ≠ 0) :
    oneLinkField c g x (x, μ) = c := by
  unfold oneLinkField
  simp [hμ]

theorem oneLinkField_off (c g : G) {x y : Site4D N} (hy : y ≠ x) (μ : Fin 4) :
    oneLinkField c g x (y, μ) = 1 := by
  unfold oneLinkField
  simp [hy]

/-- The plaquette ahead of the link in the plane `(0, ν)`. -/
theorem plaquette_ahead (c g : G) (x : Site4D N) {ν : Fin 4} (hν : (0 : Fin 4) < ν)
    (h0 : 1 < N 0) (h1 : 1 < N ν) :
    plaquetteHolonomy4D (oneLinkField c g x) (x, ⟨(0, ν), hν⟩) = g * c⁻¹ := by
  change oneLinkField c g x (x, 0) * oneLinkField c g x (shiftSite4D x 0, ν) *
    (oneLinkField c g x (shiftSite4D x ν, 0))⁻¹ * (oneLinkField c g x (x, ν))⁻¹ = _
  rw [oneLinkField_zero, oneLinkField_off c g (shift_ne x h0), oneLinkField_off c g (shift_ne x h1),
    oneLinkField_ne c g x hν.ne']
  simp

/-- The plaquette behind the link in the plane `(0, ν)`. -/
theorem plaquette_behind (c g : G) (y : Site4D N) {ν : Fin 4} (hν : (0 : Fin 4) < ν)
    (h1 : 1 < N ν) :
    plaquetteHolonomy4D (oneLinkField c g (shiftSite4D y ν)) (y, ⟨(0, ν), hν⟩) = g⁻¹ := by
  change oneLinkField c g (shiftSite4D y ν) (y, 0) *
    oneLinkField c g (shiftSite4D y ν) (shiftSite4D y 0, ν) *
    (oneLinkField c g (shiftSite4D y ν) (shiftSite4D y ν, 0))⁻¹ *
    (oneLinkField c g (shiftSite4D y ν) (y, ν))⁻¹ = _
  rw [oneLinkField_zero, oneLinkField_off c g (shift_ne y h1).symm,
    oneLinkField_off c g (shift_ne_shift y hν h1), oneLinkField_off c g (shift_ne y h1).symm]
  simp

/-- **(1) `oneLink_pair_deficits`.** AT EVERY VALUE `g` OF THE LINK the two plaquettes at the link
    in a plane `(0, ν)` have together the deficit `2 d`, when `c` turns the sign of the
    character. -/
theorem oneLink_pair_deficits (R : ContUnitaryRep G d) {c : G}
    (hc : ∀ g, charPlaq G R (g * c⁻¹) = -charPlaq G R g) (g : G) (y : Site4D N) {ν : Fin 4}
    (hν : (0 : Fin 4) < ν) (h0 : 1 < N 0) (h1 : 1 < N ν) :
    plaqDef R (oneLinkField c g (shiftSite4D y ν)) (shiftSite4D y ν, ⟨(0, ν), hν⟩) +
      plaqDef R (oneLinkField c g (shiftSite4D y ν)) (y, ⟨(0, ν), hν⟩) = 2 * d := by
  unfold plaqDef
  rw [plaquette_ahead c g _ hν h0 h1, plaquette_behind c g y hν h1, hc, charPlaq_inv G R g]
  ring

/-- The outside of the movable link is in the tree gauge of the blocks, when the link leaves a
    block at its last corner. -/
theorem oneLinkField_tree {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (c g : G) (z : Site4D Nc) {t : Link4D Nf}
    (ht : t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    oneLinkField c g (blockSite4D (Nf := Nf) z fun _ ↦ true) t = 1 := by
  refine oneLinkField_off c g (y := t.1) (fun h ↦ ?_) t.2
  have k := not_mem_treeLinkFinset_of_exit (Nf := Nf) hNf z (ξ := fun _ ↦ true) (μ := t.2) rfl
  rw [← h] at k
  exact k ht

/-- The central element `-1` of SU(2) turns the sign of the character. -/
theorem su2_charPlaq_mul_negOne_inv (g : SU2Group) :
    charPlaq SU2Group su2FundRep (g * Aperanton.ClayYangMillsDefs.su2NegOne⁻¹) =
      -charPlaq SU2Group su2FundRep g := by
  have h1 : (Aperanton.ClayYangMillsDefs.su2NegOne)⁻¹ = Aperanton.ClayYangMillsDefs.su2NegOne :=
    inv_eq_of_mul_eq_one_right Aperanton.CentreFluxSU2Sectors4D.su2NegOne_mul_self
  rw [h1, Subgroup.mem_center_iff.mp Aperanton.CentreFluxSU2Sectors4D.su2NegOne_mem_center g,
    Aperanton.CentreFluxSU2Sectors4D.charPlaq_negOne_mul]

/-- A field that agrees with the outside off the movable link is the field with its value there. -/
theorem eq_oneLinkField {c : G} {x : Site4D N} {U : Link4D N → G}
    (hU : ∀ e, e ≠ (x, 0) → U e = oneLinkField c 1 x e) : U = oneLinkField c (U (x, 0)) x := by
  funext e
  by_cases he : e = (x, 0)
  · rw [he, oneLinkField_zero]
  · rw [hU e he]
    by_cases h1 : e.1 = x
    · have h2 : e.2 ≠ 0 := fun h2 ↦ he (Prod.ext h1 h2)
      have h3 : e = (x, e.2) := Prod.ext h1 rfl
      rw [h3, oneLinkField_ne _ _ x h2, oneLinkField_ne _ _ x h2]
    · have h3 : e = (e.1, e.2) := rfl
      rw [h3, oneLinkField_off _ _ h1, oneLinkField_off _ _ h1]

end OneLink

section OneLinkCell

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nc μ)] in
private lemma shift_corner (z : Site4D Nc) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) z (Function.update (fun _ ↦ true) ν false)) ν =
      blockSite4D (Nf := Nf) z fun _ ↦ true := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

/-- **(1) `sixPlaq`.** THE SIX PLAQUETTES AT THE LINK in the direction `0` that leaves the block of
    `z` at its last corner: ahead of it and behind it in each of the planes `(0, ν)`. All six are
    based in the block of `z`. -/
def sixPlaq (Nf : Fin 4 → ℕ) (z : Site4D Nc) (i : Fin 3 × Bool) : Plaquette4D Nf :=
  (blockSite4D (Nf := Nf) z
    (if i.2 = true then fun _ ↦ true else Function.update (fun _ ↦ true) i.1.succ false),
    ⟨(0, i.1.succ), Fin.succ_pos i.1⟩)

theorem sixPlaq_injective (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) :
    Function.Injective (sixPlaq Nf z) := by
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  have h1 : i.succ = j.succ := congrArg (fun p : Plaquette4D Nf ↦ p.2.1.2) h
  obtain rfl : i = j := Fin.succ_injective 3 h1
  have h3 : blockSiteEquiv hNf (z, if b = true then fun _ ↦ true else
      Function.update (fun _ ↦ true) i.succ false) = blockSiteEquiv hNf (z,
        if b' = true then fun _ ↦ true else Function.update (fun _ ↦ true) i.succ false) :=
    congrArg Prod.fst h
  have h4 := congrFun (congrArg Prod.snd ((blockSiteEquiv hNf).injective h3)) i.succ
  cases b <;> cases b' <;> simp_all

theorem sixPlaq_mem (z : Site4D Nc) (i : Fin 3 × Bool) :
    sixPlaq Nf z i ∈ cellPlaqFinset (Nf := Nf) z :=
  Finset.mem_image.mpr ⟨(_, ⟨(0, i.1.succ), Fin.succ_pos i.1⟩), Finset.mem_univ _, rfl⟩

/-- **(1) `oneLink_cellEnergy_ge`.** WITH ONE MOVABLE LINK THE CELL IS NEVER CLEAN. All other links
    are frozen: `c` at the three other links that leave the block at its last corner, the unit
    elsewhere. At every value of the link and at every coarse field the energy of the cell is at
    least `6 d`, the sum of the deficits of the six plaquettes at the link. -/
theorem oneLink_cellEnergy_ge (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (R : ContUnitaryRep G d) {c : G}
    (hc : ∀ g, charPlaq G R (g * c⁻¹) = -charPlaq G R g) (g : G) (V : Link4D Nc → G)
    (z : Site4D Nc) :
    6 * (d : ℝ) ≤ cellEnergy R V z (oneLinkField c g (blockSite4D (Nf := Nf) z fun _ ↦ true)) := by
  classical
  have hN : ∀ μ, 1 < Nf μ := fun μ ↦ by
    have := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
    rw [hNf μ]
    omega
  obtain ⟨U, hU⟩ : ∃ U, U = oneLinkField c g (blockSite4D (Nf := Nf) z fun _ ↦ true) := ⟨_, rfl⟩
  have hpair : ∀ i : Fin 3, plaqDef R U (sixPlaq Nf z (i, true)) +
      plaqDef R U (sixPlaq Nf z (i, false)) = 2 * d := fun i ↦ by
    have k := oneLink_pair_deficits R hc g
      (blockSite4D (Nf := Nf) z (Function.update (fun _ ↦ true) i.succ false)) (Fin.succ_pos i)
      (hN 0) (hN i.succ)
    rw [shift_corner z i.succ, ← hU] at k
    exact k
  have h1 : ∑ i : Fin 3 × Bool, plaqDef R U (sixPlaq Nf z i) = 6 * d := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hpair]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ i : Fin 3 × Bool, plaqDef R U (sixPlaq Nf z i) ≤
      ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q := by
    rw [← Finset.sum_image (f := fun q ↦ plaqDef R U q) (g := sixPlaq Nf z)
      fun a _ b _ h ↦ sixPlaq_injective hNf z h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun q _ _ ↦ plaqDef_nonneg R U q
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact sixPlaq_mem z i
  have h3 : 0 ≤ ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D z) μ) (V (z, μ)) :=
    Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg _ _ _
  rw [← hU]
  unfold cellEnergy
  linarith

end OneLinkCell

/-! ## Section 2. The links of the blocks about a cell: a clean field at every outside -/

section Fibre

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [TopologicalSpace G] in
/-- With the unit at the movable links, every link of the blocks within the distance one of `z₀`
    is the unit, whatever the other links are. -/
theorem patch_unit_eq_one (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z₀ : Site4D Nc}
    {S : Link4D Nf → Prop} [DecidablePred S]
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ 1) e → S e) {U : Link4D Nf → G}
    (hU : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) {e : Link4D Nf}
    (he : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1) :
    patchLinks S (fun _ ↦ (1 : G)) U e = 1 := by
  by_cases h : S e
  · exact patchLinks_of_pos S _ U h
  · rw [patchLinks_of_neg S _ U h]
    refine hU e ?_
    by_contra ht
    exact h (hS e ⟨ht, mem_ball.mpr he⟩)

/-- **(2) `cellEnergy_unit_eq_coarseSize`.** AT EVERY OUTSIDE THE FIBRE HOLDS A FIELD WHOSE CELL
    HAS THE ENERGY OF THE COARSE FIELD ALONE. The movable links hold the non-tree links of the
    blocks within the distance one of `z₀`; the other links are in the tree gauge and have any
    values. With the unit at the movable links the energy of the cell `z₀` is the size of the
    coarse field at `z₀`. -/
theorem cellEnergy_unit_eq_coarseSize (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (R : ContUnitaryRep G d) (Vc : Link4D Nc → G) {z₀ : Site4D Nc} {S : Link4D Nf → Prop}
    [DecidablePred S] (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ 1) e → S e)
    {U : Link4D Nf → G} (hU : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) :
    cellEnergy R Vc z₀ (patchLinks S (fun _ ↦ (1 : G)) U) = coarseSize R Vc z₀ := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = patchLinks S (fun _ ↦ (1 : G)) U := ⟨_, rfl⟩
  have h1 : ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → Y e = 1 := fun e he ↦ by
    rw [hY]
    exact patch_unit_eq_one hNf hS hU he
  rw [← hY]
  have h2 : ∀ (y : Site4D Nf) (μ ρ : Fin 4), fineBlock4D hNf y = z₀ →
      Y (y, μ) = 1 ∧ Y (shiftSite4D y ρ, μ) = 1 := fun y μ ρ hy ↦ by
    refine ⟨h1 _ ?_, h1 _ ?_⟩
    · change siteInfDist z₀ (fineBlock4D hNf y) ≤ 1
      rw [hy, siteInfDist_self]
      exact zero_le_one
    · have k := (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf y ρ).2
      rw [hy] at k
      exact k
  have e1 : ∑ q ∈ cellPlaqFinset (Nf := Nf) z₀, plaqDef R Y q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hb := fineBlock4D_of_mem_cellPlaqFinset hNf hq
    have k : plaquetteHolonomy4D Y q = 1 := by
      change Y (q.1, q.2.1.1) * Y (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
        (Y (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹ * (Y (q.1, q.2.1.2))⁻¹ = 1
      rw [(h2 q.1 q.2.1.1 0 hb).1, (h2 q.1 q.2.1.2 q.2.1.1 hb).2, (h2 q.1 q.2.1.1 q.2.1.2 hb).2,
        (h2 q.1 q.2.1.2 0 hb).1]
      simp
    unfold plaqDef
    rw [k, charPlaq_one_dim R, sub_self]
  have hb : fineBlock4D hNf (dblSite4D (Nf := Nf) z₀) = z₀ := by
    rw [← blockSite4D_zeroParity]
    exact fineBlock4D_blockSite4D hNf z₀ _
  unfold cellEnergy coarseSize
  rw [e1, zero_add]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  unfold longTwoStep
  rw [(h2 _ μ μ hb).1, (h2 _ μ μ hb).2, mul_one]

omit [∀ μ, NeZero (Nf μ)] in
/-- **(2) `coarse_plaqDef_le`.** A COARSE PLAQUETTE IS SEEN BY THE ENERGIES OF ITS THREE CELLS, at
    every fine field: when they are at most `e` its deficit is at most `88 e`. -/
theorem coarse_plaqDef_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (R : ContUnitaryRep G d)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) (p : Plaquette4D Nc) {e : ℝ}
    (h1 : cellEnergy R Vc p.1 U ≤ e) (h2 : cellEnergy R Vc (shiftSite4D p.1 p.2.1.1) U ≤ e)
    (h3 : cellEnergy R Vc (shiftSite4D p.1 p.2.1.2) U ≤ e) : plaqDef R Vc p ≤ 88 * e := by
  have hwire : ∀ z : Site4D Nc, cellEnergy R Vc z U ≤ e → ∀ μ : Fin 4,
      pairDeficit R (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)) ≤ e := fun z hz μ ↦ by
    have k1 := Finset.single_le_sum
      (f := fun μ : Fin 4 ↦ pairDeficit R (longTwoStep U (dblSite4D z) μ) (Vc (z, μ)))
      (fun _ _ ↦ pairDeficit_nonneg _ _ _) (Finset.mem_univ μ)
    have k2 : 0 ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) z, plaqDef R U q :=
      Finset.sum_nonneg fun q _ ↦ plaqDef_nonneg R U q
    unfold cellEnergy at hz
    linarith
  have hplaq : ∀ q ∈ cellPlaqFinset (Nf := Nf) p.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ e := fun q hq ↦ by
    have k1 : plaqDef R U q ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) p.1, plaqDef R U q :=
      Finset.single_le_sum (fun q _ ↦ plaqDef_nonneg R U q) hq
    have k2 : 0 ≤ ∑ μ : Fin 4, pairDeficit R (longTwoStep U (dblSite4D p.1) μ) (Vc (p.1, μ)) :=
      Finset.sum_nonneg fun _ _ ↦ pairDeficit_nonneg _ _ _
    unfold cellEnergy at h1
    exact k1.trans (by linarith)
  have k := coarsePlaquette_deficit_le_of_cell R hNf p hplaq (hwire _ h1 _) (hwire _ h2 _)
    (hwire _ h3 _) (hwire _ h1 _)
  unfold plaqDef
  linarith

omit [∀ μ, NeZero (Nf μ)] in
/-- **(2) `no_clean_field_above_a_rough_plaquette`.** ABOVE A COARSE PLAQUETTE OF A DEFICIT GREATER
    THAN `88 e` NO FINE FIELD IS CLEAN in its three cells, however many links move. -/
theorem no_clean_field_above_a_rough_plaquette (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (R : ContUnitaryRep G d) {Vc : Link4D Nc → G} {p : Plaquette4D Nc} {e : ℝ}
    (hbig : 88 * e < plaqDef R Vc p) (U : Link4D Nf → G) :
    e < cellEnergy R Vc p.1 U ∨ e < cellEnergy R Vc (shiftSite4D p.1 p.2.1.1) U ∨
      e < cellEnergy R Vc (shiftSite4D p.1 p.2.1.2) U := by
  by_contra hcon
  push Not at hcon
  exact absurd (coarse_plaqDef_le hNf R Vc U p hcon.1 hcon.2.1 hcon.2.2) (not_le.mpr hbig)

/-- **(2) `su2_oneLink_against_ball`.** THE TWO FIBRES OF ONE OUTSIDE, for SU(2) and any cell
    `z`. The outside is in the tree gauge, with `-1` at three links that leave the block of `z`.
    ONE MOVABLE LINK: at every value of it and at every coarse field the cell has at least the
    energy `12`. THE LINKS OF THE BLOCKS ABOUT THE CELL MOVE: the three links with the value `-1`
    are among them, and the fibre holds a field whose cell has the energy of the coarse field
    alone. -/
theorem su2_oneLink_against_ball (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) :
    ∃ U₀ : Link4D Nf → SU2Group,
      (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U₀ t = 1) ∧
      (∀ (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
        (∀ e, e ≠ (blockSite4D (Nf := Nf) z (fun _ ↦ true), 0) → U e = U₀ e) →
          12 ≤ cellEnergy su2FundRep V z U) ∧
      ∀ (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z 1) e → S e) →
        ∀ V : Link4D Nc → SU2Group, ∃ U : Link4D Nf → SU2Group,
          (∀ e, ¬ S e → U e = U₀ e) ∧ cellEnergy su2FundRep V z U = coarseSize su2FundRep V z := by
  refine ⟨oneLinkField Aperanton.ClayYangMillsDefs.su2NegOne 1
    (blockSite4D (Nf := Nf) z fun _ ↦ true), fun t ht ↦ oneLinkField_tree hNf _ _ z ht,
    fun V U hU ↦ ?_, fun S _ hS V ↦ ⟨patchLinks S (fun _ ↦ 1) _, fun e he ↦
      patchLinks_of_neg S _ _ he, cellEnergy_unit_eq_coarseSize hNf su2FundRep V hS fun t ht ↦
        oneLinkField_tree hNf _ _ z ht⟩⟩
  rw [eq_oneLinkField hU]
  refine le_trans ?_ (oneLink_cellEnergy_ge hNf su2FundRep su2_charPlaq_mul_negOne_inv _ V z)
  norm_num

end Fibre

/-! ## Section 3. A positive infimum over all outsides, by compactness -/

section Compact

variable {Ω X : Type*} [TopologicalSpace Ω] [TopologicalSpace X] [MeasurableSpace X]

/-- **(3) `exists_pos_le_measureReal`.** FEASIBLE AT EVERY POINT OF A COMPACT SET, UNIFORM IN MASS:
    `F` continuous, `K` compact, and at every point of `K` some `x` with `F < ε`. Then the open sets
    `{x | F (w, x) < ε}` have a common positive lower bound of their masses, for a finite measure
    that charges the open sets. -/
theorem exists_pos_le_measureReal (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : Set Ω} (hK : IsCompact K) {F : Ω × X → ℝ} (hF : Continuous F) {ε : ℝ}
    (hfeas : ∀ w ∈ K, ∃ x, F (w, x) < ε) :
    ∃ b, 0 < b ∧ ∀ w ∈ K, b ≤ μ.real {x | F (w, x) < ε} := by
  refine hK.induction_on (p := fun s ↦ ∃ b, 0 < b ∧ ∀ w ∈ s, b ≤ μ.real {x | F (w, x) < ε})
    ⟨1, one_pos, fun w hw ↦ absurd hw (Set.notMem_empty w)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨b, hb, h⟩
    exact ⟨b, hb, fun w hw ↦ h w (hst hw)⟩
  · rintro s t ⟨b, hb, h⟩ ⟨b', hb', h'⟩
    refine ⟨min b b', lt_min hb hb', fun w hw ↦ ?_⟩
    rcases hw with hw | hw
    · exact (min_le_left _ _).trans (h w hw)
    · exact (min_le_right _ _).trans (h' w hw)
  · intro w hw
    obtain ⟨x, hx⟩ := hfeas w hw
    obtain ⟨A, B, hA, hwA, hB, hxB, hAB⟩ :=
      mem_nhds_prod_iff'.mp ((isOpen_lt hF continuous_const).mem_nhds hx)
    refine ⟨A, mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hwA), μ.real B, ?_, fun w' hw' ↦ ?_⟩
    · exact ENNReal.toReal_pos (hB.measure_pos μ ⟨x, hxB⟩).ne' (measure_ne_top μ B)
    · exact measureReal_mono fun y hy ↦ hAB (Set.mk_mem_prod hw' hy)

/-- **(3) `exists_pos_le_ratio`.** The same for the law with a continuous positive density `D`,
    normalized at every point: the share of the open sets has a positive lower bound. It falls with
    the oscillation of the density. -/
theorem exists_pos_le_ratio [CompactSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {K : Set Ω} (hK : IsCompact K)
    {F : Ω × X → ℝ} (hF : Continuous F) {ε : ℝ} (hfeas : ∀ w ∈ K, ∃ x, F (w, x) < ε)
    {D : Ω × X → ℝ} (hD : Continuous D) (hD0 : ∀ p, 0 < D p) :
    ∃ b, 0 < b ∧ ∀ w ∈ K, b ≤
      (∫ x, D (w, x) * {x | F (w, x) < ε}.indicator (fun _ ↦ 1) x ∂μ) / ∫ x, D (w, x) ∂μ := by
  obtain ⟨b, hb, h⟩ := exists_pos_le_measureReal μ hK hF hfeas
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    hD.continuousOn
  obtain ⟨M', hM'⟩ := (hK.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    (hD.inv₀ fun p ↦ (hD0 p).ne').continuousOn
  obtain ⟨M₁, h1M, h1⟩ : ∃ M₁, M ≤ M₁ ∧ 0 < M₁ :=
    ⟨max M 1, le_max_left _ _, lt_max_of_lt_right one_pos⟩
  obtain ⟨M₂, h2M, h2⟩ : ∃ M₂, M' ≤ M₂ ∧ 0 < M₂ :=
    ⟨max M' 1, le_max_left _ _, lt_max_of_lt_right one_pos⟩
  refine ⟨b / (M₂ * M₁), by positivity, fun w hw ↦ ?_⟩
  have hup : ∀ x, D (w, x) ≤ M₁ := fun x ↦
    ((Real.le_norm_self _).trans (hM (w, x) ⟨hw, Set.mem_univ x⟩)).trans h1M
  have hlo : ∀ x, 1 / M₂ ≤ D (w, x) := fun x ↦ by
    have k : (D (w, x))⁻¹ ≤ M₂ :=
      ((Real.le_norm_self _).trans (hM' (w, x) ⟨hw, Set.mem_univ x⟩)).trans h2M
    rw [one_div]
    exact inv_le_of_inv_le₀ (hD0 _) k
  have hc : Continuous fun x ↦ D (w, x) := hD.comp (continuous_const.prodMk continuous_id)
  have hFc : Continuous fun x ↦ F (w, x) := hF.comp (continuous_const.prodMk continuous_id)
  have hCm : MeasurableSet {x | F (w, x) < ε} := (isOpen_lt hFc continuous_const).measurableSet
  have hDi : Integrable (fun x ↦ D (w, x)) μ :=
    Integrable.of_bound hc.aestronglyMeasurable M₁ (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hD0 _)]
      exact hup x)
  have hZ : 0 < ∫ x, D (w, x) ∂μ := by
    have k := integral_mono (integrable_const (1 / M₂)) hDi hlo
    rw [integral_const, probReal_univ, one_smul] at k
    exact (by positivity : (0 : ℝ) < 1 / M₂).trans_le k
  have hZ1 : ∫ x, D (w, x) ∂μ ≤ M₁ := by
    have k := integral_mono hDi (integrable_const M₁) hup
    rwa [integral_const, probReal_univ, one_smul] at k
  have hnum : 1 / M₂ * μ.real {x | F (w, x) < ε} ≤
      ∫ x, D (w, x) * {x | F (w, x) < ε}.indicator (fun _ ↦ 1) x ∂μ := by
    have e : 1 / M₂ * μ.real {x | F (w, x) < ε} =
        ∫ x, {x | F (w, x) < ε}.indicator (fun _ ↦ 1 / M₂) x ∂μ := by
      rw [integral_indicator_const _ hCm, smul_eq_mul, mul_comm]
    have e2 : ∀ x, D (w, x) * {x | F (w, x) < ε}.indicator (fun _ ↦ 1) x =
        {x | F (w, x) < ε}.indicator (fun x ↦ D (w, x)) x := fun x ↦ by
      by_cases hx : x ∈ {x | F (w, x) < ε}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    simp only [e2]
    rw [e]
    refine integral_mono ((integrable_const _).indicator hCm) (hDi.indicator hCm) fun x ↦ ?_
    exact Set.indicator_le_indicator (hlo x)
  rw [le_div_iff₀ hZ]
  have k1 : b / (M₂ * M₁) * ∫ x, D (w, x) ∂μ ≤ b / (M₂ * M₁) * M₁ :=
    mul_le_mul_of_nonneg_left hZ1 (by positivity)
  have k2 : b / (M₂ * M₁) * M₁ = 1 / M₂ * b := by
    field_simp
  have k3 : 1 / M₂ * b ≤ 1 / M₂ * μ.real {x | F (w, x) < ε} :=
    mul_le_mul_of_nonneg_left (h w hw) (by positivity)
  exact (k1.trans (k2.le.trans k3)).trans hnum

end Compact

section Uniform

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [∀ μ, NeZero (Nf μ)] in
/-- The energy of a cell is continuous in the pair of the coarse and the fine field. -/
theorem continuous_cellEnergy_pair (R : ContUnitaryRep G d) (z : Site4D Nc) :
    Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ cellEnergy R p.1 z p.2 := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h1 : ∀ q : Plaquette4D Nf,
      Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ plaqDef R p.2 q := fun q ↦ by
    unfold plaqDef
    exact continuous_const.sub (hs.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd))
  have h2 : ∀ μ : Fin 4, Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      pairDeficit R (longTwoStep p.2 (dblSite4D z) μ) (p.1 (z, μ)) := fun μ ↦ by
    have h4 : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (longTwoStep p.2 (dblSite4D z) μ)⁻¹ * p.1 (z, μ) := by
      unfold longTwoStep
      fun_prop
    unfold pairDeficit
    exact continuous_const.sub (hs.comp h4)
  unfold cellEnergy
  exact (continuous_finsetSum _ fun q _ ↦ h1 q).add (continuous_finsetSum _ fun μ _ ↦ h2 μ)

/-- **(3) `outsides`.** THE OUTSIDES OF A CELL: a coarse field whose size at the cell is at most
    `τ`, with any values elsewhere, and a fine field in the tree gauge, with any values at all
    other links. The class is closed. -/
def outsides (Nf : Fin 4 → ℕ) (R : ContUnitaryRep G d) (z₀ : Site4D Nc) (τ : ℝ) :
    Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  {p | coarseSize R p.1 z₀ ≤ τ} ∩
    ⋂ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), {p : (Link4D Nc → G) × (Link4D Nf → G) | p.2 t = 1}

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nf μ)] in
theorem isCompact_outsides (R : ContUnitaryRep G d) (z₀ : Site4D Nc) (τ : ℝ) :
    IsCompact (outsides Nf R z₀ τ) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h1 : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ coarseSize R p.1 z₀ := by
    unfold coarseSize pairDeficit
    exact continuous_finsetSum _ fun μ _ ↦ continuous_const.sub (hs.comp (by fun_prop))
  refine IsClosed.isCompact ((isClosed_le h1 continuous_const).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const))

/-- **(3) `exists_uniform_clean_mean`.** THE CLEAN EVENT HAS A POSITIVE INFIMUM OVER ALL OUTSIDES of
    a cell under the law of one step, at a fixed torus, a fixed sharpness and a fixed weight, when
    the links of the blocks within the distance one of the cell move and the coarse field has at
    the cell a size at most `τ < e₀`. -/
theorem exists_uniform_clean_mean (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (R : ContUnitaryRep G d)
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U) {z₀ : Site4D Nc} {S : Link4D Nf → Prop} [DecidablePred S]
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ 1) e → S e) {τ e₀ : ℝ}
    (hτ : τ < e₀) :
    ∃ b, 0 < b ∧ ∀ (Vc : Link4D Nc → G) (U : Link4D Nf → G), coarseSize R Vc z₀ ≤ τ →
      (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) →
      b ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
        ({U' : Link4D Nf → G | cellEnergy R Vc z₀ U' < e₀}.indicator fun _ ↦ (1 : ℝ)) Vc U := by
  classical
  have hp : Continuous fun p : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
      patchLinks S p.2 p.1.2 :=
    (continuous_patchLinks_pair G S).comp ((continuous_snd.comp continuous_fst).prodMk
      continuous_snd)
  have hV : Continuous fun p : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦ p.1.1 :=
    continuous_fst.comp continuous_fst
  have hF : Continuous fun p : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
      cellEnergy R p.1.1 z₀ (patchLinks S p.2 p.1.2) := by
    have k := (continuous_cellEnergy_pair (Nc := Nc) (Nf := Nf) R z₀).comp (hV.prodMk hp)
    exact k
  have hD : Continuous fun p : ((Link4D Nc → G) × (Link4D Nf → G)) × (Subtype S → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S p.2 p.1.2) p.1.1 *
        W (patchLinks S p.2 p.1.2) := by
    have k := (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp (hp.prodMk hV)
    exact k.mul (hW.comp hp)
  obtain ⟨b, hb, h⟩ := exists_pos_le_ratio (Measure.pi fun _ : Subtype S ↦ probHaar G)
    (isCompact_outsides (Nf := Nf) R z₀ τ) hF (ε := e₀)
    (fun w hw ↦ ⟨fun _ ↦ 1, by
      have k := cellEnergy_unit_eq_coarseSize hNf R w.1 hS
        fun t ht ↦ Set.mem_iInter₂.mp hw.2 t ht
      exact (k.le.trans hw.1).trans_lt hτ⟩)
    hD fun p ↦ mul_pos (stapledBlockKer_pos G hs a _ _) (hWpos _)
  refine ⟨b, hb, fun Vc U h1 h2 ↦ ?_⟩
  have k := h (Vc, U) ⟨h1, Set.mem_iInter₂.mpr h2⟩
  rw [stepSetCondExpectW_eq_div G hs a W S _ Vc U, stepSetIntegral_zero_eq,
    stepSetIntegral_zero_eq]
  refine k.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [mul_assoc]
  congr 2

end Uniform

/-! ## Section 4. The frequency of the clean event at every outside, as the sharpness grows -/

section Frequency

/-- A power of the sharpness against an exponential. -/
theorem tendsto_pow_mul_exp {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (C : ℝ) (m : ℕ) :
    Tendsto (fun κ : ℝ ↦ C * ((1 + A * κ) ^ m * Real.exp (-(κ * δ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun κ : ℝ ↦ (κ * δ) ^ m * Real.exp (-(κ * δ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.atTop_mul_const hδ)
  have h2 := h1.const_mul (((1 + A) / δ) ^ m)
  rw [mul_zero] at h2
  have h3 : Tendsto (fun κ : ℝ ↦ (1 + A * κ) ^ m * Real.exp (-(κ * δ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      ((eventually_ge_atTop 0).mono fun κ hκ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun κ hκ ↦ ?_)
    have k1 : 1 + A * κ ≤ (1 + A) * κ := by linarith
    have k2 : ((1 + A) / δ) ^ m * ((κ * δ) ^ m * Real.exp (-(κ * δ))) =
        ((1 + A) * κ) ^ m * Real.exp (-(κ * δ)) := by
      rw [← mul_assoc, ← mul_pow]
      congr 2
      field_simp
    rw [k2]
    have k3 : 0 ≤ A * κ := mul_nonneg hA (zero_le_one.trans hκ)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) k1 m) (Real.exp_pos _).le
  have h4 := h3.const_mul C
  rwa [mul_zero] at h4

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(4) `exists_clean_frequency`.** THE CLEAN EVENT HOLDS WITH A FREQUENCY AS NEAR TO ONE AS ONE
    LIKES, AT EVERY OUTSIDE, for every fine weight with the cleaning bound of root 2860 on the balls
    of blocks about the cell, once the sharpness is large. The depth `k₀`, the size `τ₀` of the
    coarse field and the sharpness `κ₀` are free of the torus, of the weight and of the outside. -/
theorem exists_clean_frequency (L : IsCompactConnectedSimpleLieGroup G) {c K ρ a₀ e₀ : ℝ}
    (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha₀ : 0 < a₀) (hac : 1024 * a₀ ≤ c) (he₀ : 0 < e₀)
    {q : ℝ} (hq : 0 < q) (b₀ : ℝ) :
    ∃ (k₀ : ℕ) (τ₀ κ₀ : ℝ), 0 < τ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {κ b : ℝ}, 0 ≤ κ → κ₀ ≤ κ → 0 ≤ b → b ≤ b₀ →
        ∀ {W : (Link4D Nf → G) → ℝ}, Continuous W → (∀ U, 0 < W U) → ∀ z₀ : Site4D Nc,
        (∀ k ≤ k₀, CleanedWeightLe L.carrier.rep W κ c K ρ b
          (blockSites hNf (concentricBlockBall4D z₀ k))) →
        ∀ (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ k₀) e → S e) →
        (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), ¬ S t) →
        ∀ Vc : Link4D Nc → G,
        ∑ z, ρ ^ (siteInfDist z₀ z - k₀) * coarseSize L.carrier.rep Vc z ≤ τ₀ →
        ∀ U : Link4D Nf → G, (∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1) →
        1 - q ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a₀ * κ) W S
            ({U' : Link4D Nf → G | cellEnergy L.carrier.rep Vc z₀ U' < e₀}.indicator
              fun _ ↦ (1 : ℝ)) Vc U := by
  obtain ⟨k₀, n₀, C₀, τ₀, hC₀, hτ₀, h⟩ := exists_healing_of_cleanedWeight L hK hρ0 hρ1 ha₀ hac he₀
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = L.repDim * (L.repDim * 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (L.repDim : ℝ) ^ 3 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_mul_exp ha₀.le (by positivity : 0 < a₀ * e₀ / 8)
      (k₀ * (C₀ * (Real.exp 1 * A ^ p) * Real.exp b₀) ^ n₀) (p * n₀)).eventually (gt_mem_nhds hq))
  refine ⟨k₀, τ₀, κ₀, hτ₀, ?_⟩
  intro Nc Nf _ _ hNf κ b hκ hκ' hb hbb W hW hWpos z₀ hWB S _ hSb hSt Vc hVc U hU
  have h1 := h hNf hκ hb hW hWpos z₀ hWB S hSb hSt Vc hVc U hU
  rw [← hp, ← hA] at h1
  -- the bound of root 2860 is below `q`
  have h2 : k₀ * (C₀ * (Real.exp 1 * (A * (1 + a₀ * κ)) ^ p) * Real.exp b) ^ n₀ *
      Real.exp (-(κ * a₀ * e₀ / 8)) ≤ q := by
    have hx : 0 ≤ 1 + a₀ * κ := by positivity
    have k1 : C₀ * (Real.exp 1 * (A * (1 + a₀ * κ)) ^ p) * Real.exp b ≤
        C₀ * (Real.exp 1 * A ^ p) * Real.exp b₀ * (1 + a₀ * κ) ^ p := by
      rw [mul_pow]
      have k2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbb)
        (by positivity : 0 ≤ C₀ * (Real.exp 1 * (A ^ p * (1 + a₀ * κ) ^ p)))
      refine k2.trans (le_of_eq ?_)
      ring
    have k3 := pow_le_pow_left₀ (by positivity) k1 n₀
    rw [mul_pow (C₀ * (Real.exp 1 * A ^ p) * Real.exp b₀), ← pow_mul] at k3
    have k4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg (α := ℝ)
      k₀)) (Real.exp_pos (-(κ * (a₀ * e₀ / 8)))).le
    have k5 := (hκ₀ κ hκ').le
    have e1 : κ * a₀ * e₀ / 8 = κ * (a₀ * e₀ / 8) := by ring
    rw [e1]
    refine k4.trans (le_trans (le_of_eq ?_) k5)
    ring
  -- the clean event and the event of root 2860 are complements
  have hem := measurable_cellEnergy (Nf := Nf) L.carrier.rep Vc z₀
  have hb1 : ∀ (T : Set (Link4D Nf → G)) (U' : Link4D Nf → G),
      |T.indicator (fun _ ↦ (1 : ℝ)) U'| ≤ 1 := fun T U' ↦ by
    by_cases hU' : U' ∈ T
    · rw [Set.indicator_of_mem hU', abs_one]
    · rw [Set.indicator_of_notMem hU', abs_zero]
      exact zero_le_one
  have hs : Continuous L.carrier.wilsonPlaq := continuous_charPlaq G L.carrier.rep
  have h3 := stepSetCondExpectW_add G hs (a₀ * κ) hW hWpos S
    (measurable_const.indicator (measurableSet_le measurable_const hem))
    (measurable_const.indicator (measurableSet_lt hem measurable_const))
    (hb1 {U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'})
    (hb1 {U' : Link4D Nf → G | cellEnergy L.carrier.rep Vc z₀ U' < e₀}) Vc U
  have e2 : (fun U' : Link4D Nf → G ↦
      {U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'}.indicator (fun _ ↦ (1 : ℝ)) U' +
        {U' : Link4D Nf → G | cellEnergy L.carrier.rep Vc z₀ U' < e₀}.indicator
          (fun _ ↦ (1 : ℝ)) U') = fun _ ↦ 1 := funext fun U' ↦ by
    by_cases hU' : cellEnergy L.carrier.rep Vc z₀ U' < e₀
    · have m1 : U' ∉ {U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'} :=
        fun k ↦ absurd hU' (not_lt.mpr k)
      have m2 : U' ∈ {U' : Link4D Nf → G | cellEnergy L.carrier.rep Vc z₀ U' < e₀} := hU'
      rw [Set.indicator_of_notMem m1, Set.indicator_of_mem m2, zero_add]
    · have m1 : U' ∈ {U' : Link4D Nf → G | e₀ ≤ cellEnergy L.carrier.rep Vc z₀ U'} :=
        not_lt.mp hU'
      have m2 : U' ∉ {U' : Link4D Nf → G | cellEnergy L.carrier.rep Vc z₀ U' < e₀} := hU'
      rw [Set.indicator_of_mem m1, Set.indicator_of_notMem m2, add_zero]
  rw [e2, stepSetCondExpectW_const G hs (a₀ * κ) hW hWpos S 1 Vc U] at h3
  linarith [h1.trans h2]

end Frequency

end

end Aperanton.CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D
