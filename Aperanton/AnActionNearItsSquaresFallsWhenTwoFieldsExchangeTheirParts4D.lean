/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
import Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D
import Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D
/-!
# An action near its squares falls when two fields exchange their parts

Namespace `Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D`.

## What it binds

Two SU(2) link fields `U₁`, `U₂` on a torus of four dimensions and parts `e` between zero and one,
one for the links from each site. The data (`PartsData l e U₁ U₂ A I S w β τ q T₀`) name three sets
of sites: off `S` no part is near; at the INNER sites `I` the parts are neither zero nor one and
change slowly, by at most `w τ` with `w = 2 e (1 - e)`; near the sites of `A` all sites are inner.
At the RIM, `S` without `I`, the parts nearby are at most `w τ` for a small weight `w`. Near a site
of `S` the links of the two fields are within `β`, their plaquettes are within `q` of one, and the
number `q + β ^ 2 + τ ^ 2` of the site is at most `T₀`. An action `F` of the fields has the two
exchanges and the symmetries of the lattice; beside its sum of squares over all moves
(`moveSum (boxSquares b c)`) it has small second differences near the unit field (`SmallFour`), and
the rows of the squares see every plaquette (`SeesPlaquette`).

## What it proves

1. `near_inner`, `near_rim`: THE DATA OF THE SITES. An inner site has the factors `e` and `1 - e`, a
   rim site the factors `w` and one with the part zero.
2. `moveSum_exchanged_le`: THE SQUARES OF ALL MOVES. They fall by the weights of the parts times the
   squares of the differences of the rows, up to a term of the fourth order at the inner sites and
   the weights at the rim.
3. `gain_le`: THE PLAQUETTES BY THE GAIN. The weighted squares of the differences of the plaquettes
   at the sites of `A` are at most a number times this gain, and small terms.
4. `sum_sites_le`, `rest_exchanged_le`: THE THIRD ORDER. What the action is beside its squares
   changes by a small number times the same weighted sums.
5. `exchanged_le`: TWO FIELDS EXCHANGE THEIR PARTS OVER AN ACTION NEAR ITS SQUARES. The values of
   `F` at the two new fields, together with `1 / (32 C)` of the weighted squares of the differences
   of the plaquettes, are at most those at the two fields, up to a term
   `e (1 - e) β ^ 2 (q + β ^ 2 + τ ^ 2)` at each inner site, the weights of the other sites, and the
   errors of the exchanges.

## The proof

Every move belongs to one site. At an inner site the rows of the four fields are two points and
their mixtures (set 1222ug), and their squares fall; at a rim site the same statement with the part
zero costs the weight of the site. The rows near a plaquette see its difference (set 1222uh), so a
part of the gain pays for the third order of the rest (set 1222ui), whose density is a small number
times the differences of the plaquettes near each site. The number of the sites near a site is a
power of the cell.

## The row

This is the inequality with which two pairs that cannot save are compared over the action of a
level. The gain is a square of a difference of plaquettes, free of any gauge. The error stands at
the same site as the difference of the links, so its sum over a cube of the side of the step reads
the scale invariant sizes of the difference: its fourth power, and its square times the energy.

## The constants at the values the hypotheses force

The number of the fourth order is `224 (17 n) ^ 4` times the squares of the rows and of their
masses, and `(1 + gapRest) / C`. The weights at the rim have `304` times the same squares and
`3 / C`. The hypothesis on the third order asks `256 C` times `(4 l + 2) ^ 4` times the number of
the third order to be at most one: for the action of a level this number is the distance of its form
from its squares, and `T₀` with powers of the logarithm of the side of a step.

## The controls

Equal fields: both new fields are the old ones, the gain is zero and both sides are equal up to the
errors. Parts that vanish: the same. The forged claim leaves the cost of the wall out.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`close_self`; `close_symm`; `close_shift`; `close_shift_shift`; `onSites_origin`; `close_moved`;
`update_lt`; `moved_near`; `close_around`; `around_of_within`; `card_close_le`; `nearSquares`;
`mem_nearSquares`; `self_mem_nearSquares`; `nearSquares_of_around`; `card_nearSquares_le`;
`gapSize`; `sq_gapSize`; `gap_le_gapSize`; `partWeight`; `PartsData`; `data_parts`; `data_numbers`;
`data_weight`; `abs_weight_sub_le`; `weight_le_near`; `weight_le_site`; `partWeight_nonneg`;
`data_loops`; `near_inner`; `near_rim`; `norm_boxRow_le`; `norm_moved_row_le`; `rowGap`;
`rowGap_nonneg`; `rowMass`; `rowMass_nonneg`; `inner_number`; `rim_number`; `data_clean`;
`word_size_le`; `inner_move_le`; `rim_move_le`; `off_move_eq`; `onSet`; `onSet_mem`; `onSet_notMem`;
`onSet_nonneg`; `sum_onSet`; `sum_moves_onSet`; `moveSum_exchanged_le`; `plaqGap`; `plaqGap_nonneg`;
`plaqGap_le`; `sum_plaqs_onSet`; `deep_mem`; `onSet_split`; `onSet_weight_nonneg`; `rim_gap_le`;
`sum_gapSize_le`; `sq_gapSize_le`; `sum_sites_le`; `gain_le`; `exchanged_clean`; `cellCount`;
`thirdNumber`; `one_le_cellCount`; `rest_exchanged_le`; `exchanged_le`.

## The domain of the statements

Tori whose sides are multiples of the period of the run through the box, SU(2), every action with
the listed properties, every pair of fields and parts with the data of the sites.
-/

set_option autoImplicit false

namespace Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (loop)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne cell)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat
  quat_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  shift_pt quatHom twoSided_quatHom)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (swapField swapField_of_zero)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev combLink)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (SeesPlaquette)
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D (exchangeError)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (within_around
  within_moved)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D
open Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D

/-! ## Section 1. The sites, the links and the plaquettes near a site -/

section Near

variable {N : Fin 4 → ℕ} {l : ℕ}

theorem close_self (l : ℕ) (z : Site4D N) : Close l z z := fun κ ↦ within_self (2 * l) (z κ)

theorem close_symm {y z : Site4D N} (h : Close l z y) : Close l y z := fun κ ↦ within_symm (h κ)

/-- The next site on an axis is near. -/
theorem close_shift (hl : 0 < l) (z : Site4D N) (μ : Fin 4) : Close l z (shiftSite4D z μ) := by
  intro κ
  by_cases h : κ = μ
  · rw [h, shift_self_apply]
    exact within_mono (by omega) (within_next (within_self 0 (z μ)))
  · rw [shift_apply_of_ne z h]
    exact within_self _ _

/-- The last corner of a square is near its first one. -/
theorem close_shift_shift (hl : 0 < l) (z : Site4D N) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    Close l z (shiftSite4D (shiftSite4D z μ) ν) := by
  intro κ
  by_cases h : κ = ν
  · rw [h, shift_self_apply, shift_apply_of_ne z hμν.symm]
    exact within_mono (by omega) (within_next (within_self 0 (z ν)))
  · rw [shift_apply_of_ne _ h]
    exact close_shift hl z μ κ

/-- The site of a move is the image of the origin. -/
theorem onSites_origin (p : (Fin 4 → Bool) × Site4D N) :
    onSites (isoMap p.1 p.2) (pt (0 : Site4D N) fun _ ↦ 0) = p.2 := funext fun κ ↦ by
  change (if p.1 κ then (0 : ZMod (N κ)) + ((0 : ℕ) : ZMod (N κ)) + p.2 κ
    else p.2 κ - ((0 : ZMod (N κ)) + ((0 : ℕ) : ZMod (N κ)))) = p.2 κ
  split_ifs
  · rw [Nat.cast_zero, add_zero, zero_add]
  · rw [Nat.cast_zero, add_zero, sub_zero]

/-- **THE SITES THAT A MOVE READS** are near its own site. -/
theorem close_moved {n : ℕ} (hn : n ≤ 2 * l) (p : (Fin 4 → Bool) × Site4D N) {a : Fin 4 → ℕ}
    (ha : ∀ μ, a μ < n) : Close l p.2 (onSites (isoMap p.1 p.2) (pt 0 a)) := by
  intro κ
  have h1 := within_mono hn (within_moved p.1 p.2 (a := fun _ ↦ 0) (b := a) (κ := κ)
    ((Nat.zero_le _).trans_lt (ha κ)) (ha κ))
  rw [onSites_origin] at h1
  exact h1

/-- A place of the box with one more step on an axis. -/
theorem update_lt {n : ℕ} {a : Fin 4 → ℕ} {k : Fin 4} (ha : ∀ μ, a μ < n) (hk : a k + 1 < n)
    (μ : Fin 4) : Function.update a k (a k + 1) μ < n := by
  by_cases hμ : μ = k
  · rw [hμ, Function.update_self]
    exact hk
  · rw [Function.update_of_ne hμ]
    exact ha μ

/-- **THE LINKS THAT A MOVE READS** are near its own site. -/
theorem moved_near {n : ℕ} (hn : n ≤ 2 * l) (p : (Fin 4 → Bool) × Site4D N) :
    movedLink p.1 p.2 '' boxSet (0 : Site4D N) n ⊆ nearLinks l p.2 := by
  rintro _ ⟨_, ⟨a, k, ha, hk, rfl⟩, rfl⟩
  have h := movedLink_mem (A := {y | Close l p.2 y}) (σ := p.1) (v := p.2) (x := pt 0 a) (μ := k)
    (close_moved hn p ha) (by
      rw [shift_pt]
      exact close_moved hn p (update_lt ha hk))
  exact h

theorem close_around {m : ℕ} (hm : m + 1 ≤ 2 * l) {y z : Site4D N} (h : y ∈ around m z) :
    Close l z y := fun κ ↦ within_mono hm (within_around h κ)

/-- The sites within `m` places of a site lie in the box round it, with the next ones. -/
theorem around_of_within {m : ℕ} {x z : Site4D N} (h : ∀ κ, Within m (x κ) (z κ)) (ν : Fin 4) :
    z ∈ around m x ∧ shiftSite4D z ν ∈ around m x := by
  have h1 : ∀ κ, ∃ a : ℕ, a ≤ 2 * m ∧ z κ = x κ - (m : ZMod (N κ)) + (a : ZMod (N κ)) := by
    intro κ
    obtain ⟨k, hk, h2 | h2⟩ := h κ
    · refine ⟨m + k, by omega, ?_⟩
      rw [h2, Nat.cast_add]
      ring
    · refine ⟨m - k, by omega, ?_⟩
      rw [h2, Nat.cast_sub hk]
      ring
  choose a ha hz using h1
  have e1 : z = pt (fun κ ↦ x κ - (m : ZMod (N κ))) a := funext hz
  have e2 : shiftSite4D z ν =
      pt (fun κ ↦ x κ - (m : ZMod (N κ))) (Function.update a ν (a ν + 1)) := by
    rw [e1, shift_pt]
  constructor
  · rw [e1]
    exact mem_baseBox fun κ ↦ (ha κ).trans (Nat.le_succ _)
  · rw [e2]
    refine mem_baseBox fun κ ↦ ?_
    by_cases hκ : κ = ν
    · rw [hκ, Function.update_self]
      exact Nat.succ_le_succ (ha ν)
    · rw [Function.update_of_ne hκ]
      exact (ha κ).trans (Nat.le_succ _)

variable [∀ μ, NeZero (N μ)]

open Classical in
/-- **THE NUMBER OF THE SITES NEAR A SITE.** -/
theorem card_close_le (l : ℕ) (y : Site4D N) (T : Finset (Site4D N)) :
    (T.filter fun z ↦ Close l z y).card ≤ 4 * (4 * l + 2) ^ 4 := by
  have h1 : (T.filter fun z ↦ Close l z y).card ≤ (linksIn (around (2 * l) y)).card := by
    refine card_le_card_of_injOn (fun z ↦ (z, 0)) ?_ ?_
    · intro z hz
      have h2 := (mem_filter.mp (mem_coe.mp hz)).2
      obtain ⟨h3, h4⟩ := around_of_within (m := 2 * l) (fun κ ↦ within_symm (h2 κ)) 0
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h3, h4⟩)
    · intro z _ z' _ h
      exact (Prod.ext_iff.mp h).1
  refine h1.trans ((card_linksIn_le (2 * l) y).trans (le_of_eq ?_))
  ring

open Classical in
/-- The plaquettes with all corners near a site. -/
def nearSquares (l : ℕ) (z : Site4D N) : Finset (Plaquette4D N) :=
  univ.filter (squaresIn {y | Close l z y})

theorem mem_nearSquares {z : Site4D N} {P : Plaquette4D N} :
    P ∈ nearSquares l z ↔ squaresIn {y | Close l z y} P := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ P))

/-- A plaquette is near its own first corner. -/
theorem self_mem_nearSquares (hl : 0 < l) (P : Plaquette4D N) : P ∈ nearSquares l P.1 :=
  mem_nearSquares.mpr ⟨close_self l P.1, close_shift hl P.1 _, close_shift hl P.1 _,
    close_shift_shift hl P.1 (ne_of_lt P.2.2)⟩

/-- The plaquettes of the box round a site are near it. -/
theorem nearSquares_of_around {m : ℕ} (hm : m + 1 ≤ 2 * l) {z : Site4D N} {P : Plaquette4D N}
    (h : squaresIn (around m z) P) : P ∈ nearSquares l z :=
  mem_nearSquares.mpr ⟨close_around hm h.1, close_around hm h.2.1, close_around hm h.2.2.1,
    close_around hm h.2.2.2⟩

/-- The number of the plaquettes near a site. -/
theorem card_nearSquares_le (l : ℕ) (z : Site4D N) :
    (nearSquares l z).card ≤ 6 * (4 * l + 2) ^ 4 := by
  classical
  refine (card_filter_around_le (2 * l) z univ (squaresIn {y | Close l z y}) fun P hP ↦
    (around_of_within (m := 2 * l) (fun κ ↦ within_symm (hP.1 κ)) 0).1).trans (le_of_eq ?_)
  ring

/-- **THE DIFFERENCE OF THE PLAQUETTES OF TWO FIELDS NEAR A SITE.** -/
def gapSize (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) : ℝ :=
  √(∑ P ∈ nearSquares l z,
    ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2)

theorem sq_gapSize (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) :
    gapSize l U₁ U₂ z ^ 2 = ∑ P ∈ nearSquares l z,
      ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem gap_le_gapSize {U₁ U₂ : Link4D N → SU2Group} {z : Site4D N} {P : Plaquette4D N}
    (hP : P ∈ nearSquares l z) :
    ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ≤ gapSize l U₁ U₂ z :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun P ↦
    ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) hP)

end Near

/-! ## Section 2. The data of two fields that exchange parts -/

section Data

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The weight of the part at a site. -/
def partWeight (e : Site4D N → ℝ) (z : Site4D N) : ℝ := e z * (1 - e z)

/-- **TWO FIELDS THAT EXCHANGE PARTS.** The parts `e` vanish near every site off `S`. At the INNER
    sites `I` they are neither zero nor one, and near such a site they are within `w τ` of the part
    of the site, with twice the weight of the part for `w`; near the sites of `A` all sites are
    inner. At the other sites of `S`, the RIM, the parts nearby are at most `w τ`. Near a site of
    `S` the links of the two fields are within `β` of each other and their plaquettes within `q` of
    one, and the number of the site is at most `T₀`. -/
structure PartsData (l : ℕ) (e : Site4D N → ℝ) (U₁ U₂ : Link4D N → SU2Group)
    (A I S : Finset (Site4D N)) (w β τ q : Site4D N → ℝ) (T₀ : ℝ) : Prop where
  /-- The parts are not negative. -/
  low : ∀ y, 0 ≤ e y
  /-- The parts are at most one. -/
  high : ∀ y, e y ≤ 1
  /-- All sites near a site of `A` are inner. -/
  deep : ∀ z ∈ A, ∀ y, Close l z y → y ∈ I
  /-- The inner sites lie in `S`. -/
  inner : ∀ z ∈ I, z ∈ S
  /-- The part of an inner site is not zero. -/
  pos : ∀ z ∈ I, 0 < e z
  /-- The part of an inner site is not one. -/
  lt_one : ∀ z ∈ I, e z < 1
  /-- The weight of an inner site. -/
  weight : ∀ z ∈ I, w z = 2 * (e z * (1 - e z))
  /-- The parts change slowly near an inner site. -/
  slow : ∀ z ∈ I, ∀ y, Close l z y → |e y - e z| ≤ w z * τ z
  /-- The weight of a rim site is positive. -/
  rim_pos : ∀ z ∈ S, z ∉ I → 0 < w z
  /-- The weight of a rim site is at most one. -/
  rim_le : ∀ z ∈ S, z ∉ I → w z ≤ 1
  /-- The parts are small near a rim site. -/
  rim : ∀ z ∈ S, z ∉ I → ∀ y, Close l z y → e y ≤ w z * τ z
  /-- The parts vanish near the other sites. -/
  off : ∀ z, z ∉ S → ∀ y, Close l z y → e y = 0
  /-- The two fields are near each other. -/
  links : ∀ z ∈ S, ∀ k ∈ nearLinks l z, ‖quat (U₁ k) - quat (U₂ k)‖ ≤ β z
  /-- The plaquettes of the first field. -/
  one : ∀ z ∈ S, ∀ P ∈ nearSquares l z, ‖dev (plaquetteHolonomy4D U₁ P)‖ ≤ q z
  /-- The plaquettes of the second field. -/
  two : ∀ z ∈ S, ∀ P ∈ nearSquares l z, ‖dev (plaquetteHolonomy4D U₂ P)‖ ≤ q z
  /-- The difference of the links is positive. -/
  dist : ∀ z ∈ S, 0 < β z
  /-- The slope of the parts is not negative. -/
  slope : ∀ z ∈ S, 0 ≤ τ z
  /-- The size of the plaquettes is not negative. -/
  size : ∀ z ∈ S, 0 ≤ q z
  /-- The number of the site is small. -/
  small : ∀ z ∈ S, siteSize (q z) (β z) (τ z) ≤ T₀

variable {l : ℕ} {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group} {A I S : Finset (Site4D N)}
  {w β τ q : Site4D N → ℝ} {T₀ : ℝ}

/-- The numbers of a site one by one. -/
theorem data_parts (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {z : Site4D N} (hz : z ∈ S) :
    q z ≤ siteSize (q z) (β z) (τ z) ∧ β z ^ 2 ≤ siteSize (q z) (β z) (τ z) ∧
      τ z ^ 2 ≤ siteSize (q z) (β z) (τ z) := by
  have h2 := h.size z hz
  have h3 := sq_nonneg (β z)
  have h4 := sq_nonneg (τ z)
  unfold siteSize
  exact ⟨by linarith only [h3, h4], by linarith only [h2, h4], by linarith only [h2, h3]⟩

/-- The numbers of a site are small if `T₀` is. -/
theorem data_numbers (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) {z : Site4D N}
    (hz : z ∈ S) : 4 * β z ≤ 1 ∧ 4 * τ z ≤ 1 ∧ q z ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := data_parts h hz
  have h4 := h.small z hz
  have h5 : 0 ≤ siteSize (q z) (β z) (τ z) := (h.size z hz).trans h1
  have key : ∀ x : ℝ, x ^ 2 ≤ siteSize (q z) (β z) (τ z) → 4 * x ≤ 1 := by
    intro x hx
    refine le_of_sq_le_sq ?_ zero_le_one
    have e1 : (4 * x) ^ 2 = 16 * x ^ 2 := by ring
    rw [e1, one_pow]
    linarith only [hx, h4, hT]
  exact ⟨key _ h2, key _ h3, by linarith only [h1, h4, h5, hT]⟩

/-- The weight of a site of `S` is positive and at most one. -/
theorem data_weight (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {z : Site4D N} (hz : z ∈ S) :
    0 < w z ∧ w z ≤ 1 := by
  by_cases hI : z ∈ I
  · rw [h.weight z hI]
    have h1 := mul_pos (h.pos z hI) (sub_pos.mpr (h.lt_one z hI))
    have h2 : 2 * (e z * (1 - e z)) = 1 / 2 - 2 * (e z - 1 / 2) ^ 2 := by ring
    refine ⟨by linarith only [h1], ?_⟩
    rw [h2]
    linarith only [sq_nonneg (e z - 1 / 2)]
  · exact ⟨h.rim_pos z hz hI, h.rim_le z hz hI⟩

/-- The weights of two parts differ by at most the difference of the parts. -/
theorem abs_weight_sub_le {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |a * (1 - a) - b * (1 - b)| ≤ |a - b| := by
  have e1 : a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) := by ring
  have h1 : |1 - a - b| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith only [ha1, hb1]
    · linarith only [ha, hb]
  rw [e1, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- **THE WEIGHT OF THE PART NEAR AN INNER SITE** is at least half of that of the site. -/
theorem weight_le_near (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    {z y : Site4D N} (hz : z ∈ I) (hy : Close l z y) :
    partWeight e z ≤ 2 * partWeight e y ∧ partWeight e y ≤ 2 * partWeight e z := by
  have hS := h.inner z hz
  have h1 := h.slow z hz y hy
  have h2 := abs_le.mp (abs_weight_sub_le (h.low y) (h.high y) (h.low z) (h.high z))
  have h3 := (data_numbers h hT hS).2.1
  have h4 := (data_weight h hS).1
  have h5 : w z * τ z ≤ w z * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith only [h3]) h4.le
  have h6 := h.weight z hz
  unfold partWeight
  constructor
  · linarith only [h1, h2.1, h5, h6]
  · linarith only [h1, h2.2, h4, h5, h6]

/-- The weight of the part near a site of `S` is at most the weight of the site. -/
theorem weight_le_site (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    {z y : Site4D N} (hz : z ∈ S) (hy : Close l z y) : partWeight e y ≤ w z := by
  by_cases hI : z ∈ I
  · rw [h.weight z hI]
    exact (weight_le_near h hT hI hy).2
  · have h1 := h.rim z hz hI y hy
    have h2 := (data_numbers h hT hz).2.1
    have h3 := (data_weight h hz).1
    have h4 : w z * τ z ≤ w z * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h.slope z hz]) h3.le
    have h5 : e y * (1 - e y) ≤ e y * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [h.low y]) (h.low y)
    unfold partWeight
    linarith only [h1, h4, h5]

theorem partWeight_nonneg (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (y : Site4D N) :
    0 ≤ partWeight e y := mul_nonneg (h.low y) (sub_nonneg.mpr (h.high y))

/-- **THE SQUARES OF THE TWO FIELDS NEAR A SITE**, in both orientations. -/
theorem data_loops (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {z : Site4D N} (hz : z ∈ S)
    (y : Site4D N) (μ ν : Fin 4) (hμν : μ ≠ ν) (h1 : Close l z y) (h2 : Close l z (shiftSite4D y μ))
    (h3 : Close l z (shiftSite4D y ν)) (h4 : Close l z (shiftSite4D (shiftSite4D y μ) ν)) :
    ‖dev (loop U₁ y μ ν)‖ ≤ q z ∧ ‖dev (loop U₂ y μ ν)‖ ≤ q z ∧
      ‖quat (loop U₁ y μ ν) - quat (loop U₂ y μ ν)‖ ≤ gapSize l U₁ U₂ z := by
  have k := loops_of_plaquettes (A := {y | Close l z y}) (U₁ := U₁) (U₂ := U₂) (q := q z)
    (γ := gapSize l U₁ U₂ z) (fun P hP ↦ ⟨h.one z hz P (mem_nearSquares.mpr hP),
      h.two z hz P (mem_nearSquares.mpr hP), gap_le_gapSize (mem_nearSquares.mpr hP)⟩)
    y μ ν hμν h1 h2 h3 h4
  refine ⟨k.1, k.2.1, ?_⟩
  rw [norm_sub_rev]
  exact k.2.2

/-- **THE DATA OF AN INNER SITE** in the letters of the four fields: the part and the rest of the
    part are the two factors. -/
theorem near_inner (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) {z : Site4D N}
    (hz : z ∈ I) : NearSite l e U₁ U₂ z (e z) (e z) (1 - e z) (w z) (β z) (τ z) (q z)
      (gapSize l U₁ U₂ z) := by
  have hS := h.inner z hz
  obtain ⟨n1, n2, _⟩ := data_numbers h hT hS
  have w0 := partWeight_nonneg h z
  unfold partWeight at w0
  have wz := h.weight z hz
  exact
    { parts :=
        { low := fun k _ ↦ h.low k.1
          high := fun k _ ↦ h.high k.1
          weight := fun k hk ↦ weight_le_site h hT hS hk.1
          slow := fun k hk ↦ h.slow z hz k.1 hk.1
          near := h.links z hS }
      low := h.low z
      high := h.high z
      pos := h.pos z hz
      left := le_rfl
      left_le := h.high z
      pos' := sub_pos.mpr (h.lt_one z hz)
      right := le_rfl
      right_le := by linarith only [h.low z]
      own := by linarith only [w0, wz]
      weight_le := (data_weight h hS).2
      weight := le_of_eq wz
      slope := h.slope z hS
      slope_le := by linarith only [n2, h.slope z hS]
      dist := h.dist z hS
      dist_le := n1
      size := h.size z hS
      squares := data_loops h hS }

/-- **THE DATA OF A RIM SITE** in the letters of the four fields: the part zero, with the weight and
    one for the two factors. -/
theorem near_rim (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) {z : Site4D N}
    (hz : z ∈ S) (hI : z ∉ I) : NearSite l e U₁ U₂ z 0 (w z) 1 (w z) (β z) (τ z) (q z)
      (gapSize l U₁ U₂ z) := by
  obtain ⟨n1, n2, _⟩ := data_numbers h hT hz
  obtain ⟨w0, w1⟩ := data_weight h hz
  exact
    { parts :=
        { low := fun k _ ↦ h.low k.1
          high := fun k _ ↦ h.high k.1
          weight := fun k hk ↦ weight_le_site h hT hz hk.1
          slow := fun k hk ↦ by
            rw [sub_zero, abs_of_nonneg (h.low k.1)]
            exact h.rim z hz hI k.1 hk.1
          near := h.links z hz }
      low := le_rfl
      high := zero_le_one
      pos := w0
      left := w0.le
      left_le := w1
      pos' := one_pos
      right := le_of_eq (sub_zero 1)
      right_le := le_rfl
      own := by
        rw [zero_mul]
        exact w0.le
      weight_le := w1
      weight := by linarith only [w0]
      slope := h.slope z hz
      slope_le := by linarith only [n2, h.slope z hz]
      dist := h.dist z hz
      dist_le := n1
      size := h.size z hz
      squares := data_loops h hz }

end Data

/-! ## Section 3. The rows of a move near a site -/

section Rows

variable {N : Fin 4 → ℕ} {n l : ℕ} {α : Type*} {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

/-- **A ROW BY THE SIZE OF THE SQUARES OF ITS BOX.** -/
theorem norm_boxRow_le (hc : Inside c) {V : Link4D N → SU2Group} {s : ℝ}
    (hV : ∀ (y : Fin 4 → ℕ) (κ i : Fin 4), i < κ → (∀ μ, y μ < n) → y κ + 1 < n → y i + 1 < n →
      cell quatHom V (pt 0 y) κ i ≤ s) (a : α) :
    ‖boxRow b c V a‖ ≤ mass (b a) (c a) * s := by
  unfold boxRow mass
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q' _ ↦ ?_)
  rcases Nat.lt_or_ge (num q'.1 q'.2 + 1) n with hq | hq
  · have h1 : ∀ r ∈ strips (b a) q',
        cell quatHom V (pt 0 (stripPlace (b a) q' r)) r.1 q'.2 ≤ s := by
      intro r hr
      obtain ⟨k1, k2, k3, k4⟩ := stripPlace_lt hq hr
      exact hV _ _ _ k1 k2 k3 k4
    have h2 : ‖dev (combLink V 0 (num (b a)) (num q'.1) q'.2)‖ ≤ (strips (b a) q').card * s :=
      (norm_dev_combLink_le V (b a) q').trans
        ((sum_le_card_nsmul _ _ _ h1).trans (le_of_eq (nsmul_eq_mul _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (c a q'))
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [h3]
  · exact le_of_eq (by rw [hc a q' hq, zero_smul, norm_zero, abs_zero, zero_mul, zero_mul])

/-- The rows of a move are bounded by the size of the squares near its site. -/
theorem norm_moved_row_le (hc : Inside c) (hn : n ≤ 2 * l) {V : Link4D N → SU2Group} {s : ℝ}
    (h0 : 0 ≤ s) (p : (Fin 4 → Bool) × Site4D N)
    (hV : CleanOn (offOne quatHom) s {y | Close l p.2 y} V) (a : α) :
    ‖boxRow b c (pullBack (isoMap p.1 p.2) V) a‖ ≤ mass (b a) (c a) * s := by
  refine norm_boxRow_le hc (fun y κ i hi hy h1 h2 ↦ ?_) a
  have hne : κ ≠ i := (ne_of_lt hi).symm
  have h3 := cleanOn_pullBack (isLength_offOne twoSided_quatHom) h0 hV (isoMap_fit p.1 p.2)
    (B := {x | Close l p.2 (onSites (isoMap p.1 p.2) x)}) fun _ hx ↦ hx
  have h4 := h3 (pt 0 y) κ i hne (close_moved hn p hy) (by
      rw [shift_pt]
      exact close_moved hn p (update_lt hy h1)) (by
      rw [shift_pt]
      exact close_moved hn p (update_lt hy h2)) (by
      rw [shift_pt, shift_pt]
      refine close_moved hn p (update_lt (update_lt hy h1) ?_)
      rw [Function.update_of_ne hne.symm]
      exact h2)
  rw [cell_eq_loop]
  exact h4

variable [Fintype α]

/-- **THE SQUARES OF THE DIFFERENCES OF THE ROWS OF ONE MOVE.** -/
def rowGap (b : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (U₁ U₂ : Link4D N → SU2Group)
    (p : (Fin 4 → Bool) × Site4D N) : ℝ :=
  ∑ a, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₂) a -
    boxRow b c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2

theorem rowGap_nonneg (U₁ U₂ : Link4D N → SU2Group) (p : (Fin 4 → Bool) × Site4D N) :
    0 ≤ rowGap b c U₁ U₂ p := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squares of the masses and of the weights of all rows. -/
def rowMass (b : α → Fin 4 → Fin n) (c : α → Place n → ℝ) : ℝ :=
  ∑ a, (mass (b a) (c a) ^ 2 + (∑ q, |c a q|) ^ 2)

theorem rowMass_nonneg : 0 ≤ rowMass b c :=
  sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

end Rows

section Numbers

/-- The errors of one row at an inner site. -/
theorem inner_number {x M L q β τ : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) :
    28 * (x * q * M * (L * β) ^ 2) + 6 * (M * ((L * β) ^ 2 + τ * (L * β))) ^ 2 ≤
      14 * L ^ 4 * (x ^ 2 + M ^ 2) * (β ^ 2 * siteSize q β τ) := by
  have h1 : 0 ≤ L ^ 4 - L ^ 2 := sub_nonneg.mpr (pow_le_pow_right₀ hL (by norm_num))
  have h2 : 0 ≤ L ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hL)
  have hβ := sq_nonneg β
  have hX : 0 ≤ x ^ 2 + M ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg M)
  have a1 : 0 ≤ 14 * q * (L * β) ^ 2 * (x - M) ^ 2 := by positivity
  have a2 : 0 ≤ 14 * (x ^ 2 + M ^ 2) * q * β ^ 2 * (L ^ 4 - L ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hX) hq) hβ) h1
  have a3 : 0 ≤ 6 * M ^ 2 * (L * β) ^ 2 * (L * β - τ) ^ 2 := by positivity
  have a4 : 0 ≤ 12 * M ^ 2 * L ^ 2 * β ^ 2 * τ ^ 2 * (L ^ 2 - 1) :=
    mul_nonneg (by positivity) h2
  have a5 : 0 ≤ (14 * x ^ 2 + 2 * M ^ 2) * (L ^ 4 * β ^ 2 * (β ^ 2 + τ ^ 2)) := by positivity
  unfold siteSize
  linarith only [a1, a2, a3, a4, a5]

/-- The errors of one row at a rim site. -/
theorem rim_number {x M w q G τ d : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hq1 : q ≤ 1) (hG : 0 ≤ G) (hG1 : G ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hd1 : d ≤ 2 * x) :
    2 * (x * q * (M * (7 * w * G ^ 2))) + 2 * (d * (M * (w * (G ^ 2 + τ * G)))) +
      2 * (M * (w * (G ^ 2 + τ * G))) ^ 2 ≤ 19 * (x ^ 2 + M ^ 2) * w := by
  have g1 : G ^ 2 ≤ 1 := pow_le_one₀ hG hG1
  have g2 : τ * G ≤ 1 := (mul_le_of_le_one_left hG hτ1).trans hG1
  have g3 : 0 ≤ G ^ 2 + τ * G := add_nonneg (sq_nonneg G) (mul_nonneg hτ hG)
  have g4 : G ^ 2 + τ * G ≤ 2 := by linarith only [g1, g2]
  have hxMw : 0 ≤ x * M * w := mul_nonneg (mul_nonneg hx hM) hw
  have hMw : 0 ≤ M * w := mul_nonneg hM hw
  have t1 : x * M * w * (q * G ^ 2) ≤ x * M * w * 1 :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg G) hq1).trans g1) hxMw
  have t2 : d * (M * w * (G ^ 2 + τ * G)) ≤ 2 * x * (M * w * 2) :=
    mul_le_mul hd1 (mul_le_mul_of_nonneg_left g4 hMw) (mul_nonneg hMw g3)
      (mul_nonneg zero_le_two hx)
  have t3 : (G ^ 2 + τ * G) ^ 2 ≤ 4 := by
    have k := pow_le_pow_left₀ g3 g4 2
    linarith only [k]
  have t4 : M ^ 2 * (w * w) * (G ^ 2 + τ * G) ^ 2 ≤ M ^ 2 * (w * 1) * 4 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1 hw)
      (sq_nonneg M)) t3 (sq_nonneg _) (by positivity)
  have t5 : 0 ≤ 11 * w * (x - M) ^ 2 := by positivity
  have t6 : 0 ≤ (8 * x ^ 2) * w := by positivity
  linarith only [t1, t2, t4, t5, t6]

end Numbers

/-! ## Section 4. The squares of all moves under the exchange of parts -/

section Moves

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n l : ℕ} {α : Type*} [Fintype α]
  {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {e : Site4D N → ℝ} {U₁ U₂ : Link4D N → SU2Group}
  {A I S : Finset (Site4D N)} {w β τ q : Site4D N → ℝ} {T₀ : ℝ}

/-- The two fields near a site of `S` are clean with the size of the site. -/
theorem data_clean (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {z : Site4D N} (hz : z ∈ S) :
    CleanOn (offOne quatHom) (q z) {y | Close l z y} U₁ ∧
      CleanOn (offOne quatHom) (q z) {y | Close l z y} U₂ :=
  ⟨fun y μ ν hμν h1 h2 h3 h4 ↦ (data_loops h hz y μ ν hμν h1 h2 h3 h4).1,
    fun y μ ν hμν h1 h2 h3 h4 ↦ (data_loops h hz y μ ν hμν h1 h2 h3 h4).2.1⟩

/-- The length of a word of the box times the difference of the links is at most one. -/
theorem word_size_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {L : ℝ} (_ : 0 ≤ L)
    (hL : L ^ 2 * T₀ ≤ 1) {z : Site4D N} (hz : z ∈ S) : L * β z ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, one_pow]
  have h1 := (data_parts h hz).2.1.trans (h.small z hz)
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg L)).trans hL

/-- **ONE MOVE AT AN INNER SITE**: the squares of the two new fields are less than those of the old
    ones by the weight of the part times the differences of the rows, up to an error of the fourth
    order with the same weight. -/
theorem inner_move_le (hc : Inside c) (hn1 : 1 ≤ n) (hn : n ≤ 2 * l)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * n : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) {p : (Fin 4 → Bool) × Site4D N} (hp : p.2 ∈ I) :
    boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) +
        boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) +
          partWeight e p.2 * rowGap b c U₁ U₂ p ≤
      boxSquares b c (pullBack (isoMap p.1 p.2) U₁) +
        boxSquares b c (pullBack (isoMap p.1 p.2) U₂) +
          14 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c *
            (partWeight e p.2 * (β p.2 ^ 2 * siteSize (q p.2) (β p.2) (τ p.2))) := by
  have hS := h.inner p.2 hp
  have hN := near_inner h hT hp
  have hP : Parts e U₁ U₂ (movedLink p.1 p.2 '' boxSet (0 : Site4D N) n) (e p.2)
      (2 * (e p.2 * (1 - e p.2))) (β p.2) (τ p.2) := by
    have k := parts_mono hN.parts (moved_near hn p)
    rwa [h.weight p.2 hp] at k
  obtain ⟨c1, c2⟩ := data_clean h hS
  have q0 := h.size p.2 hS
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = ((17 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hLd]
    exact Nat.one_le_cast.mpr (by omega)
  have hG1 : ((17 * n : ℕ) : ℝ) * β p.2 ≤ 1 := by
    rw [← hLd]
    rw [← hLd] at hL
    exact word_size_le h (zero_le_one.trans hL1) hL hS
  have k := boxSquares_exchanged_inner (b := b) hc hN.low hN.high hN.dist.le hN.slope hN.slope_le
    hn1 rfl hG1 hP (R := fun a ↦ mass (b a) (c a) * q p.2)
    (fun a ↦ norm_moved_row_le hc hn q0 p c1 a) fun a ↦ norm_moved_row_le hc hn q0 p c2 a
  have e1 : rowGap b c U₁ U₂ p = ∑ r, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
      boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ ^ 2 :=
    sum_congr rfl fun a _ ↦ by rw [norm_sub_rev]
  have e2 : ∑ r, (28 * (mass (b r) (c r) * q p.2 * (∑ q', |c r q'|) *
      (((17 * n : ℕ) : ℝ) * β p.2) ^ 2) + 6 * ((∑ q', |c r q'|) *
        ((((17 * n : ℕ) : ℝ) * β p.2) ^ 2 + τ p.2 * (((17 * n : ℕ) : ℝ) * β p.2))) ^ 2) ≤
      14 * L ^ 4 * rowMass b c * (β p.2 ^ 2 * siteSize (q p.2) (β p.2) (τ p.2)) := by
    unfold rowMass
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun r _ ↦ ?_
    rw [← hLd]
    exact inner_number hL1 q0
  have w0 := partWeight_nonneg h p.2
  have e3 := mul_le_mul_of_nonneg_left e2 w0
  rw [e1, ← hLd]
  unfold partWeight at e3 ⊢
  refine k.trans ?_
  linarith only [e3]

/-- **ONE MOVE AT A RIM SITE**: the squares grow by at most a number times the weight of the
    site. -/
theorem rim_move_le (hc : Inside c) (hn1 : 1 ≤ n) (hn : n ≤ 2 * l)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * n : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) {p : (Fin 4 → Bool) × Site4D N} (hS : p.2 ∈ S)
    (hI : p.2 ∉ I) :
    boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) +
        boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) ≤
      boxSquares b c (pullBack (isoMap p.1 p.2) U₁) +
        boxSquares b c (pullBack (isoMap p.1 p.2) U₂) + 19 * rowMass b c * w p.2 := by
  have hN := near_rim h hT hS hI
  have hP := parts_mono hN.parts (moved_near hn p)
  obtain ⟨c1, c2⟩ := data_clean h hS
  have q0 := h.size p.2 hS
  have q1 := (data_numbers h hT hS).2.2
  have hG0 : 0 ≤ ((17 * n : ℕ) : ℝ) * β p.2 := mul_nonneg (Nat.cast_nonneg _) hN.dist.le
  have hG1 : ((17 * n : ℕ) : ℝ) * β p.2 ≤ 1 := word_size_le h (Nat.cast_nonneg _) hL hS
  have r1 := fun a ↦ norm_moved_row_le (b := b) hc hn q0 p c1 a
  have r2 := fun a ↦ norm_moved_row_le (b := b) hc hn q0 p c2 a
  have k := boxSquares_exchanged_le (b := b) hc hN.low hN.high hN.own hN.weight_le hN.dist.le
    hN.slope hN.slope_le hn1 rfl hG1 hP (R := fun a ↦ mass (b a) (c a) * q p.2) r1 r2
  have hrow : ∀ a, 0 ≤ ∑ q', |c a q'| := fun a ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have e2 : ∑ r, (2 * (mass (b r) (c r) * q p.2 * ((∑ q', |c r q'|) *
        (7 * w p.2 * (((17 * n : ℕ) : ℝ) * β p.2) ^ 2))) +
      2 * (‖boxRow b c (pullBack (isoMap p.1 p.2) U₁) r -
        boxRow b c (pullBack (isoMap p.1 p.2) U₂) r‖ * ((∑ q', |c r q'|) *
          (w p.2 * ((((17 * n : ℕ) : ℝ) * β p.2) ^ 2 +
            τ p.2 * (((17 * n : ℕ) : ℝ) * β p.2))))) +
      2 * ((∑ q', |c r q'|) * (w p.2 * ((((17 * n : ℕ) : ℝ) * β p.2) ^ 2 +
        τ p.2 * (((17 * n : ℕ) : ℝ) * β p.2)))) ^ 2) ≤ 19 * rowMass b c * w p.2 := by
    unfold rowMass
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun r _ ↦ ?_
    have m0 := mass_nonneg (b r) (c r)
    have m1 : mass (b r) (c r) * q p.2 ≤ mass (b r) (c r) := mul_le_of_le_one_right m0 q1
    refine rim_number m0 (hrow r) hN.pos.le hN.left_le q1 hG0 hG1 hN.slope hN.slope_le ?_
    refine (norm_sub_le _ _).trans ?_
    linarith only [r1 r, r2 r, m1]
  linarith only [k, e2]

/-- **ONE MOVE AWAY FROM THE PARTS** sees no change. -/
theorem off_move_eq (hc : Inside c) (hn : n ≤ 2 * l) (h : PartsData l e U₁ U₂ A I S w β τ q T₀)
    {p : (Fin 4 → Bool) × Site4D N} (hS : p.2 ∉ S) (V V' : Link4D N → SU2Group) :
    boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e V V')) =
      boxSquares b c (pullBack (isoMap p.1 p.2) V) := by
  refine reads_pullBack (boxSquares_reads (N := N) (w := b) hc) p.1 p.2 _ _ fun k hk ↦ ?_
  exact swapField_of_zero (h.off p.2 hS k.1 (moved_near hn p hk).1)

/-- A function of the sites that vanishes off a set. -/
def onSet (T : Finset (Site4D N)) (f : Site4D N → ℝ) (z : Site4D N) : ℝ := if z ∈ T then f z else 0

omit [∀ μ, NeZero (N μ)] in
theorem onSet_mem {T : Finset (Site4D N)} {f : Site4D N → ℝ} {z : Site4D N} (h : z ∈ T) :
    onSet T f z = f z := ite_eq_left h

omit [∀ μ, NeZero (N μ)] in
theorem onSet_notMem {T : Finset (Site4D N)} {f : Site4D N → ℝ} {z : Site4D N} (h : z ∉ T) :
    onSet T f z = 0 := ite_eq_right h

omit [∀ μ, NeZero (N μ)] in
theorem onSet_nonneg {T : Finset (Site4D N)} {f : Site4D N → ℝ} (h : ∀ z ∈ T, 0 ≤ f z)
    (z : Site4D N) : 0 ≤ onSet T f z := by
  by_cases hz : z ∈ T
  · rw [onSet_mem hz]
    exact h z hz
  · exact le_of_eq (onSet_notMem hz).symm

theorem sum_onSet (T : Finset (Site4D N)) (f : Site4D N → ℝ) :
    ∑ z, onSet T f z = ∑ z ∈ T, f z := by
  unfold onSet
  exact sum_ite_mem_eq T f

/-- Sums over all moves of a function of the site of the move. -/
theorem sum_moves_onSet (T : Finset (Site4D N)) (f : Site4D N → ℝ) :
    ∑ p : (Fin 4 → Bool) × Site4D N, onSet T f p.2 = 16 * ∑ z ∈ T, f z := by
  have e1 : ((2 ^ 4 : ℕ) : ℝ) = 16 := by norm_num
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun σ _ ↦ sum_onSet T f).trans ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, e1]

/-- **THE SUM OF THE SQUARES OVER ALL MOVES UNDER THE EXCHANGE OF PARTS**: the gain is the sum over
    the moves at the inner sites of the weight of the part times the squares of the differences of
    the rows; the error is of the fourth order at the inner sites and the weight itself at the
    rim. -/
theorem moveSum_exchanged_le (hc : Inside c) (hn1 : 1 ≤ n) (hn : n ≤ 2 * l)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * n : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) :
    moveSum (boxSquares b c) (swapField e U₁ U₂) + moveSum (boxSquares b c) (swapField e U₂ U₁) +
        ∑ p : (Fin 4 → Bool) × Site4D N, onSet I (partWeight e) p.2 * rowGap b c U₁ U₂ p ≤
      moveSum (boxSquares b c) U₁ + moveSum (boxSquares b c) U₂ +
        224 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c *
          ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        304 * rowMass b c * ∑ z ∈ S \ I, w z := by
  obtain ⟨f, hf⟩ : ∃ f : Site4D N → ℝ, ∀ z, f z =
      partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 14 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 19 * rowMass b c := ⟨_, rfl⟩
  have one : ∀ p : (Fin 4 → Bool) × Site4D N,
      boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₁ U₂)) +
          boxSquares b c (pullBack (isoMap p.1 p.2) (swapField e U₂ U₁)) +
            onSet I (partWeight e) p.2 * rowGap b c U₁ U₂ p ≤
        boxSquares b c (pullBack (isoMap p.1 p.2) U₁) +
          boxSquares b c (pullBack (isoMap p.1 p.2) U₂) +
            (X * onSet I f p.2 + Y * onSet (S \ I) w p.2) := by
    intro p
    by_cases hI : p.2 ∈ I
    · have h1 := inner_move_le (b := b) hc hn1 hn h hT hL hI
      have h2 : p.2 ∉ S \ I := fun h3 ↦ (mem_sdiff.mp h3).2 hI
      rw [onSet_mem hI, onSet_mem hI, onSet_notMem h2, hf, mul_zero, add_zero, hX]
      exact h1
    · by_cases hS : p.2 ∈ S
      · have h1 := rim_move_le (b := b) hc hn1 hn h hT hL hS hI
        rw [onSet_notMem hI, onSet_notMem hI, onSet_mem (mem_sdiff.mpr ⟨hS, hI⟩), zero_mul,
          mul_zero, add_zero, zero_add, hY]
        exact h1
      · have h2 : p.2 ∉ S \ I := fun h3 ↦ hS (mem_sdiff.mp h3).1
        have h3 := off_move_eq (b := b) hc hn h hS U₁ U₂
        have h4 := off_move_eq (b := b) hc hn h hS U₂ U₁
        rw [h3, h4, onSet_notMem hI, onSet_notMem hI, onSet_notMem h2]
        exact le_of_eq (by ring)
  have total := sum_le_sum fun p (_ : p ∈ (univ : Finset ((Fin 4 → Bool) × Site4D N))) ↦ one p
  have s1 : ∑ p : (Fin 4 → Bool) × Site4D N, onSet I f p.2 = 16 * ∑ z ∈ I, f z :=
    sum_moves_onSet I f
  have s2 : ∑ p : (Fin 4 → Bool) × Site4D N, onSet (S \ I) w p.2 = 16 * ∑ z ∈ S \ I, w z :=
    sum_moves_onSet _ _
  have s3 : ∑ z ∈ I, f z =
      ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) :=
    sum_congr rfl fun z _ ↦ hf z
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, s1, s2, s3] at total
  unfold moveSum
  refine total.trans (le_of_eq ?_)
  rw [hX, hY]
  ring

end Moves

/-! ## Section 5. The differences of the plaquettes by the gain of the squares -/

section Gaps

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l : ℕ} {e : Site4D N → ℝ}
  {U₁ U₂ : Link4D N → SU2Group} {A I S : Finset (Site4D N)} {w β τ q : Site4D N → ℝ} {T₀ : ℝ}

/-- The square of the difference of one plaquette of two fields. -/
def plaqGap (U₁ U₂ : Link4D N → SU2Group) (P : Plaquette4D N) : ℝ :=
  ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2

omit [∀ μ, NeZero (N μ)] in
theorem plaqGap_nonneg (U₁ U₂ : Link4D N → SU2Group) (P : Plaquette4D N) :
    0 ≤ plaqGap U₁ U₂ P := sq_nonneg _

/-- The difference of a plaquette near a site of `S` is at most twice the size of the site. -/
theorem plaqGap_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) {z : Site4D N}
    (hz : z ∈ S) {P : Plaquette4D N} (hP : P ∈ nearSquares l z) : plaqGap U₁ U₂ P ≤ 4 := by
  have h1 := h.one z hz P hP
  have h2 := h.two z hz P hP
  have h3 := (data_numbers h hT hz).2.2
  have h4 : ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [h1, h2, h3]
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (le_of_eq ?_)
  norm_num

/-- Sums over all plaquettes of a function of the first corner. -/
theorem sum_plaqs_onSet (T : Finset (Site4D N)) (f : Site4D N → ℝ) :
    ∑ P : Plaquette4D N, onSet T f P.1 = 6 * ∑ z ∈ T, f z := by
  have h4 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have h5 : ∀ z : Site4D N, ∑ _d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, onSet T f z =
      6 * onSet T f z := by
    intro z
    rw [sum_const, card_univ, h4, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun z _ ↦ h5 z).trans ?_
  rw [← mul_sum, sum_onSet]

/-- The sites of `A` are inner and lie in `S`. -/
theorem deep_mem (h : PartsData l e U₁ U₂ A I S w β τ q T₀) {z : Site4D N} (hz : z ∈ A) :
    z ∈ I ∧ z ∈ S :=
  have h1 := h.deep z hz z (close_self l z)
  ⟨h1, h.inner z h1⟩

/-- The weights on `S` are those on `A` and those on the rest. -/
theorem onSet_split (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (f : Site4D N → ℝ)
    (z : Site4D N) : onSet S f z = onSet A f z + onSet (S \ A) f z := by
  by_cases hA : z ∈ A
  · have h1 : z ∉ S \ A := fun h2 ↦ (mem_sdiff.mp h2).2 hA
    rw [onSet_mem hA, onSet_mem (deep_mem h hA).2, onSet_notMem h1, add_zero]
  · by_cases hS : z ∈ S
    · rw [onSet_notMem hA, onSet_mem hS, onSet_mem (mem_sdiff.mpr ⟨hS, hA⟩), zero_add]
    · have h1 : z ∉ S \ A := fun h2 ↦ hS (mem_sdiff.mp h2).1
      rw [onSet_notMem hA, onSet_notMem hS, onSet_notMem h1, zero_add]

theorem onSet_weight_nonneg (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (T : Finset (Site4D N))
    (z : Site4D N) : 0 ≤ onSet T (partWeight e) z :=
  onSet_nonneg (fun y _ ↦ partWeight_nonneg h y) z

/-- **THE PLAQUETTES NEAR THE WALL**: their differences cost at most a number times the weights of
    their sites. -/
theorem rim_gap_le (hl : 0 < l) (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) :
    ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P ≤ 24 * ∑ z ∈ S \ A, w z := by
  have one : ∀ P : Plaquette4D N, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      onSet (S \ A) w P.1 * 4 := by
    intro P
    by_cases hP : P.1 ∈ S \ A
    · have hS := (mem_sdiff.mp hP).1
      rw [onSet_mem hP, onSet_mem hP]
      exact mul_le_mul (weight_le_site h hT hS (close_self l P.1))
        (plaqGap_le h hT hS (self_mem_nearSquares hl P)) (plaqGap_nonneg _ _ _)
        (data_weight h hS).1.le
    · exact le_of_eq (by rw [onSet_notMem hP, onSet_notMem hP, zero_mul, zero_mul])
  refine (sum_le_sum fun P _ ↦ one P).trans (le_of_eq ?_)
  rw [← sum_mul, sum_plaqs_onSet]
  ring

/-- **THE DIFFERENCES OF THE PLAQUETTES NEAR ALL INNER SITES** by those of the plaquettes
    themselves. -/
theorem sum_gapSize_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) :
    ∑ z ∈ I, partWeight e z * gapSize l U₁ U₂ z ^ 2 ≤ 8 * (4 * (l : ℝ) + 2) ^ 4 *
      ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P := by
  classical
  have h1 : ∀ z ∈ I, partWeight e z * gapSize l U₁ U₂ z ^ 2 ≤
      ∑ P ∈ nearSquares l z, 2 * (onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P) := by
    intro z hz
    rw [sq_gapSize, mul_sum]
    refine sum_le_sum fun P hP ↦ ?_
    have h2 : Close l z P.1 := (mem_nearSquares.mp hP).1
    have h3 : P.1 ∈ S := by
      by_contra h4
      exact (h.pos z hz).ne' (h.off P.1 h4 z (close_symm h2))
    rw [onSet_mem h3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_le_near h hT hz h2).1 (sq_nonneg _)
  refine (sum_le_sum h1).trans ?_
  have h5 : ∑ z ∈ I, ∑ P ∈ nearSquares l z,
        2 * (onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P) =
      ∑ P : Plaquette4D N, ∑ _z ∈ I.filter (fun z ↦ P ∈ nearSquares l z),
        2 * (onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P) :=
    sum_comm' fun z P ↦ ⟨fun hz ↦ ⟨mem_filter.mpr hz, mem_univ P⟩, fun hz ↦ mem_filter.mp hz.1⟩
  rw [h5, mul_sum]
  refine sum_le_sum fun P _ ↦ ?_
  have h6 : (I.filter fun z ↦ P ∈ nearSquares l z).card ≤ 4 * (4 * l + 2) ^ 4 := by
    refine (card_le_card fun z hz ↦ ?_).trans (card_close_le l P.1 I)
    obtain ⟨h7, h8⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h7, (mem_nearSquares.mp h8).1⟩
  have h9 : ((I.filter fun z ↦ P ∈ nearSquares l z).card : ℝ) ≤ 4 * (4 * (l : ℝ) + 2) ^ 4 := by
    exact_mod_cast h6
  have h10 : 0 ≤ onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    mul_nonneg (onSet_weight_nonneg h S P.1) (plaqGap_nonneg _ _ _)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h9 (mul_nonneg zero_le_two h10)).trans (le_of_eq ?_)
  ring

/-- The differences of the plaquettes near one site are bounded by their number. -/
theorem sq_gapSize_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    {z : Site4D N} (hz : z ∈ S) : gapSize l U₁ U₂ z ^ 2 ≤ 24 * (4 * (l : ℝ) + 2) ^ 4 := by
  have h1 : ((nearSquares l z).card : ℝ) ≤ 6 * (4 * (l : ℝ) + 2) ^ 4 := by
    exact_mod_cast card_nearSquares_le l z
  rw [sq_gapSize]
  refine (sum_le_card_nsmul _ _ 4 fun P hP ↦ plaqGap_le h hT hz hP).trans ?_
  rw [nsmul_eq_mul]
  linarith only [h1]

/-- **THE SITES OF THE THIRD ORDER**: the sum over `S` of the weights times the number of the site
    and the squares of the differences of the plaquettes near it. -/
theorem sum_sites_le (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) :
    ∑ z ∈ S, (onSet I (partWeight e) z + onSet (S \ I) w z) *
        (siteSize (q z) (β z) (τ z) * β z ^ 2 + gapSize l U₁ U₂ z ^ 2) ≤
      ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        8 * (4 * (l : ℝ) + 2) ^ 4 * ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P +
          25 * (4 * (l : ℝ) + 2) ^ 4 * ∑ z ∈ S \ I, w z := by
  have hIS : I ⊆ S := fun z hz ↦ h.inner z hz
  have ha : (1 : ℝ) ≤ (4 * (l : ℝ) + 2) ^ 4 := by
    refine one_le_pow₀ ?_
    linarith only [Nat.cast_nonneg (α := ℝ) l]
  rw [← sum_sdiff hIS]
  have k1 : ∑ z ∈ I, (onSet I (partWeight e) z + onSet (S \ I) w z) *
        (siteSize (q z) (β z) (τ z) * β z ^ 2 + gapSize l U₁ U₂ z ^ 2) =
      ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        ∑ z ∈ I, partWeight e z * gapSize l U₁ U₂ z ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    have h1 : z ∉ S \ I := fun h2 ↦ (mem_sdiff.mp h2).2 hz
    rw [onSet_mem hz, onSet_notMem h1]
    ring
  have k2 : ∑ z ∈ S \ I, (onSet I (partWeight e) z + onSet (S \ I) w z) *
        (siteSize (q z) (β z) (τ z) * β z ^ 2 + gapSize l U₁ U₂ z ^ 2) ≤
      25 * (4 * (l : ℝ) + 2) ^ 4 * ∑ z ∈ S \ I, w z := by
    rw [mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    obtain ⟨hS, hI⟩ := mem_sdiff.mp hz
    rw [onSet_notMem hI, onSet_mem hz, zero_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (data_weight h hS).1.le
    have h1 := sq_gapSize_le h hT hS
    have n1 := (data_numbers h hT hS).1
    have h2 := h.small z hS
    have h3 := (h.size z hS).trans (data_parts h hS).1
    have h4 : β z ^ 2 ≤ 1 :=
      pow_le_one₀ (h.dist z hS).le (by linarith only [n1, h.dist z hS])
    have h5 : siteSize (q z) (β z) (τ z) * β z ^ 2 ≤ 1 := by
      refine (mul_le_of_le_one_right h3 h4).trans ?_
      linarith only [h2, h3, hT]
    linarith only [h1, h5, ha]
  have k3 := sum_gapSize_le h hT
  rw [k1]
  linarith only [k2, k3]

end Gaps

/-! ## Section 6. The gain and the total -/

section Total

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n m l K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*}
  [Fintype α] {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {e : Site4D N → ℝ}
  {U₁ U₂ : Link4D N → SU2Group} {A I S : Finset (Site4D N)} {w β τ q : Site4D N → ℝ} {T₀ : ℝ}
  {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} {τ' W C : ℝ}

/-- **THE DIFFERENCES OF THE PLAQUETTES BY THE GAIN OF THE SQUARES**: with the weights of the parts,
    the plaquettes at the sites of `A` part by at most a number times the gain of the moves at the
    inner sites, by what the plaquettes near the wall part, and by a term of the fourth order. -/
theorem gain_le (hc : Inside c) (hm : m + 1 ≤ 2 * l) (hn : 1 ≤ n)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1) (hτ : 0 ≤ τ')
    (hN : ∀ κ, 2 * m + 2 < N κ) (hω : ∀ P p a, 0 ≤ ω P p a)
    (hsee : ∀ P, SeesPlaquette b c (ω P) (nearMoves n m P) τ' P) (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W)
    (hC : ∀ p a, ∑ P, ω P p a ≤ C)
    (hE : gapError n m W τ' T₀ * (6 * (2 * (m : ℝ) + 2) ^ 4) ≤ 1 / 4) :
    ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      16 * C * ∑ p : (Fin 4 → Bool) × Site4D N,
          onSet I (partWeight e) p.2 * rowGap b c U₁ U₂ p +
        ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P +
          12 * gapRest n m W τ' *
            ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Plaquette4D N → ℝ, ∀ P, v P = onSet A (partWeight e) P.1 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Plaquette4D N → ℝ, ∀ P, u P = 2 * onSet I (partWeight e) P.1 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : (Fin 4 → Bool) × Site4D N → ℝ,
      ∀ p, k p = 2 * onSet I (partWeight e) p.2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : Plaquette4D N → ℝ, ∀ P, q' P = q P.1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : Plaquette4D N → ℝ, ∀ P, β' P = β P.1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site4D N → ℝ, ∀ z, f z =
      partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) := ⟨_, fun _ ↦ rfl⟩
  have v0 : ∀ P, 0 ≤ v P := fun P ↦ by
    rw [hv]
    exact onSet_weight_nonneg h A P.1
  have u0 : ∀ P, 0 ≤ u P := fun P ↦ by
    rw [hu]
    exact mul_nonneg zero_le_two (onSet_weight_nonneg h I P.1)
  have k0 : ∀ p, 0 ≤ k p := fun p ↦ by
    rw [hk]
    exact mul_nonneg zero_le_two (onSet_weight_nonneg h I p.2)
  have mem : ∀ P, 0 < v P → P.1 ∈ A := by
    intro P h1
    by_contra h2
    rw [hv, onSet_notMem h2] at h1
    exact lt_irrefl _ h1
  have near : ∀ z y, z ∈ A → Close l z y → y ∈ I ∧ partWeight e z ≤ 2 * partWeight e y :=
    fun z y hz hy ↦ ⟨h.deep z hz y hy, (weight_le_near h hT (deep_mem h hz).1 hy).1⟩
  have vu : ∀ P P', squaresIn (around m P.1) P' → v P ≤ u P' := by
    intro P P' hP'
    by_cases hA : P.1 ∈ A
    · obtain ⟨h1, h2⟩ := near P.1 P'.1 hA (close_around hm hP'.1)
      rw [hv, hu, onSet_mem hA, onSet_mem h1]
      exact h2
    · rw [hv, onSet_notMem hA]
      exact u0 P'
  have vk : ∀ P, ∀ p ∈ nearMoves n m P, v P ≤ k p := by
    intro P p hp
    by_cases hA : P.1 ∈ A
    · have h3 := (mem_filter.mp hp).2 (fun _ ↦ 0) fun _ ↦ hn
      rw [onSites_origin] at h3
      obtain ⟨h1, h2⟩ := near P.1 p.2 hA (close_around hm h3)
      rw [hv, hk, onSet_mem hA, onSet_mem h1]
      exact h2
    · rw [hv, onSet_notMem hA]
      exact k0 p
  have hT1 : T₀ ≤ 1 := by linarith only [hT]
  have g := gaps_le_rows (w := b) hc hτ hN hn hω hsee hW0 hW hC (U₁ := U₁) (U₂ := U₂) (v := v)
    (u := u) (q := q') (β := β') (k := k) (t := T₀) v0 u0 k0 vu vk hT1
    (fun P hP ↦ by
      have hS := (deep_mem h (mem P hP)).2
      rw [hq']
      exact ⟨h.size P.1 hS, (data_parts h hS).1.trans (h.small P.1 hS)⟩)
    (fun P hP ↦ by
      rw [hβ']
      exact (h.dist P.1 (deep_mem h (mem P hP)).2).le)
    (fun P hP k hk ↦ by
      have hS := (deep_mem h (mem P hP)).2
      obtain ⟨h1, h2⟩ := (mem_filter.mp hk).2
      have h3 : (k.1, k.2) ∈ nearLinks l P.1 :=
        mem_nearLinks (close_around hm h1) (close_around hm h2)
      rw [hβ', norm_sub_rev]
      exact h.links P.1 hS k h3)
    fun P hP P' hP' ↦ by
      have hS := (deep_mem h (mem P hP)).2
      rw [hq']
      exact ⟨h.one P.1 hS P' (nearSquares_of_around hm hP'),
        h.two P.1 hS P' (nearSquares_of_around hm hP')⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ p : (Fin 4 → Bool) × Site4D N,
      onSet I (partWeight e) p.2 * rowGap b c U₁ U₂ p := ⟨_, rfl⟩
  have g0 : ∑ P, v P *
      ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 = X := by
    rw [hX]
    exact sum_congr rfl fun P _ ↦ congrArg (· * plaqGap U₁ U₂ P) (hv P)
  have g1 : ∑ p, k p * ∑ a, ‖boxRow b c (pullBack (isoMap p.1 p.2) U₂) a -
      boxRow b c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2 = 2 * G := by
    rw [hG, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hk, mul_assoc]
    rfl
  have g2 : ∑ P, u P *
      ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 ≤ 2 * (X + Y) := by
    rw [hX, hY, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun P _ ↦ ?_
    have h1 : onSet I (partWeight e) P.1 ≤ onSet S (partWeight e) P.1 := by
      by_cases hI : P.1 ∈ I
      · exact le_of_eq (by rw [onSet_mem hI, onSet_mem (h.inner _ hI)])
      · rw [onSet_notMem hI]
        exact onSet_weight_nonneg h S P.1
    rw [onSet_split h] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (plaqGap_nonneg U₁ U₂ P)
    have h3 : u P * plaqGap U₁ U₂ P = 2 * (onSet I (partWeight e) P.1 * plaqGap U₁ U₂ P) := by
      rw [hu, mul_assoc]
    change u P * plaqGap U₁ U₂ P ≤ _
    rw [h3]
    linarith only [h2]
  have f0 : ∀ z ∈ I, 0 ≤ f z := fun z hz ↦ by
    have hS := h.inner z hz
    rw [hf]
    exact mul_nonneg (partWeight_nonneg h z)
      (mul_nonneg (sq_nonneg _) ((h.size z hS).trans (data_parts h hS).1))
  have g3 : ∑ P, v P * (q' P * β' P) ^ 2 ≤ 6 * ∑ z ∈ I, f z := by
    rw [← sum_plaqs_onSet]
    refine sum_le_sum fun P _ ↦ ?_
    rw [hv, hq', hβ']
    by_cases hA : P.1 ∈ A
    · obtain ⟨hI, hS⟩ := deep_mem h hA
      rw [onSet_mem hA, onSet_mem hI, hf]
      refine mul_le_mul_of_nonneg_left ?_ (partWeight_nonneg h _)
      have h1 := h.size P.1 hS
      have h2 : q P.1 ^ 2 ≤ siteSize (q P.1) (β P.1) (τ P.1) := by
        refine le_trans ?_ (data_parts h hS).1
        rw [sq]
        exact mul_le_of_le_one_right h1 (data_numbers h hT hS).2.2
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    · rw [onSet_notMem hA, zero_mul]
      exact onSet_nonneg f0 _
  have e3 : ∑ z ∈ I, f z =
      ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) :=
    sum_congr rfl fun z _ ↦ hf z
  have X0 : 0 ≤ X := by
    rw [hX]
    exact sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h A _) (plaqGap_nonneg _ _ _)
  have Y0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h _ _) (plaqGap_nonneg _ _ _)
  obtain ⟨E, hEd⟩ : ∃ E, E = gapError n m W τ' T₀ * (6 * (2 * (m : ℝ) + 2) ^ 4) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by
    rw [hEd]
    exact mul_nonneg (gapError_nonneg hW0 hτ T₀) (by positivity)
  rw [← hEd] at hE g
  have g4 := (mul_le_mul_of_nonneg_left g2 E0).trans
    (mul_le_mul_of_nonneg_right hE (mul_nonneg zero_le_two (add_nonneg X0 Y0)))
  have g5 := mul_le_mul_of_nonneg_left g3 (gapRest_nonneg (n := n) (m := m) hW0 hτ)
  rw [g0, g1] at g
  rw [← hX, ← hY, ← hG, ← e3]
  linarith only [g, g4, g5]

end Total

/-! ## Section 7. The action of the four fields -/

section Action

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n m l K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*}
  [Fintype α] {b : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {e : Site4D N → ℝ}
  {U₁ U₂ : Link4D N → SU2Group} {A I S : Finset (Site4D N)} {w β τ q : Site4D N → ℝ} {T₀ : ℝ}
  {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} {τ' W C : ℝ}

/-- **THE FIELDS WITH EXCHANGED PARTS ARE AS CLEAN AS THE FIELDS**, if the number of a site is small
    beside the clean size. -/
theorem exchanged_clean (hl : 0 < l) (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT : 16 * T₀ ≤ 1)
    {t : ℝ} (hTt : 19 * T₀ ≤ t) {B : Set (Site4D N)} (h1 : CleanOn (offOne quatHom) t B U₁)
    (h2 : CleanOn (offOne quatHom) t B U₂) (i : Fin 4) :
    CleanOn (offOne quatHom) t B (fieldOf (exchanged e U₁ U₂) i) := by
  intro y μ ν hμν b1 b2 b3 b4
  by_cases hS : y ∈ S
  · -- near a site of the parts
    have key : ∀ {η f f' : ℝ}, NearSite l e U₁ U₂ y η f f' (w y) (β y) (τ y) (q y)
        (gapSize l U₁ U₂ y) → offOne quatHom (loop (fieldOf (exchanged e U₁ U₂) i) y μ ν) ≤ t := by
      intro η f f' hN
      have k1 := (square_near hN hμν (close_self l y) (close_shift hl y μ) (close_shift hl y ν)
        (close_shift_shift hl y hμν)).2 i
      have k2 : offOne quatHom (loop (fieldOf (exchanged e U₁ U₂) i) y μ ν) =
          ‖(quat4 (loop (exchanged e U₁ U₂) y μ ν) - 1) i‖ := rfl
      rw [k2]
      refine k1.trans (le_trans ?_ hTt)
      have k3 := h.small y hS
      unfold siteSize at k3
      have k4 := sq_nonneg (τ y - β y)
      have k5 : 0 ≤ 16 * β y ^ 2 + 4 * (τ y * β y) :=
        add_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg hN.slope hN.dist.le))
      have k6 := mul_le_mul_of_nonneg_right hN.weight_le k5
      linarith only [k3, k4, k6, hN.size, sq_nonneg (β y), sq_nonneg (τ y)]
    by_cases hI : y ∈ I
    · exact key (near_inner h hT hI)
    · exact key (near_rim h hT hS hI)
  · -- away from the parts
    have off : ∀ (V V' : Link4D N → SU2Group) (z : Site4D N) (κ : Fin 4), Close l y z →
        swapField e V V' (z, κ) = V (z, κ) := fun V V' z κ hz ↦
      swapField_of_zero (h.off y hS z hz)
    have same : ∀ V V' : Link4D N → SU2Group,
        loop (swapField e V V') y μ ν = loop V y μ ν := by
      intro V V'
      unfold loop
      rw [off V V' y μ (close_self l y), off V V' _ ν (close_shift hl y μ),
        off V V' _ μ (close_shift hl y ν), off V V' y ν (close_self l y)]
    fin_cases i
    · exact h1 y μ ν hμν b1 b2 b3 b4
    · change offOne quatHom (loop (swapField e U₁ U₂) y μ ν) ≤ t
      rw [same]
      exact h1 y μ ν hμν b1 b2 b3 b4
    · change offOne quatHom (loop (swapField e U₂ U₁) y μ ν) ≤ t
      rw [same]
      exact h2 y μ ν hμν b1 b2 b3 b4
    · exact h2 y μ ν hμν b1 b2 b3 b4

/-- The number of the sites near a site, to the fourth power of the cell. -/
def cellCount (l : ℕ) : ℝ := (4 * (l : ℝ) + 2) ^ 4

/-- The number of the third order for tiles of the side `l`. -/
def thirdNumber (l : ℕ) (H₀ H₁ T₀ : ℝ) : ℝ :=
  26244 * (l : ℝ) ^ 4 * ((H₀ + 57600 * H₁ * l * T₀) * (11059200 ^ 2 * (l : ℝ) ^ 4))

theorem one_le_cellCount (l : ℕ) : 1 ≤ cellCount l := by
  unfold cellCount
  refine one_le_pow₀ ?_
  linarith only [Nat.cast_nonneg (α := ℝ) l]

/-- **WHAT AN ACTION IS BESIDE ITS SQUARES HAS A SECOND DIFFERENCE OF THE THIRD ORDER** over the
    four fields: by a small number times the weighted sums over the sites. -/
theorem rest_exchanged_le (hc : Inside c) {t ζ ζ' : ℝ} (h0 : 0 ≤ t) (hζ : 0 ≤ ζ) {D : ℕ}
    (hD : n + 1 ≤ D) (hl : D + 1 ≤ l) (T : TileNumbers N l K mt r) {F : (Link4D N → SU2Group) → ℝ}
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D ζ F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour (fun V ↦ F V - moveSum (boxSquares b c) V) H₀ H₁ s₀)
    (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁) (h : PartsData l e U₁ U₂ A I S w β τ q T₀) (hT0 : 0 ≤ T₀)
    (hT : 16 * T₀ ≤ 1)
    (hTl : 28800 * (l : ℝ) * T₀ ≤ 1) (hs0 : 57600 * (l : ℝ) * T₀ ≤ s₀) (hTt : 19 * T₀ ≤ t)
    (hU₁ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₁)
    (hU₂ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₂)
    (hin : ∀ z, e z ≠ 0 → ∀ ν, z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) :
    F (swapField e U₁ U₂) - moveSum (boxSquares b c) (swapField e U₁ U₂) +
        (F (swapField e U₂ U₁) - moveSum (boxSquares b c) (swapField e U₂ U₁)) ≤
      F U₁ - moveSum (boxSquares b c) U₁ + (F U₂ - moveSum (boxSquares b c) U₂) +
        thirdNumber l H₀ H₁ T₀ *
          (∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
            8 * cellCount l * ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P +
              25 * cellCount l * ∑ z ∈ S \ I, w z) + 4 * exchangeError K l ζ ζ' := by
  classical
  have hl0 : 0 < l := by omega
  have tight := tight_boxSet (0 : Site4D N) n
  have reads := boxSquares_reads (N := N) (w := b) hc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Link4D N → SU2Group) → ℝ,
      Φ = fun V ↦ F V - moveSum (boxSquares b c) V := ⟨_, rfl⟩
  have k1 : LinkExchange (offOne quatHom) (t + 4 * t) D ζ Φ := by
    have k := linkExchange_sub hF (linkExchange_mono hD le_rfl
      (linkExchange_moveSum (δ := offOne quatHom) tight reads (t + 4 * t)))
    rw [hΦ]
    rwa [add_zero] at k
  have k2 : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' Φ := by
    have k := boxExchange_sub hF' (boxExchange_mono hD le_rfl
      (boxExchange_moveSum (δ := offOne quatHom) tight reads t ((K + 1) * l)))
    rw [hΦ]
    rwa [add_zero] at k
  have k3 : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V := by
    intro g V
    rw [hΦ]
    change F (gaugeTransform4D g V) - moveSum (boxSquares b c) (gaugeTransform4D g V) =
      F V - moveSum (boxSquares b c) V
    rw [hg, moveSum_gauge (E := boxSquares b c) fun g V ↦ boxSquares_gauge g V]
  have k4 : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V := by
    intro σ v V
    rw [hΦ]
    change F (pullBack (isoMap σ v) V) - moveSum (boxSquares b c) (pullBack (isoMap σ v) V) =
      F V - moveSum (boxSquares b c) V
    rw [hiso, moveSum_isoMap]
  have k5 : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V := by
    intro v V
    rw [moveBy_eq_isoMap, k4]
  -- the parts and the factors of the sites
  obtain ⟨η, hη⟩ : ∃ η : Site4D N → ℝ, ∀ z, η z = if z ∈ I then e z else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site4D N → ℝ, ∀ z, f z = if z ∈ I then e z else w z := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : Site4D N → ℝ, ∀ z, f' z = if z ∈ I then 1 - e z else 1 :=
    ⟨_, fun _ ↦ rfl⟩
  have hloc : ∀ z ∈ S, NearSite l e U₁ U₂ z (η z) (f z) (f' z) (w z) (β z) (τ z) (q z)
      (gapSize l U₁ U₂ z) := by
    intro z hz
    by_cases hI : z ∈ I
    · rw [hη, hf, hf', ite_eq_left hI, ite_eq_left hI, ite_eq_left hI]
      exact near_inner h hT hI
    · rw [hη, hf, hf', ite_eq_right hI, ite_eq_right hI, ite_eq_right hI]
      exact near_rim h hT hz hI
  have zero : ∀ (z : Site4D N) (ν : Fin 4), swapField e U₁ U₂ (z, ν) ≠ U₁ (z, ν) ∨
      U₂ (z, ν) ≠ swapField e U₂ U₁ (z, ν) → e z ≠ 0 := by
    intro z ν h1 h2
    rcases h1 with h1 | h1
    · exact h1 (swapField_of_zero h2)
    · exact h1 (swapField_of_zero h2).symm
  have lS : ∀ z ν, swapField e U₁ U₂ (z, ν) ≠ U₁ (z, ν) ∨ U₂ (z, ν) ≠ swapField e U₂ U₁ (z, ν) →
      z ∈ S := by
    intro z ν h1
    by_contra h2
    exact zero z ν h1 (h.off z h2 z (close_self l z))
  have hl1 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have main := abs_exchanged_le (Φ := Φ) h0 hζ hl T k1 k2 k3 k5 k4 (by rw [hΦ]; exact hs) hH₀ hH₁
    (exchanged_clean hl0 h hT hTt hU₁ hU₂) (fun z ν h1 ↦ hin z (zero z ν h1) ν) lS hloc
    (fun z hz ↦ (mul_le_mul_of_nonneg_left (h.small z hz) (by positivity)).trans hTl)
    fun z hz ↦ (mul_le_mul_of_nonneg_left (h.small z hz) (by positivity)).trans hs0
  -- the sum over the sites
  have site0 : ∀ z ∈ S, 0 ≤ siteSize (q z) (β z) (τ z) := fun z hz ↦
    (h.size z hz).trans (data_parts h hz).1
  have ff : ∀ z ∈ S, f z * f' z = onSet I (partWeight e) z + onSet (S \ I) w z := by
    intro z hz
    by_cases hI : z ∈ I
    · have h1 : z ∉ S \ I := fun h2 ↦ (mem_sdiff.mp h2).2 hI
      rw [hf, hf', ite_eq_left hI, ite_eq_left hI, onSet_mem hI, onSet_notMem h1, add_zero]
      rfl
    · rw [hf, hf', ite_eq_right hI, ite_eq_right hI, onSet_notMem hI,
        onSet_mem (mem_sdiff.mpr ⟨hz, hI⟩), zero_add, mul_one]
  have ff0 : ∀ z ∈ S, 0 ≤ onSet I (partWeight e) z + onSet (S \ I) w z := fun z _ ↦
    add_nonneg (onSet_weight_nonneg h I z)
      (onSet_nonneg (fun y hy ↦ (data_weight h (mem_sdiff.mp hy).1).1.le) z)
  have hH : 0 ≤ (H₀ + 57600 * H₁ * l * T₀) * (11059200 ^ 2 * (l : ℝ) ^ 4) := by positivity
  have dens : ∑ z ∈ S, (H₀ + 57600 * H₁ * l * siteSize (q z) (β z) (τ z)) *
        (11059200 ^ 2 * (l : ℝ) ^ 4) *
          (f z * f' z * (siteSize (q z) (β z) (τ z) * β z ^ 2 + gapSize l U₁ U₂ z ^ 2)) ≤
      (H₀ + 57600 * H₁ * l * T₀) * (11059200 ^ 2 * (l : ℝ) ^ 4) *
        (∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
          8 * cellCount l * ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P +
            25 * cellCount l * ∑ z ∈ S \ I, w z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sites_le h hT) hH)
    rw [mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [ff z hz]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (mul_nonneg (ff0 z hz) (add_nonneg (mul_nonneg (site0 z hz) (sq_nonneg _)) (sq_nonneg _)))
    have h1 := mul_le_mul_of_nonneg_left (h.small z hz)
      (by positivity : 0 ≤ 57600 * H₁ * (l : ℝ))
    linarith only [h1]
  have last := mul_le_mul_of_nonneg_left dens (by positivity : 0 ≤ 26244 * (l : ℝ) ^ 4)
  have h2 := (abs_le.mp main).1
  have e1 : ∀ V, Φ V = F V - moveSum (boxSquares b c) V := fun V ↦ by rw [hΦ]
  rw [e1, e1, e1, e1] at h2
  unfold thirdNumber exchangeError
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) *
      (((K : ℝ) + 1) * l) ^ 4 := ⟨_, rfl⟩
  rw [← hQ] at h2 ⊢
  linarith only [h2, last]

/-- **TWO FIELDS EXCHANGE THEIR PARTS OVER AN ACTION NEAR ITS SQUARES.** Let `F` be an action with
    the two exchanges, unchanged by gauge transformations and by the moves of the torus, whose rest
    beside its sum of squares has small second differences near the unit field, and let the rows of
    the squares see every plaquette. Let the two fields and the parts `e` have the data of the sites
    (`PartsData`) and be clean in a box that holds the parts off its walls. Then the values at the
    two fields with exchanged parts, together with a small multiple of the weighted squares of the
    differences of the plaquettes at the sites of `A`, are at most those at the two fields, up to a
    term of the fourth order at the inner sites, the weights of the other sites, and the errors of
    the exchanges. -/
theorem exchanged_le (hc : Inside c) {t ζ ζ' : ℝ} (h0 : 0 ≤ t) (hζ : 0 ≤ ζ) {D : ℕ}
    (hD : n + 1 ≤ D) (hl : D + 1 ≤ l) (hn : 1 ≤ n) (hm : m + 1 ≤ 2 * l)
    (T : TileNumbers N l K mt r) {F : (Link4D N → SU2Group) → ℝ}
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D ζ F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ζ' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour (fun V ↦ F V - moveSum (boxSquares b c) V) H₀ H₁ s₀)
    (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁) (hτ : 0 ≤ τ') (hN : ∀ κ, 2 * m + 2 < N κ)
    (hω : ∀ P p a, 0 ≤ ω P p a)
    (hsee : ∀ P, SeesPlaquette b c (ω P) (nearMoves n m P) τ' P) (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W) (hC0 : 0 < C)
    (hC : ∀ p a, ∑ P, ω P p a ≤ C) (hT0 : 0 ≤ T₀) (hT : 16 * T₀ ≤ 1)
    (hL : ((17 * n : ℕ) : ℝ) ^ 2 * T₀ ≤ 1) (hTl : 28800 * (l : ℝ) * T₀ ≤ 1)
    (hs0 : 57600 * (l : ℝ) * T₀ ≤ s₀) (hTt : 19 * T₀ ≤ t)
    (hE : gapError n m W τ' T₀ * (6 * (2 * (m : ℝ) + 2) ^ 4) ≤ 1 / 4)
    (hQ : 256 * C * (cellCount l * thirdNumber l H₀ H₁ T₀) ≤ 1)
    (h : PartsData l e U₁ U₂ A I S w β τ q T₀)
    (hU₁ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₁)
    (hU₂ : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U₂)
    (hin : ∀ z, e z ≠ 0 → ∀ ν, z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) :
    F (swapField e U₁ U₂) + F (swapField e U₂ U₁) +
        C⁻¹ / 32 * ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P ≤
      F U₁ + F U₂ + (224 * ((17 * n : ℕ) : ℝ) ^ 4 * rowMass b c + C⁻¹ * (1 + gapRest n m W τ')) *
          ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) +
        (304 * rowMass b c + 3 * C⁻¹) * ∑ z ∈ S \ A, w z + 4 * exchangeError K l ζ ζ' := by
  have hl0 : 0 < l := by omega
  have hn2 : n ≤ 2 * l := by omega
  have r1 := rest_exchanged_le hc h0 hζ hD hl T hF hF' hg hiso hs hH₀ hH₁ h hT0 hT hTl hs0 hTt hU₁
    hU₂ hin
  have r2 := moveSum_exchanged_le (b := b) hc hn hn2 h hT hL
  have r3 := gain_le (b := b) (ω := ω) hc hm hn h hT hτ hN hω hsee hW0 hW hC hE
  have r4 := rim_gap_le hl0 h hT
  have e1 : ∑ P, onSet S (partWeight e) P.1 * plaqGap U₁ U₂ P =
      ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P +
        ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [onSet_split h, add_mul]
  rw [e1] at r1
  have w0 : ∀ z ∈ S, 0 ≤ w z := fun z hz ↦ (data_weight h hz).1.le
  have r5 : ∑ z ∈ S \ I, w z ≤ ∑ z ∈ S \ A, w z :=
    sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (Finset.Subset.refl S) fun z hz ↦ (deep_mem h hz).1)
      fun z hz _ ↦ w0 z (mem_sdiff.mp hz).1
  have R0 : 0 ≤ ∑ z ∈ S \ I, w z := sum_nonneg fun z hz ↦ w0 z (mem_sdiff.mp hz).1
  have J0 : 0 ≤ ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) :=
    sum_nonneg fun z hz ↦ mul_nonneg (partWeight_nonneg h z) (mul_nonneg (sq_nonneg _)
      ((h.size z (h.inner z hz)).trans (data_parts h (h.inner z hz)).1))
  have X0 : 0 ≤ ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h A _) (plaqGap_nonneg _ _ _)
  have Y0 : 0 ≤ ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P :=
    sum_nonneg fun P _ ↦ mul_nonneg (onSet_weight_nonneg h _ _) (plaqGap_nonneg _ _ _)
  have B0 : 0 ≤ rowMass b c := rowMass_nonneg
  have g0 : 0 ≤ gapRest n m W τ' := gapRest_nonneg hW0 hτ
  have a1 := one_le_cellCount l
  have Q0 : 0 ≤ thirdNumber l H₀ H₁ T₀ := by
    unfold thirdNumber
    positivity
  -- letters for the sums and the numbers
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ P, onSet A (partWeight e) P.1 * plaqGap U₁ U₂ P := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ P, onSet (S \ A) (partWeight e) P.1 * plaqGap U₁ U₂ P := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ p : (Fin 4 → Bool) × Site4D N,
      onSet I (partWeight e) p.2 * rowGap b c U₁ U₂ p := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J =
      ∑ z ∈ I, partWeight e z * (β z ^ 2 * siteSize (q z) (β z) (τ z)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ z ∈ S \ I, w z := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = ∑ z ∈ S \ A, w z := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = rowMass b c := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = gapRest n m W τ' := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = cellCount l := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = thirdNumber l H₀ H₁ T₀ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 224 * ((17 * n : ℕ) : ℝ) ^ 4 * B := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = exchangeError K l ζ ζ' := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = C⁻¹ := ⟨_, rfl⟩
  have ν0 : 0 < ν := by
    rw [hν]
    exact inv_pos.mpr hC0
  have νC : ν * C = 1 := by
    rw [hν]
    exact inv_mul_cancel₀ hC0.ne'
  rw [← hX, ← hY, ← hJ, ← hR, ← ha, ← hQd, ← hZ] at r1
  rw [← hG, ← hJ, ← hR, ← hB, ← hM] at r2
  rw [← hX, ← hY, ← hG, ← hJ, ← hgd] at r3
  rw [← hY, ← hR'] at r4
  rw [← hR, ← hR'] at r5
  rw [← hR] at R0
  rw [← hJ] at J0
  rw [← hX] at X0
  rw [← hY] at Y0
  rw [← hB] at B0
  rw [← hgd] at g0
  rw [← ha] at a1
  rw [← hQd] at Q0
  rw [← ha, ← hQd] at hQ
  rw [← hX, ← hJ, ← hR', ← hB, ← hgd, ← hM, ← hZ, ← hν]
  -- the products
  have p1 : ν * X ≤ 16 * G + ν * Y + 12 * (ν * g * J) := by
    have k := mul_le_mul_of_nonneg_left r3 ν0.le
    have k2 : ν * (16 * C * G + Y + 12 * g * J) =
        16 * (ν * C) * G + ν * Y + 12 * (ν * g * J) := by ring
    rw [k2, νC] at k
    linarith only [k]
  have p2 : 256 * (a * Q) ≤ ν := by
    have k := mul_le_mul_of_nonneg_left hQ ν0.le
    have k2 : ν * (256 * C * (a * Q)) = ν * C * (256 * (a * Q)) := by ring
    rw [k2, νC, one_mul, mul_one] at k
    exact k
  have p3 : 256 * Q ≤ ν := by
    have k := mul_le_mul_of_nonneg_right a1 Q0
    linarith only [k, p2]
  have p4 := mul_le_mul_of_nonneg_right p2 (add_nonneg X0 Y0)
  have p5 := mul_le_mul_of_nonneg_right p3 J0
  have p6 := mul_le_mul_of_nonneg_right p2 R0
  have p7 := mul_le_mul_of_nonneg_left r4 ν0.le
  have p8 := mul_le_mul_of_nonneg_left r5 ν0.le
  have p9 := mul_le_mul_of_nonneg_left r5 B0
  have q1 : 0 ≤ ν * J := mul_nonneg ν0.le J0
  have q2 : 0 ≤ ν * g * J := mul_nonneg (mul_nonneg ν0.le g0) J0
  have q3 : 0 ≤ ν * R := mul_nonneg ν0.le R0
  linarith only [r1, r2, p1, p4, p5, p6, p7, p8, p9, q1, q2, q3]

end Action

end

end Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
