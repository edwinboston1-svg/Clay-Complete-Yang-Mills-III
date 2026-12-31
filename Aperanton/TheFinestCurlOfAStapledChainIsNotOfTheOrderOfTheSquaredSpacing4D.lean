/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
import Aperanton.FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D

/-!
# The finest curl of a stapled chain falls by `7/24` a step at some plaquette, not by `1/4`

Namespace `Aperanton.TheFinestCurlOfAStapledChainIsNotOfTheOrderOfTheSquaredSpacing4D`.

## What it binds

`LevelChain`: the least chain of `J` block steps of the stapled average over a coarse field, read at
the quadratic part of Wilson's action, with the sharpness `aSeq i` of each step; `u 0` is the coarse
field, `u J` the finest one, `h i` the current of the level `i`. `linPlaqCurl` is the curl at a
plaquette. The rows of the centred average in units of `1/384` (`rowR`, `rowCoef`), the curl form of
the coarse level, and the linear chain above every coarse field (`exists_linear_levelChain`).

## What it holds

1. ONE ROW OF THE PULL (`rowDot_zero_corner`): at the corner of a block without directions the pull
   of a current that annihilates the closed fields keeps the jumps of the current along the edges of
   the coarse lattice, with the factor `7/24` for each step (`backDiff_corner`, `jump_eq`).
2. THE FINEST CURL FROM BELOW (`exists_large_finest_curl`): over a checkerboard of two directions
   with all curls at most one, on any coarse torus whose first two sides are even, some plaquette of
   the finest lattice has a curl of at least `c (7/24) ^ J`, where `c` is a positive number of the
   least sharpness alone.
3. NO RATE BELOW `7/24` (`no_rate_below`, `no_rate_below_of_lifts`): for every `r < 7/24`, every
   number `K` and every power `p` there are a depth `J` and a chain of the constant sharpness `a`,
   over a coarse field with curls at most one, and also over the field that is one at a single
   coarse link, whose finest field has a curl above `K J ^ p r ^ J`. The squared spacing is `r =
   1/4`.

## From which hypotheses, and what supplies each

The equations of a chain (`LevelChain`), which `exists_linear_levelChain` (root 2775) supplies for
every coarse field, two even sides of the coarse torus, and a positive sharpness.

## The names that this module holds

`rowR_zero_corner`; `rowDot_zero_corner`; `edgeCorner`; `backDiff_pull_edge`;
`exists_backDiff_pull`; `exists_backDiff_level`; `abs_linOrientedCurl_le`; `abs_maxwellCur_le`;
`eq_maxwellCur_of_pair`; `jump_le_of_finest_curl`; `linkPair_add_smul_self`; `pairing_level`;
`energy_eq`; `payNum`; `payNum_pos`; `curlForm_le_energy`; `neg_one_pow_val_add_one`; `sgn`; `flip`;
`comp`; `board`; `abs_sgn`; `sgn_shift`; `linPlaqCurl_board`; `abs_comp_flip_le`;
`abs_linPlaqCurl_board_le`; `card_le_curlForm_board`; `sum_sgn_mul_backDiff`; `linkPair_board_le`;
`exists_jump_of_board`; `exists_large_finest_curl`; `exists_depth`; `no_rate_below`;
`no_rate_below_of_lifts`.

## The domain of the statement

Every coarse torus of four dimensions with two even sides, every sharpness `a > 0`, every depth. The
statement is on the linear chain of the stapled average.

## The proof

The current of the finest level is a signed sum of six curls of the finest field
(`current_le_curls`), so its jumps are at most twelve times the largest curl. The jumps of the
coarsest current come down to the finest level with the factor `(7/24) ^ J` along the edges of the
coarse lattice (`jump_eq`). The coarsest current of the checkerboard has a jump of a size free of
the depth, because the energy of the chain pays for the curl form of the coarse field with one
number (`curlForm_le_energy`) and the pairing of a current with the checkerboard reads its jumps
(`linkPair_board_le`).

## The constants at the values the hypotheses force

`payNum a = 1728/19 (1/a + 6912)` is near `6.3 · 10⁵`, so `c` is near `4 · 10 ^ (-7)`. AGAINST THE
QUANTITY IT STANDS BESIDE: `(7/24)/(1/4) = 7/6`, so the finest curl divided by the squared spacing
grows at least like `(7/6) ^ J`, a power of the ratio of the scales with the exponent `log₂ (7/6) =
0.222`.

## The row

Root 2854 has the largest finest curl of the lifts of a stapled chain falling like `1/2` a step, and
the square norm like the squared spacing. The step from `1/2` to `1/4` asked in clause (K) of
section 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md` at
every single plaquette is not taken by this average: its rate is `7/24` or slower. The rate `1/4` is
that of averages over whole cubes in frames, `LeastFieldOfAFramedStepOfAnySide4D`.

## The controls

The factor is a property of the rows of the stapled average at one kind of corner: for the average
with sixteen offsets (root 2923) the current of a step is an eighth of the coarse one at every link
and the factor is `1/8`. The forged claim puts `1/4` in the place of `7/24` in the row and is
refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps in section 11 of the page named above, for the
second hypothesis of the end theorem of SU(2) (root 2935): it says for which average the clause on
the finest plaquettes can be used.
-/

set_option autoImplicit false

namespace Aperanton.TheFinestCurlOfAStapledChainIsNotOfTheOrderOfTheSquaredSpacing4D

noncomputable section

open Finset Filter Topology
open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanBlockPropagatorCoercivity4D (Cube)
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl linOrientedCurl)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (rowR stepEquiv)
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D (rowCoef)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull ClosedNull closedNull_of_isPull curlMapLin linkNormSq_smul)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (LevelChain)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D (coarseCurlForm)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur linkPair_maxwellCur curlBack linPlaqCurl_eq_linOrientedCurl linOrientedCurl_self
    linOrientedCurl_swap)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (exists_linear_levelChain linkPair_eq_sum curlPair_eq_sum eq_of_sum_mul_eq)
open Aperanton.FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D
  (coarseCurlForm_level_le_real)

local notation "cornerSite" => Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv

/-! ## Section 1. The row of a cell at the corner without directions -/

/-- The rows of a cell at the corner without directions, in units of `1 / 384`. -/
theorem rowR_zero_corner (μ ν : Fin 4) :
    rowR μ (fun _ ↦ false) ν = 22 - if μ = ν then 112 else 0 := by
  revert μ ν
  decide +kernel

/-- **THE ROW AT THE CORNER WITHOUT DIRECTIONS** on differences with the sum zero: `-7/24` of the
    difference of the own direction. -/
theorem rowDot_zero_corner {D : Fin 4 → ℝ} (hD : ∑ μ, D μ = 0) (ν : Fin 4) :
    rowDot D (fun _ ↦ false) ν = -(7 / 24) * D ν := by
  have h : ∀ μ, rowCoef μ (fun _ ↦ false) ν * D μ =
      22 / 384 * D μ - if μ = ν then 7 / 24 * D μ else 0 := fun μ ↦ by
    unfold rowCoef
    rw [rowR_zero_corner]
    split_ifs with h
    · push_cast
      ring
    · push_cast
      ring
  unfold rowDot
  rw [Finset.sum_congr rfl fun μ _ ↦ h μ, Finset.sum_sub_distrib, ← Finset.mul_sum, hD,
    Finset.sum_ite_eq' Finset.univ ν (fun μ ↦ 7 / 24 * D μ)]
  simp only [Finset.mem_univ, ite_true, mul_zero]
  ring

/-! ## Section 2. The jump of a current along an edge of a block -/

/-- The corner that holds the direction `ν` alone. -/
def edgeCorner (ν : Fin 4) : Cube 4 := Function.update (fun _ ↦ false) ν true

/-- **THE JUMP OF THE PULL AT THE MIDDLE OF A COARSE LINK** is `7/24` of the jump of the current at
    the first end of the link: twice as slow a decrease per level, and more, as the eighth of a
    current that is spread evenly. -/
theorem backDiff_pull_edge {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (y : Site4D N) (ν : Fin 4) :
    backDiff h' (cornerSite (y, edgeCorner ν)) ν = 7 / 24 * backDiff h y ν := by
  have hb : edgeCorner ν ν = true := by
    unfold edgeCorner
    rw [Function.update_self]
  have e : Function.update (edgeCorner ν) ν false = fun _ ↦ false := by
    unfold edgeCorner
    rw [Function.update_idem]
    exact Function.update_eq_self ν (fun _ : Fin 4 ↦ false)
  rw [backDiff_apply, back_cellSite_of_true y (edgeCorner ν) ν hb, pull_block hcl hpull,
    pull_block hcl hpull, rowDot_of_true _ _ _ hb, e,
    rowDot_zero_corner (sum_backDiff_eq_zero hcl y)]
  ring

/-- The same on a lattice with doubled sides given by equations. -/
theorem exists_backDiff_pull {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (y : Site4D Nc) (ν : Fin 4) :
    ∃ y' : Site4D Nf, backDiff h' y' ν = 7 / 24 * backDiff h y ν := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact ⟨_, backDiff_pull_edge hcl hpull y ν⟩

/-- **THE JUMP THROUGH ALL LEVELS**: at every level there is a site where the jump along `ν` is
    `(7/24) ^ i` of the jump of the coarsest current at the given site. -/
theorem exists_backDiff_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ}
    {h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (h0 : ClosedNull (h 0))
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (x : Site4D Nc) (ν : Fin 4) :
    ∀ i, i ≤ J → ClosedNull (h i) ∧ ∃ y : Site4D (scaleBox4D i Nc),
      backDiff (h i) y ν = (7 / 24) ^ i * backDiff (h 0) x ν
  | 0, _ => ⟨h0, x, by rw [pow_zero, one_mul]⟩
  | i + 1, hi => by
      obtain ⟨hcl, y, hy⟩ := exists_backDiff_level Nc h0 hpull x ν i (by omega)
      have hN : ∀ μ, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
      obtain ⟨y', hy'⟩ := exists_backDiff_pull hN hcl (hpull i (by omega)) y ν
      exact ⟨closedNull_of_isPull hN hcl (hpull i (by omega)), y', by rw [hy', hy, pow_succ]; ring⟩

/-! ## Section 3. A current is at most six times the largest curl -/

/-- The oriented curl of two directions is at most the largest curl of a plaquette. -/
theorem abs_linOrientedCurl_le {N : Fin 4 → ℕ} {A : Link4D N → ℝ} {B : ℝ}
    (hB : ∀ P : Plaquette4D N, |linPlaqCurl A P| ≤ B) (y : Site4D N) {a b : Fin 4} (hab : a ≠ b) :
    |linOrientedCurl A y a b| ≤ B := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := hB (y, ⟨(a, b), h⟩)
    rwa [linPlaqCurl_eq_linOrientedCurl] at h1
  · have h1 := hB (y, ⟨(b, a), h⟩)
    rw [linPlaqCurl_eq_linOrientedCurl] at h1
    rwa [linOrientedCurl_swap, abs_neg]

/-- The Maxwell current of a field at a link is at most six times its largest curl. -/
theorem abs_maxwellCur_le {N : Fin 4 → ℕ} {A : Link4D N → ℝ} {B : ℝ}
    (hB : ∀ P : Plaquette4D N, |linPlaqCurl A P| ≤ B) (ℓ : Link4D N) :
    |maxwellCur A ℓ| ≤ 6 * B := by
  classical
  have h1 : ∀ k : Fin 4, |curlBack A ℓ.2 k ℓ.1| ≤ if k = ℓ.2 then 0 else 2 * B := fun k ↦ by
    unfold curlBack
    split_ifs with hk
    · rw [hk, linOrientedCurl_self, linOrientedCurl_self, sub_zero, abs_zero]
    · have h2 := abs_linOrientedCurl_le hB ℓ.1 (Ne.symm hk)
      have h3 := abs_linOrientedCurl_le hB (ℓ.1 - unitSite k) (Ne.symm hk)
      exact (abs_sub _ _).trans (by linarith)
  have h2 : ∑ k : Fin 4, (if k = ℓ.2 then 0 else 2 * B) = 6 * B := by
    have h3 : ∀ k : Fin 4, (if k = ℓ.2 then (0 : ℝ) else 2 * B) =
        2 * B - if k = ℓ.2 then 2 * B else 0 := fun k ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ ↦ h3 k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_ite_eq' Finset.univ ℓ.2 (fun _ ↦ 2 * B)]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ite_true, nsmul_eq_mul]
    push_cast
    ring
  calc |maxwellCur A ℓ| ≤ ∑ k : Fin 4, |curlBack A ℓ.2 k ℓ.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4, (if k = ℓ.2 then 0 else 2 * B) := Finset.sum_le_sum fun k _ ↦ h1 k
    _ = 6 * B := h2

/-- A current that pairs as the curls of `u` is the Maxwell current of `u`. -/
theorem eq_maxwellCur_of_pair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h u : Link4D N → ℝ}
    (hp : ∀ Y : Link4D N → ℝ, linkPair h Y = curlPair u Y) : h = maxwellCur u := by
  refine eq_of_sum_mul_eq fun Y ↦ ?_
  rw [← linkPair_eq_sum, ← linkPair_eq_sum, linkPair_maxwellCur, hp]

/-- **THE FINEST CURL IS AT LEAST THE JUMP OF THE COARSEST CURRENT, TIMES `(7/24) ^ J / 12`.** -/
theorem jump_le_of_finest_curl {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u) {B : ℝ}
    (hB : ∀ P, |linPlaqCurl (u J) P| ≤ B) (x : Site4D Nc) (ν : Fin 4) :
    (7 / 24) ^ J * |backDiff (h 0) x ν| ≤ 12 * B := by
  obtain ⟨-, y, hy⟩ := exists_backDiff_level Nc hc.null hc.pull x ν J le_rfl
  have h1 : ∀ ℓ, |h J ℓ| ≤ 6 * B := fun ℓ ↦ by
    rw [eq_maxwellCur_of_pair hc.top]
    exact abs_maxwellCur_le hB ℓ
  have h2 : |backDiff (h J) y ν| ≤ 12 * B := by
    rw [backDiff_apply]
    have h3 := h1 (y, ν)
    have h4 := h1 ((stepEquiv ν).symm y, ν)
    exact (abs_sub _ _).trans (by linarith)
  rw [hy, abs_mul, abs_of_nonneg (by positivity)] at h2
  exact h2

/-! ## Section 4. The energy of a chain and the curl form of its coarsest field -/

section Energy

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
  {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}

/-- The pairing of a current with a sum of a field and a multiple of the current. -/
theorem linkPair_add_smul_self {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k X : Link4D N → ℝ) (c : ℝ) :
    linkPair k (X + c • k) = linkPair k X + c * linkNormSq k := by
  rw [linkPair_eq_sum, linkPair_eq_sum]
  unfold linkNormSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing of the coarsest current with the coarsest field, read at the level `j`. -/
theorem pairing_level (hc : LevelChain Nc J aSeq h u) : ∀ j, j ≤ J →
    linkPair (h 0) (u 0) =
      linkPair (h j) (u j) + ∑ i ∈ Finset.range j, (aSeq i)⁻¹ * linkNormSq (h i)
  | 0, _ => by rw [Finset.sum_range_zero, add_zero]
  | j + 1, hj => by
      have h1 := pairing_level hc j (by omega)
      have h2 : linkPair (h j) (u j) =
          linkPair (h (j + 1)) (u (j + 1)) + (aSeq j)⁻¹ * linkNormSq (h j) := by
        rw [hc.pull j (by omega) (u (j + 1)), ← linkPair_add_smul_self, ← hc.rel j (by omega)]
      rw [h1, h2, Finset.sum_range_succ]
      ring

/-- **THE ENERGY OF A CHAIN**: the pairing of the coarsest current with the coarsest field is the
    curl form of the finest field plus the compliances times the squared currents. -/
theorem energy_eq (hc : LevelChain Nc J aSeq h u) :
    linkPair (h 0) (u 0) =
      coarseCurlForm (u J) + ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * linkNormSq (h i) := by
  have h1 : linkPair (h J) (u J) = coarseCurlForm (u J) := by
    rw [hc.top (u J), curlPair_eq_sum]
    unfold coarseCurlForm
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [pairing_level hc J le_rfl, h1]

/-- The number that the energy of a chain pays the curl form of its coarsest field with. -/
def payNum (amin : ℝ) : ℝ := 1728 / 19 * (1 / amin + 6912)

theorem payNum_pos {amin : ℝ} (h0 : 0 < amin) : 0 < payNum amin := by
  unfold payNum
  positivity

/-- **THE ENERGY PAYS FOR THE CURLS OF THE COARSEST FIELD**, with a number free of the depth. -/
theorem curlForm_le_energy (hc : LevelChain Nc J aSeq h u) {amin : ℝ} (h0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i) :
    coarseCurlForm (u 0) ≤ payNum amin * linkPair (h 0) (u 0) := by
  have key := coarseCurlForm_level_le_real (fun j ↦ scaleBox4D (J - j) Nc) (K := J)
    (fun j hj μ ↦ by
      have e : J - j = J - (j + 1) + 1 := by omega
      change scaleBox4D (J - j) Nc μ = 2 * scaleBox4D (J - (j + 1)) Nc μ
      rw [e]
      rfl) (c := 1) one_pos h0 (a := fun j ↦ aSeq (J - (j + 1)))
    (fun j hj ↦ ha _ (by omega)) (fun j ↦ u (J - j)) (j := J) le_rfl
  have e0 : ∀ k, k = 0 → coarseCurlForm (u k) = coarseCurlForm (u 0) := by
    rintro _ rfl
    rfl
  have eJ : ∀ k, k = J → coarseCurlForm (u k) = coarseCurlForm (u J) := by
    rintro _ rfl
    rfl
  have eT : ∀ k n, k < J → n = k + 1 →
      aSeq k * linkNormSq (u k - stapAvg (Nc := scaleBox4D k Nc) (u n)) =
        (aSeq k)⁻¹ * linkNormSq (h k) := by
    rintro k _ hk rfl
    have hak : 0 < aSeq k := h0.trans_le (ha k hk)
    have e1 : u k - stapAvg (Nc := scaleBox4D k Nc) (u (k + 1)) = (aSeq k)⁻¹ • h k := by
      rw [hc.rel k hk, add_sub_cancel_left]
    rw [e1, linkNormSq_smul]
    field_simp
  have eS : ∑ i ∈ Finset.range J, aSeq (J - (i + 1)) * linkNormSq (u (J - (i + 1)) -
      stapAvg (Nc := scaleBox4D (J - (i + 1)) Nc) (u (J - i))) =
        ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * linkNormSq (h i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (aSeq i)⁻¹ * linkNormSq (h i)) J]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiJ := Finset.mem_range.mp hi
    rw [eT (J - (i + 1)) (J - i) (by omega) (by omega)]
    have e : J - 1 - i = J - (i + 1) := by omega
    rw [e]
  have k1 : coarseCurlForm (u (J - J)) = coarseCurlForm (u 0) := e0 _ (Nat.sub_self J)
  have k2 : coarseCurlForm (u (J - 0)) = coarseCurlForm (u J) := eJ _ (Nat.sub_zero J)
  have key2 : coarseCurlForm (u (J - J)) ≤ 1728 / 19 * (1 / amin + 6912 / 1) *
      (1 * coarseCurlForm (u (J - 0)) + ∑ i ∈ Finset.range J, aSeq (J - (i + 1)) *
        linkNormSq (u (J - (i + 1)) - stapAvg (Nc := scaleBox4D (J - (i + 1)) Nc) (u (J - i)))) :=
    key
  rw [k1, k2, eS, one_mul, div_one, ← energy_eq hc] at key2
  exact key2

end Energy

/-! ## Section 5. A checkerboard field of two directions -/

/-- On a cycle of even length the sign of the number of a site turns with every step. -/
theorem neg_one_pow_val_add_one {n : ℕ} [NeZero n] (hn : 2 ∣ n) (a : ZMod n) :
    (-1 : ℝ) ^ (a + 1).val = -(-1) ^ a.val := by
  have h1 : (1 : ZMod n).val % 2 = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_mod_of_dvd _ hn]
  have h : (a + 1).val % 2 = (a.val + 1) % 2 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hn, Nat.add_mod, h1]
    omega
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two, pow_succ]
  ring

section Board

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sign of a site, read off its first two coordinates. -/
def sgn (x : Site4D N) : ℝ := (-1) ^ (x 0).val * (-1) ^ (x 1).val

/-- What a step along a direction does to the sign. -/
def flip : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The components of the board. -/
def comp : Fin 4 → ℝ := ![1 / 4, -(1 / 4), 0, 0]

/-- **THE BOARD**: a quarter of the sign on the links of the first direction, less a quarter of it
    on those of the second, zero on the others. -/
def board (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ℓ : Link4D N) : ℝ := comp ℓ.2 * sgn ℓ.1

omit [∀ μ, NeZero (N μ)] in
theorem abs_sgn (x : Site4D N) : |sgn x| = 1 := by
  unfold sgn
  rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul]

theorem sgn_shift (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) (x : Site4D N) (μ : Fin 4) :
    sgn (shiftSite4D x μ) = flip μ * sgn x := by
  unfold sgn shiftSite4D flip
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, ne_eq, one_ne_zero,
      not_false_eq_true, Function.update_of_ne, Matrix.cons_val_zero]
    rw [neg_one_pow_val_add_one h0]
    ring
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne, Function.update_self, Matrix.cons_val_one]
    rw [neg_one_pow_val_add_one h1]
    simp
  · simp
  · simp

/-- The curl of the board at a plaquette. -/
theorem linPlaqCurl_board (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) (x : Site4D N)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (board N) (x, pq) =
      (comp pq.1.1 * (1 - flip pq.1.2) - comp pq.1.2 * (1 - flip pq.1.1)) * sgn x := by
  change board N (x, pq.1.1) + board N (shiftSite4D x pq.1.1, pq.1.2) -
    board N (shiftSite4D x pq.1.2, pq.1.1) - board N (x, pq.1.2) = _
  unfold board
  simp only [sgn_shift h0 h1]
  ring

/-- The curl of the board without its sign, for any two directions. -/
theorem abs_comp_flip_le (a b : Fin 4) :
    |comp a * (1 - flip b) - comp b * (1 - flip a)| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [comp, flip]

/-- The curls of the board are at most one. -/
theorem abs_linPlaqCurl_board_le (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) (P : Plaquette4D N) :
    |linPlaqCurl (board N) P| ≤ 1 := by
  obtain ⟨x, pq⟩ := P
  rw [linPlaqCurl_board h0 h1, abs_mul, abs_sgn, mul_one]
  exact abs_comp_flip_le pq.1.1 pq.1.2

/-- The curl form of the board is at least the number of the sites. -/
theorem card_le_curlForm_board (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) :
    (Fintype.card (Site4D N) : ℝ) ≤ coarseCurlForm (board N) := by
  unfold coarseCurlForm
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : Site4D N, (1 : ℝ) ≤
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ‖linPlaqCurl (board N) (x, pq)‖ ^ 2 := by
    intro x
    have h3 := Finset.single_le_sum
      (f := fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ ‖linPlaqCurl (board N) (x, pq)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩)
    refine le_trans (le_of_eq ?_) h3
    rw [linPlaqCurl_board h0 h1, Real.norm_eq_abs, abs_mul, abs_sgn]
    simp [comp, flip]
    norm_num
  calc (Fintype.card (Site4D N) : ℝ) = ∑ _x : Site4D N, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun x _ ↦ h2 x

/-- The sum of the signs against a component of a current is half the sum against its jumps, along
    each of the two directions of the sign. -/
theorem sum_sgn_mul_backDiff (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) (k : Link4D N → ℝ) (μ : Fin 4) :
    ∑ x : Site4D N, sgn x * backDiff k x μ = (1 - flip μ) * ∑ x : Site4D N, sgn x * k (x, μ) := by
  have h2 : ∑ x : Site4D N, sgn x * k ((stepEquiv μ).symm x, μ) =
      flip μ * ∑ x : Site4D N, sgn x * k (x, μ) := by
    rw [← Equiv.sum_comp (stepEquiv (M := N) μ)
      (fun x : Site4D N ↦ sgn x * k ((stepEquiv μ).symm x, μ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h3 : sgn (stepEquiv (M := N) μ x) = flip μ * sgn x := sgn_shift h0 h1 x μ
    simp only [Equiv.symm_apply_apply]
    rw [h3]
    ring
  simp only [backDiff_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h2]
  ring

/-- **THE PAIRING OF A CURRENT WITH THE BOARD READS ITS JUMPS.** -/
theorem linkPair_board_le (h0 : 2 ∣ N 0) (h1 : 2 ∣ N 1) {k : Link4D N → ℝ} {D : ℝ}
    (hD : ∀ (x : Site4D N) (μ : Fin 4), |backDiff k x μ| ≤ D) :
    linkPair k (board N) ≤ Fintype.card (Site4D N) * D / 4 := by
  have h2 : linkPair k (board N) =
      1 / 4 * (∑ x : Site4D N, sgn x * k (x, 0)) - 1 / 4 * ∑ x : Site4D N, sgn x * k (x, 1) := by
    rw [linkPair_eq_sum, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.sum_univ_four]
    simp only [board, comp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h3 := sum_sgn_mul_backDiff h0 h1 k 0
  have h4 := sum_sgn_mul_backDiff h0 h1 k 1
  have e0 : flip 0 = -1 := rfl
  have e1 : flip 1 = -1 := rfl
  rw [e0] at h3
  rw [e1] at h4
  have h5 : linkPair k (board N) =
      1 / 8 * ∑ x : Site4D N, (sgn x * backDiff k x 0 - sgn x * backDiff k x 1) := by
    rw [h2, Finset.sum_sub_distrib, h3, h4]
    ring
  have h6 : ∀ x : Site4D N, sgn x * backDiff k x 0 - sgn x * backDiff k x 1 ≤ 2 * D := fun x ↦ by
    have h7 : ∀ μ : Fin 4, |sgn x * backDiff k x μ| ≤ D := fun μ ↦ by
      rw [abs_mul, abs_sgn, one_mul]
      exact hD x μ
    have h8 := (abs_le.mp (h7 0)).2
    have h9 := (abs_le.mp (h7 1)).1
    linarith
  have h10 : ∑ x : Site4D N, (sgn x * backDiff k x 0 - sgn x * backDiff k x 1) ≤
      Fintype.card (Site4D N) * (2 * D) := by
    refine (Finset.sum_le_sum fun x _ ↦ h6 x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h5]
  linarith

end Board

/-! ## Section 6. The finest curl of a chain is not of the order of the squared spacing -/

section Main

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **THE COARSEST CURRENT OF THE BOARD HAS A JUMP OF A SIZE FREE OF THE DEPTH.** -/
theorem exists_jump_of_board (h0 : 2 ∣ Nc 0) (h1 : 2 ∣ Nc 1) {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u)
    (hu : u 0 = board Nc) {amin : ℝ} (ha0 : 0 < amin) (ha : ∀ i, i < J → amin ≤ aSeq i) :
    ∃ (x : Site4D Nc) (μ : Fin 4), 4 / payNum amin ≤ |backDiff (h 0) x μ| := by
  by_contra! H
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Site4D Nc × Fin 4))
    (fun p ↦ |backDiff (h 0) p.1 p.2|) Finset.univ_nonempty
  have hC := payNum_pos ha0
  have h2 := curlForm_le_energy hc ha0 ha
  have h3 : linkPair (h 0) (u 0) ≤ Fintype.card (Site4D Nc) * |backDiff (h 0) p.1 p.2| / 4 := by
    rw [hu]
    exact linkPair_board_le h0 h1 fun x μ ↦ hp (x, μ) (Finset.mem_univ _)
  have h4 : (Fintype.card (Site4D Nc) : ℝ) ≤ coarseCurlForm (u 0) := by
    rw [hu]
    exact card_le_curlForm_board h0 h1
  have h5 : (0 : ℝ) < Fintype.card (Site4D Nc) := by exact_mod_cast Fintype.card_pos
  have h6 := H p.1 p.2
  rw [lt_div_iff₀ hC] at h6
  nlinarith [mul_le_mul_of_nonneg_left h3 hC.le, mul_lt_mul_of_pos_left h6 h5]

/-- **THE FINEST CURL OF THE CHAIN OVER THE BOARD**: at every depth some plaquette of the finest
    lattice has a curl of at least `(7/24) ^ J` times a number of the least sharpness alone, while
    all curls of the coarse field are at most one. -/
theorem exists_large_finest_curl (h0 : 2 ∣ Nc 0) (h1 : 2 ∣ Nc 1) {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u)
    (hu : u 0 = board Nc) {amin : ℝ} (ha0 : 0 < amin) (ha : ∀ i, i < J → amin ≤ aSeq i) :
    ∃ P, (4 * payNum amin)⁻¹ * (7 / 24) ^ J < |linPlaqCurl (u J) P| := by
  by_contra! H
  obtain ⟨x, μ, hx⟩ := exists_jump_of_board h0 h1 hc hu ha0 ha
  have hC := payNum_pos ha0
  have h2 := jump_le_of_finest_curl hc H x μ
  have h3 : (0 : ℝ) < (7 / 24) ^ J := by positivity
  have h4 := mul_le_mul_of_nonneg_left hx h3.le
  have h5 : (7 / 24 : ℝ) ^ J * (4 / payNum amin) = 16 * ((4 * payNum amin)⁻¹ * (7 / 24) ^ J) := by
    field_simp
    norm_num
  have h6 : 0 < (4 * payNum amin)⁻¹ * (7 / 24 : ℝ) ^ J := by positivity
  linarith

/-- A power of the depth times a power with a base below `7/24` is below any part of `(7/24) ^ J`
    from some depth on. -/
theorem exists_depth {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 7 / 24) (K : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ J : ℕ, 1 ≤ J ∧ K * (J : ℝ) ^ p * r ^ J < c * (7 / 24) ^ J := by
  have hs0 : 0 ≤ r / (7 / 24) := by positivity
  have hs1 : r / (7 / 24) < 1 := by
    rw [div_lt_one (by norm_num)]
    exact hr
  have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one p hs0 hs1).const_mul K
  rw [mul_zero] at h1
  obtain ⟨J, hJ, hJ1⟩ := ((h1.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1)).exists
  refine ⟨J, hJ1, ?_⟩
  have h3 : (0 : ℝ) < (7 / 24) ^ J := by positivity
  have h4 := mul_lt_mul_of_pos_right hJ h3
  have h5 : K * ((J : ℝ) ^ p * (r / (7 / 24)) ^ J) * (7 / 24) ^ J = K * (J : ℝ) ^ p * r ^ J := by
    rw [div_pow]
    field_simp
  rwa [h5] at h4

/-- **NO RATE BELOW `7/24`, WITH ANY POWER OF THE DEPTH.** For every box with two even sides, every
    sharpness `a > 0`, every `r < 7/24`, every number `K` and every power `p` there are a depth `J`
    and a chain of `J` stapled averages over a coarse field with curls at most one, whose finest
    field has a curl above `K J ^ p r ^ J`. At `r = 1/4` this is the squared spacing. -/
theorem no_rate_below (h0 : 2 ∣ Nc 0) (h1 : 2 ∣ Nc 1) {a : ℝ} (ha : 0 < a) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 7 / 24) (K : ℝ) (p : ℕ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ,
      LevelChain Nc J (fun _ ↦ a) h u ∧ (∀ P, |linPlaqCurl (u 0) P| ≤ 1) ∧
        ∃ P, K * (J : ℝ) ^ p * r ^ J < |linPlaqCurl (u J) P| := by
  have hC := payNum_pos ha
  obtain ⟨J, hJ1, hJ⟩ := exists_depth hr0 hr K p (c := (4 * payNum a)⁻¹) (by positivity)
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun _ ↦ a) (fun _ ↦ ha) J
  obtain ⟨hu0, hc⟩ := hHU (board Nc)
  obtain ⟨P, hP⟩ := exists_large_finest_curl h0 h1 hc hu0 ha fun _ _ ↦ le_rfl
  refine ⟨J, hJ1, _, _, hc, fun Q ↦ ?_, P, hJ.trans hP⟩
  rw [hu0]
  exact abs_linPlaqCurl_board_le h0 h1 Q

/-- **THE SAME FOR THE LIFT OF ONE COARSE LINK**: for every `r < 7/24`, `K` and `p` there are a
    depth `J`, a coarse link and the chain over the field that is one at this link and zero at the
    others, whose finest field has a curl above `K J ^ p r ^ J`. -/
theorem no_rate_below_of_lifts (h0 : 2 ∣ Nc 0) (h1 : 2 ∣ Nc 1) {a : ℝ} (ha : 0 < a) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 7 / 24) (K : ℝ) (p : ℕ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (ℓ : Link4D Nc),
      LevelChain Nc J (fun _ ↦ a) h u ∧ u 0 = Pi.single ℓ 1 ∧
        ∃ P, K * (J : ℝ) ^ p * r ^ J < |linPlaqCurl (u J) P| := by
  classical
  have hC := payNum_pos ha
  obtain ⟨J, hJ1, hJ⟩ := exists_depth hr0 hr ((Fintype.card (Link4D Nc) : ℝ) * |K|) p
    (c := (4 * payNum a)⁻¹) (by positivity)
  obtain ⟨H, U, hHU⟩ := exists_linear_levelChain Nc (aSeq := fun _ ↦ a) (fun _ ↦ ha) J
  obtain ⟨hu0, hc⟩ := hHU (board Nc)
  obtain ⟨P, hP⟩ := exists_large_finest_curl h0 h1 hc hu0 ha fun _ _ ↦ le_rfl
  by_contra! Hno
  have hK : K * (J : ℝ) ^ p * r ^ J ≤ |K| * (J : ℝ) ^ p * r ^ J := by
    have h2 : (0 : ℝ) ≤ (J : ℝ) ^ p * r ^ J := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self K) h2
    calc K * (J : ℝ) ^ p * r ^ J = K * ((J : ℝ) ^ p * r ^ J) := by ring
      _ ≤ |K| * ((J : ℝ) ^ p * r ^ J) := h3
      _ = |K| * (J : ℝ) ^ p * r ^ J := by ring
  have hone : ∀ ℓ : Link4D Nc, |linPlaqCurl (U J (Pi.single ℓ 1)) P| ≤
      |K| * (J : ℝ) ^ p * r ^ J := fun ℓ ↦ by
    obtain ⟨g0, gc⟩ := hHU (Pi.single ℓ 1)
    exact (Hno J hJ1 _ _ ℓ gc g0 P).trans hK
  have hsum : linPlaqCurl (U J (board Nc)) P =
      ∑ ℓ : Link4D Nc, board Nc ℓ * linPlaqCurl (U J (Pi.single ℓ 1)) P := by
    have h4 := LinearMap.pi_apply_eq_sum_univ
      ((LinearMap.proj P).comp ((curlMapLin ℝ (scaleBox4D J Nc)).comp (U J))) (board Nc)
    have h5 : ∀ ℓ : Link4D Nc, (fun j ↦ if ℓ = j then (1 : ℝ) else 0) = Pi.single ℓ 1 := fun ℓ ↦ by
      funext j
      rw [Pi.single_apply]
      simp only [eq_comm]
    simp only [h5] at h4
    exact h4
  have hb : ∀ ℓ : Link4D Nc, |board Nc ℓ| ≤ 1 := fun ℓ ↦ by
    unfold board
    rw [abs_mul, abs_sgn, mul_one]
    unfold comp
    obtain ⟨x, μ⟩ := ℓ
    fin_cases μ <;> simp <;> norm_num [abs_le]
  have h6 : |linPlaqCurl (U J (board Nc)) P| ≤
      Fintype.card (Link4D Nc) * (|K| * (J : ℝ) ^ p * r ^ J) := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    rw [abs_mul]
    calc |board Nc ℓ| * |linPlaqCurl (U J (Pi.single ℓ 1)) P|
        ≤ 1 * (|K| * (J : ℝ) ^ p * r ^ J) :=
          mul_le_mul (hb ℓ) (hone ℓ) (abs_nonneg _) zero_le_one
      _ = |K| * (J : ℝ) ^ p * r ^ J := one_mul _
  have h7 : |linPlaqCurl (U J (board Nc)) P| < |linPlaqCurl (U J (board Nc)) P| :=
    calc |linPlaqCurl (U J (board Nc)) P|
        ≤ Fintype.card (Link4D Nc) * (|K| * (J : ℝ) ^ p * r ^ J) := h6
      _ = (Fintype.card (Link4D Nc) : ℝ) * |K| * (J : ℝ) ^ p * r ^ J := by ring
      _ < (4 * payNum a)⁻¹ * (7 / 24) ^ J := hJ
      _ < |linPlaqCurl (U J (board Nc)) P| := hP
  exact lt_irrefl _ h7

end Main

end

end Aperanton.TheFinestCurlOfAStapledChainIsNotOfTheOrderOfTheSquaredSpacing4D
