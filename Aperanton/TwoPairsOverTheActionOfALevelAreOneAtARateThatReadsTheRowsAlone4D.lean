/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D
import Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D
/-!
# Two pairs over the action of a level are one at a rate that reads the rows alone

Namespace `Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D`.

## What it binds

One framed block step of side `L = 2 ^ J` over an action `F` of the fine SU(2) field: gauge
invariant, and falling when two clean fields exchange their parts, with the data of the sites read
at a short radius `l₁` and over the cell `l` of the exchange (`WindowActionTwo`, with
`ExchangesPartsTwo` of set 1222ut). Two pairs of a fine field and frames over one coarse field
(`LowOver`, set 1222uo) in a window of `m` coarse sites a side, that cannot save more than `d`
there, with energies at most `e` at its coarse sites and with fields that are clean at a quarter of
the number `T₀` of the sites.

## What it proves

1. `parts_data_two`: THE PARTS OF A WINDOW ARE DATA FOR THE EXCHANGE, with the size of the
   plaquettes near a site read off the clean fields where that is smaller than their energy.
2. `window_pays_two`: THE EXCHANGE PAYS FOR THE DIFFERENCES OF THE TWO PAIRS. Its number
   `payNumberTwo` reads the short radius; what reads the cell of the exchange and the number `T₀`
   stands in `wallFactor`, beside the wall, beside `d` and beside the error of the exchange.
3. `closeSq_two`, `near_two`: THE CLOSENESS AT A DEPTH `R` OF THE WINDOW.
4. `two_pairs_one_two`: TWO PAIRS THAT CANNOT SAVE OVER AN ACTION ARE ONE, AT A RATE THAT READS THE
   RADIUS OF THE ROWS ALONE. One turn carries the second pair to the first, with frames and links of
   a cube within `s`, where `s ^ 2` is at most `10 ^ 7 A ^ 3 (J + 1) ^ 2 B` times
   `m ^ 4 (L ^ 6 d + L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))) + E`, `A` the closing number and `B`
   the factor beside the wall.

## The proof

That of set 1222uo, with two families of data. The gain of the plaquettes, the errors of the squares
of the action and the wall are read at the short radius. The errors of the rest of the action are
read over the cell of the exchange, where the sum over the sites of a block costs `blockNumber l`;
they stand with a number `Q` whose product with `blockNumber l` is at most one. The slope of the
parts over the cell is small against `T₀` by `(l / L) ^ 2 ≤ T₀`, and the crude closeness of the
pairs by the second condition on their energies.

## The row

The distance of the exchange of outsides at the next level is the depth at which the two pairs are
one. In set 1222uo this depth holds powers of the cell of the exchange, which is the distance of the
exchange at the finer level, so the distances would grow from level to level. Here it is
`960 A ^ 3 (J + 1) ^ 2` times a logarithm, with an `A` that reads the forms of the level and the
short radius: the distances of all levels are one power of `J + 1`.

## The constants at the values the hypotheses force

For the action of a level `1 / c₁` is a number of the forms and `K₁` a power of `log l`, so `A` is a
power of the logarithm of `J + 1`. The first condition `C A ^ 6 (J + 1) ^ 6 (e + d L ^ 2) ≤ 1` and
the second one `C (J + 1) ^ 6 (e + d L ^ 2) ≤ T₀` ask the energies below `T₀ / (J + 1) ^ 6` and
below a power of `1 / (A (J + 1))`. The factor `B` holds `4 / T₀` and `2 K₂ / √T₀`, powers of
`J + 1`, beside `L ^ 4 exp (- R / ..)`.

## The controls

`d = 0`, `E = 0` and a window that grows: the bound goes to zero and the pairs are one. With
`l₁ = l` and the same data twice the statement is of the kind of set 1222uo. The forged claim leaves
the number `10 ^ 7` out of the bound near the wall.

## The field it works towards

The exchange of outsides at every level (roots 2982, 3002) and the chance of a rough place at the
next level, in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`plaq_le_of_clean`; `parts_data_two`; `fineWeight_nonneg`; `data_error_le`; `slope_sq_le`;
`pay_two_numbers`; `payNumberTwo`; `wallFactor`; `blockNumber_one_le`; `window_pays_two`;
`closingNumber`; `closingNumber_parts`; `wallFactor_ge`; `trivial_two_numbers`; `WindowActionTwo`;
`closeSq_two`; `near_two`; `ready_least`; `two_pairs_one_two`.

## The domain of the statements

Coarse tori in four dimensions with `m + 4` sites a side at least, fine tori of `L` times the side,
`L = 2 ^ J` with `J ≥ 1`, SU(2), every action with the properties of `WindowActionTwo`, all
`α₁, α₂ > 0`, every coarse place at a depth of `7 + R` in the window.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt
  rel)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy
  pt_rel)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
open Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (pt_mem_place)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
  (CannotSaveOver)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D (Close)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D (nearLinks siteSize)
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
open Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
open Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D
open Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D
open Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D
open Aperanton.TheExchangeOfPartsOverAnActionReadsTheirSlopeAtTheRadiusOfItsRows4D

/-! ## Section 1. The data of a window, with the size of the plaquettes read off the clean fields -/

section Data

variable {Nf Nc : Fin 4 → ℕ} {L J m l R T : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {α₁ α₂ δ e σ κ s₁ T₀ s₀ ξ : ℝ} {U U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- **(1) `plaq_le_of_clean`.** The plaquettes near the outer sites of a window are as small as the
    field is clean on the box of the window. -/
theorem plaq_le_of_clean (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ) (h14 : 14 ≤ m)
    (hl : 4 * l ≤ L) (hT : m * L ≤ T)
    (hU : CleanOn (offOne quatHom) s₀ (placeBox (blockBase L y₀) 0 (T + 1)) U) {z : Site4D Nf}
    (hz : z ∈ outerSet L m l y₀) {P : Plaquette4D Nf} (hP : P ∈ nearSquares l z) :
    ‖dev (plaquetteHolonomy4D U P)‖ ≤ s₀ := by
  have hm3 : (m - 3) * L + 3 * L = m * L := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have near : ∀ y, Close l z y → y ∈ placeBox (blockBase L y₀) 0 (T + 1) := by
    intro y hy
    have h1 := close_heightSet hz hy (by omega) fun κ' ↦ by
      obtain ⟨n1, n2, n3, n4⟩ := window_heights (hNf κ') (hm κ') h14
      omega
    have h3 : y ∈ heightSet (blockBase (Nf := Nf) L y₀) 0 (T + 1) :=
      heightSet_mono (Nat.zero_le _) (by omega) h1
    have h2 := pt_mem_place (v := blockBase (Nf := Nf) L y₀) (mem_heightSet.mp h3)
    rwa [pt_rel] at h2
  obtain ⟨c1, c2, c3, c4⟩ := mem_nearSquares.mp hP
  exact hU P.1 P.2.1.1 P.2.1.2 (ne_of_lt P.2.2) (near _ c1) (near _ c2) (near _ c3) (near _ c4)

variable [∀ μ, NeZero (Nc μ)]

/-- **(1) `parts_data_two`.** THE PARTS OF A WINDOW ARE DATA FOR THE EXCHANGE over an action, for
    two pairs whose fields are clean at a quarter of the number `T₀` of the sites. The size of the
    plaquettes near a site is the smaller one of this quarter and of the root of the sum of their
    squares; the slope of the parts over the cell `l` is asked to be small by itself. So the energy
    of the pairs is not measured against `T₀`. -/
theorem parts_data_two (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hl : 4 * l ≤ L) (T0 : 0 < T₀) (T1 : T₀ ≤ 1)
    (hκ : (κ * l / (2 * L)) ^ 2 ≤ T₀ / 4) (hs : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hR : decay κ L ^ (L * R) ≤ T₀ / 4)
    (u₁ : ∀ z ∈ outerSet L m l y₀, ∀ P ∈ nearSquares l z,
      ‖dev (plaquetteHolonomy4D U₁ P)‖ ≤ T₀ / 4)
    (u₂ : ∀ z ∈ outerSet L m l y₀, ∀ P ∈ nearSquares l z,
      ‖dev (plaquetteHolonomy4D U₂ P)‖ ≤ T₀ / 4) :
    PartsData l (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂ (deepSet L m l y₀) (innerSet L m l y₀)
      (outerSet L m l y₀)
      (siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀)
        (decay κ L ^ (L * R) / √T₀)) (linkSize l (decay κ L ^ (L * R)) U₁ U₂)
          (siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2))
            (fun z ↦ min (squareSize l U₁ U₂ z) (T₀ / 4)) T₀ := by
  have P := Q.pairs
  have hL := pairs_side P
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have k3 : 0 ≤ κ * l / (2 * L) :=
    div_nonneg (mul_nonneg Q.k0.le (Nat.cast_nonneg l)) (by linarith only [hL'])
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have q0 := (decay_facts Q.k0 k2 hL).1
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := by
    rw [hξ]
    exact pow_pos q0 _
  have r0 : 0 < √T₀ := Real.sqrt_pos.mpr T0
  have r2 : √T₀ ^ 2 = T₀ := Real.sq_sqrt T0.le
  have r1 : T₀ ≤ √T₀ := Real.le_sqrt_of_sq_le (by
    have h1 := mul_le_mul_of_nonneg_left T1 T0.le
    linarith only [h1])
  have T4 : 0 ≤ T₀ / 4 := by linarith only [T0]
  rw [← hξ] at hR ⊢
  -- the heights on one axis
  have num := fun μ ↦ window_heights (P.grid μ) (P.room μ) h14
  have b := fun z : Site4D Nf ↦ placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL
    (rel (blockBase L y₀) z)
  have sup : ∀ z ∈ innerSet (Nf := Nf) L m l y₀, ∀ y, Close l z y →
      y ∈ heightSet (blockBase L y₀) (4 * L) ((m - 3) * L) := by
    intro z hz y hy
    have h1 := close_heightSet hz hy (by omega) fun κ' ↦ by
      obtain ⟨n1, n2, n3, n4⟩ := num κ'
      omega
    obtain ⟨n1, n2, n3, n4⟩ := num 0
    exact heightSet_mono (by omega) (by omega) h1
  have rim : ∀ z ∈ outerSet (Nf := Nf) L m l y₀, z ∉ innerSet L m l y₀ → ∀ y, Close l z y →
      finePart κ L m y₀ (fun i ↦ L * c₀ i) y ≤ 1 / 2 * ξ := by
    intro z hz hz' y hy
    rw [hξ]
    refine part_near_wall Q.k0 k2 hL P.grid P.room hl hc₀ hz (fun h ↦ hz' ?_) hy
    exact heightSet_mono (by omega) (by omega) h
  refine
    { low := fun z ↦ (b z).1
      high := fun z ↦ (b z).2.trans (by norm_num)
      deep := fun z hz y hy ↦ ?_
      inner := fun z hz ↦ heightSet_mono (by omega) (by omega) hz
      pos := fun z hz ↦ ?_
      lt_one := fun z _ ↦ lt_of_le_of_lt (b z).2 (by norm_num)
      weight := fun z hz ↦ ite_eq_left hz
      slow := fun z hz y hy ↦ ?_
      rim_pos := fun z _ hz' ↦ ?_
      rim_le := fun z _ hz' ↦ ?_
      rim := fun z hz hz' y hy ↦ ?_
      off := fun z hz y hy ↦ ?_
      links := fun z _ k hk ↦ link_le_linkSize ξ0.le hk
      one := fun z hz P' hP' ↦ le_min (square_le_squareSize hP').1 (u₁ z hz P' hP')
      two := fun z hz P' hP' ↦ le_min (square_le_squareSize hP').2 (u₂ z hz P' hP')
      dist := fun z _ ↦ linkSize_pos ξ0
      slope := fun z _ ↦ ?_
      size := fun z _ ↦ le_min (Real.sqrt_nonneg _) T4
      small := fun z hz ↦ ?_ }
  · -- the sites near a deep one are inner
    have h1 := close_heightSet hz hy (by omega) fun κ' ↦ by
      obtain ⟨n1, n2, n3, n4⟩ := num κ'
      omega
    obtain ⟨n1, n2, n3, n4⟩ := num 0
    exact heightSet_mono (by omega) (by omega) h1
  · rw [finePart_mem (sup z hz z (close_self l z))]
    exact mul_pos (by norm_num) (pow_pos q0 _)
  · -- the slope at an inner site
    have h1 := abs_part_close_le (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL hl
      (mem_heightSet.mp (sup z hz z (close_self l z))) (mem_heightSet.mp (sup z hz y hy)) fun i ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := num i
        have h2 := mem_heightSet.mp hz i
        exact rel_close hy (by omega) (by omega)
    have h3 := mul_le_mul_of_nonneg_left (le_two_mul_weight (b z).1 (b z).2) k3
    have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        2 * (finePart κ L m y₀ (fun i ↦ L * c₀ i) z *
          (1 - finePart κ L m y₀ (fun i ↦ L * c₀ i) z)) := ite_eq_left hz
    have e2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = κ * l / (2 * L) :=
      ite_eq_left hz
    rw [e1, e2, mul_comm]
    exact h1.trans h3
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1]
    exact div_pos ξ0 r0
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1, div_le_one₀ r0]
    linarith only [hR, r1, T0]
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    have e2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = √T₀ / 2 :=
      ite_eq_right hz'
    have e3 : ξ / √T₀ * (√T₀ / 2) = 1 / 2 * ξ := by
      rw [div_mul_div_comm, mul_comm ξ, mul_div_mul_left _ _ r0.ne']
      ring
    rw [e1, e2, e3]
    exact rim z hz hz' y hy
  · -- off the outer sites the parts vanish
    by_contra h1
    have h2 := mem_of_finePart_ne h1
    refine hz (close_heightSet h2 (close_symm hy) (by omega) fun κ' ↦ ?_)
    obtain ⟨n1, n2, n3, n4⟩ := num κ'
    omega
  · unfold siteSlope
    split_ifs
    · exact k3
    · exact div_nonneg r0.le (by norm_num)
  · -- the number of a site
    have h1 := (sizes_outer Q h14 hl hz).1
    have h3 : min (squareSize l U₁ U₂ z) (T₀ / 4) ≤ T₀ / 4 := min_le_right _ _
    have h5 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z ^ 2 ≤ T₀ / 4 := by
      unfold siteSlope
      split_ifs
      · exact hκ
      · rw [div_pow, r2]
        exact le_of_eq (by norm_num)
    unfold siteSize
    rw [sq_linkSize ξ0.le]
    linarith only [h1, h3, h5, hs, hR]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The weight of the part of a window at a site is not negative. -/
theorem fineWeight_nonneg (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (b₀ : Pt) (z : Site4D Nf) :
    0 ≤ partWeight (finePart κ L m y₀ b₀) z := by
  have h1 := placePart_bounds (m := m) (b₀ := b₀) k0 k1 hL (rel (blockBase L y₀) z)
  exact mul_nonneg h1.1 (sub_nonneg.mpr (h1.2.trans (by norm_num)))

omit [∀ μ, NeZero (Nc μ)] in
/-- The errors of the data are at most those that are summed over the blocks. -/
theorem data_error_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (b₀ : Pt) (T₀ ξ : ℝ)
    (U₁ U₂ : Link4D Nf → SU2Group) :
    ∑ z ∈ innerSet L m l y₀, partWeight (finePart κ L m y₀ b₀) z * (linkSize l ξ U₁ U₂ z ^ 2 *
        siteSize (min (squareSize l U₁ U₂ z) (T₀ / 4)) (linkSize l ξ U₁ U₂ z)
          (siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z)) ≤
      ∑ z ∈ innerSet L m l y₀, partWeight (finePart κ L m y₀ b₀) z *
        siteError κ L l ξ U₁ U₂ z := by
  refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left ?_ (fineWeight_nonneg k0 k1 hL b₀ z)
  have h2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = κ * l / (2 * L) :=
    ite_eq_left hz
  rw [h2]
  unfold siteError siteSize
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith only [min_le_left (squareSize l U₁ U₂ z) (T₀ / 4)]

end Data

/-! ## Section 2. What the exchange pays, with a number free of the cell of the exchange -/

section Paid

/-- The slope of the parts over a cell is small if the cell is small against the side. -/
theorem slope_sq_le {κ T₀ : ℝ} {l' l L : ℕ} (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (h : l' ≤ l) (hL : 0 < L)
    (hT : ((l : ℝ) / L) ^ 2 ≤ T₀) : (κ * l' / (2 * L)) ^ 2 ≤ T₀ / 4 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have l0 : (0 : ℝ) ≤ l' := Nat.cast_nonneg l'
  have h1 : (l' : ℝ) ≤ l := by exact_mod_cast h
  have h2 : κ * l' ≤ l := (mul_le_of_le_one_left l0 k1).trans h1
  have h3 : κ * l' / (2 * L) ≤ 1 / 2 * ((l : ℝ) / L) := by
    refine (div_le_div_of_nonneg_right h2 (by linarith only [hL'])).trans (le_of_eq ?_)
    rw [← div_div, div_right_comm]
    ring
  have h5 := pow_le_pow_left₀ (div_nonneg (mul_nonneg k0 l0) (by linarith only [hL'])) h3 2
  rw [mul_pow] at h5
  linarith only [h5, hT]

/-- **(2) `pay_two_numbers`.** The last step in numbers: the exchange over the action at two radii,
    the rest of the energy, the gain of the plaquettes, the errors of the inner sites at both radii
    and of both rims. What reads the cell of the exchange and the number of the sites stands beside
    the wall alone. -/
theorem pay_two_numbers {α c K₁ Q K₂ P Z N N' r B G D I₁ I W₁ W S X d E ρ a b : ℝ} (hα : 0 < α)
    (hc : 0 < c) (K1 : 0 ≤ K₁) (Q0 : 0 ≤ Q) (K2 : 0 ≤ K₂) (P0 : 0 ≤ P) (Z0 : 0 ≤ Z) (N0 : 0 ≤ N)
    (r0 : 0 < r) (B0 : 0 ≤ B) (G0 : 0 ≤ G) (S0 : 0 ≤ S) (X0 : 0 ≤ X) (d0 : 0 ≤ d) (E0 : 0 ≤ E)
    (h1 : a + c * D ≤ b + K₁ * I₁ + Q * I + K₂ * (W₁ + W) + E)
    (h2 : b + 1 / 2 * (α * G) ≤ a + P * S + 2 * d + Z * X)
    (h3 : 1 / 8 * B ≤ D + 12 * (N * S) + 15 * X) (h4 : I₁ ≤ 3 / 2 * (N * S) + 4 * X)
    (h4' : I ≤ 3 / 2 * (N' * S) + 4 * X) (hQ : Q * N' ≤ 1) (hQ1 : Q ≤ 1) (h5 : W₁ ≤ X / r)
    (h5' : W ≤ X / r) (hρ : X + d + E ≤ ρ) :
    B + G ≤ (8 / c + 2 / α) * (P + (3 / 2 * K₁ + 12 * c) * N + 2) *
      (S + (Z + 4 * K₁ + 15 * c + 2 * (K₂ / r) + 8) * ρ) := by
  obtain ⟨A, hA⟩ : ∃ A, A = P + (3 / 2 * K₁ + 12 * c) * N + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Z + 4 * K₁ + 15 * c + 2 * (K₂ / r) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by
    have h6 := mul_nonneg (by linarith only [K1, hc] : 0 ≤ 3 / 2 * K₁ + 12 * c) N0
    rw [hA]
    linarith only [P0, h6]
  have M0 : 0 ≤ M := by
    have h6 := div_nonneg K2 r0.le
    rw [hM]
    linarith only [Z0, K1, hc, h6]
  have ρ0 : 0 ≤ ρ := by linarith only [X0, d0, E0, hρ]
  have k1 := mul_le_mul_of_nonneg_left h3 hc.le
  have k2 := mul_le_mul_of_nonneg_left h4 K1
  have k2' := mul_le_mul_of_nonneg_left h4' Q0
  have k3 := mul_le_mul_of_nonneg_left (add_le_add h5 h5') K2
  have k6 := mul_le_mul_of_nonneg_right hQ S0
  have k7 := mul_le_mul_of_nonneg_right hQ1 X0
  have e3 : K₂ * (X / r + X / r) = 2 * (K₂ / r * X) := by ring
  have e1 : A * S = P * S + (3 / 2 * (K₁ * (N * S)) + 12 * (c * (N * S))) + 2 * S := by
    rw [hA]
    ring
  have e2 : M * X = Z * X + 4 * (K₁ * X) + 15 * (c * X) + 2 * (K₂ / r * X) := by
    rw [hM]
    ring
  have k4 := mul_le_mul_of_nonneg_left (by linarith only [d0, E0, hρ] : X ≤ ρ) M0
  have low : c / 8 * B + α / 2 * G ≤ A * S + (M + 8) * ρ := by
    rw [e3] at k3
    rw [e1]
    linarith only [h1, h2, k1, k2, k2', k3, k4, k6, k7, e2, S0, X0, d0, E0, hρ]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A * (S + (M + 8) * ρ) := ⟨_, rfl⟩
  have key : c / 8 * B + α / 2 * G ≤ Y := by
    have h6 : 0 ≤ (M + 8) * ρ := mul_nonneg (by linarith only [M0]) ρ0
    have h7 := mul_le_mul_of_nonneg_right A1 h6
    rw [hY]
    linarith only [low, h7]
  have g1 : c / 8 * B ≤ Y := by linarith only [key, mul_nonneg (half_pos hα).le G0]
  have g2 : α / 2 * G ≤ Y := by
    linarith only [key, mul_nonneg (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 8)) B0]
  have g3 : B ≤ 8 / c * Y := by
    have h6 := mul_le_mul_of_nonneg_left g1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hc.le)
    have h7 : 8 / c * (c / 8 * B) = c / c * B := by ring
    rwa [h7, div_self hc.ne', one_mul] at h6
  have g4 : G ≤ 2 / α * Y := by
    have h6 := mul_le_mul_of_nonneg_left g2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le)
    have h7 : 2 / α * (α / 2 * G) = α / α * G := by ring
    rwa [h7, div_self hα.ne', one_mul] at h6
  have e6 : (8 / c + 2 / α) * (P + (3 / 2 * K₁ + 12 * c) * N + 2) *
      (S + (Z + 4 * K₁ + 15 * c + 2 * (K₂ / r) + 8) * ρ) = 8 / c * Y + 2 / α * Y := by
    rw [hY, hA, hM]
    ring
  rw [e6]
  exact add_le_add g3 g4

/-- **(2) `payNumberTwo`.** The number of what the exchange pays: it reads the short radius of the
    rows, and neither the cell of the exchange nor the number of the sites. -/
def payNumberTwo (α₁ α₂ c₁ K₁ : ℝ) (l₁ : ℕ) : ℝ :=
  250000 * (24000 * α₁ + 600000 * α₂) + (3 / 2 * K₁ + 12 * c₁) * blockNumber l₁ + 2

/-- **(2) `wallFactor`.** The number that stands beside the wall, beside what the pairs can save and
    beside the error of the exchange. -/
def wallFactor (α₁ α₂ c₁ K₁ K₂ T₀ : ℝ) : ℝ :=
  8 * (24 * α₁ + 5184 * α₂) + 4 * K₁ + 15 * c₁ + 2 * (K₂ / √T₀) + 8 + 4 / T₀

theorem blockNumber_one_le (l : ℕ) : 1 ≤ blockNumber l := by
  have h1 := nearNumber_ge l
  have h2 : (1 : ℝ) ≤ 9 * (1 + (l : ℝ) ^ 2) := by linarith only [sq_nonneg (l : ℝ)]
  unfold blockNumber
  exact one_le_mul_of_one_le_of_one_le h2 (by linarith only [h1])

variable {Nf Nc : Fin 4 → ℕ} {L J m l₁ l R R' T : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {F : (Link4D Nf → SU2Group) → ℝ} {α₁ α₂ δ e σ κ s₁ T₀ c₁ K₁ Q K₂ E t d ρ : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(2) `window_pays_two`.** THE EXCHANGE OF TWO PAIRS THAT CANNOT SAVE OVER AN ACTION PAYS FOR
    THEIR DIFFERENCES, WITH A NUMBER THAT READS THE RADIUS OF THE ROWS ALONE. The data of the window
    are taken at the short radius and over the cell of the exchange; the second ones stand with the
    small number `Q`, whose product with the number of a block is at most one. -/
theorem window_pays_two (P' : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (h0 : 0 < l₁) (hl₁ : l₁ ≤ l) (hl : 4 * l ≤ L)
    (T0 : 0 < T₀) (T1 : 16 * T₀ ≤ 1) (hκ : ((l : ℝ) / L) ^ 2 ≤ T₀) (hs : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hR : decay κ L ^ (L * R) ≤ T₀ / 4) (hF : ExchangesPartsTwo F t T₀ c₁ K₁ Q K₂ E l₁ l R' T)
    (hR' : R' ≤ 4 * L) (hT : (m - 3) * L + R' ≤ T) (hT' : m * L ≤ T) (ht : 19 * T₀ ≤ t)
    (c1 : 0 < c₁) (K1 : 0 ≤ K₁) (Q0 : 0 ≤ Q) (Q1 : Q * blockNumber l ≤ 1) (K2 : 0 ≤ K₂)
    (E0 : 0 ≤ E) (d0 : 0 ≤ d)
    (h₁ : CannotSaveOver F α₁ α₂ L y₀ m T t d U₁ r₁ V)
    (h₂ : CannotSaveOver F α₁ α₂ L y₀ m T t d U₂ r₂ V)
    (u₁ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₁)
    (u₂ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₂)
    (hρ : (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) + d + E ≤ ρ) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) +
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) ≤
      (8 / c₁ + 2 / α₁) * payNumberTwo α₁ α₂ c₁ K₁ l₁ * (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) +
          wallFactor α₁ α₂ c₁ K₁ K₂ T₀ * ρ) := by
  classical
  have P := P'.pairs
  have a₁ := P.a₁
  have a₂ := P.a₂
  have hL := pairs_side P
  have k2 : κ ≤ 1 := P'.k1.trans (by norm_num)
  have T2 : T₀ ≤ 1 := by linarith only [T0, T1]
  have hl' : 4 * l₁ ≤ L := by omega
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have e1 : 81 * e ≤ 1 := by
    have h1 := P'.low
    have h2 := sq_nonneg (500 * s₁)
    linarith only [h1, h2]
  have q0 := (decay_facts P'.k0 k2 hL).1
  have v : ∀ {U : Link4D Nf → SU2Group} {l' : ℕ}, 4 * l' ≤ L →
      CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U →
        ∀ z ∈ outerSet L m l' y₀, ∀ P ∈ nearSquares l' z,
          ‖dev (plaquetteHolonomy4D U P)‖ ≤ T₀ / 4 := fun hl' hU z hz P'' hP ↦
    plaq_le_of_clean P.grid P.room h14 hl' hT' hU hz hP
  have w : ∀ {U : Link4D Nf → SU2Group},
      CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U →
        CleanOn (offOne quatHom) t (placeBox (blockBase L y₀) 0 (T + 1)) U :=
    fun hU x μ ν hμν m1 m2 m3 m4 ↦
      (hU x μ ν hμν m1 m2 m3 m4).trans (by linarith only [T0, ht])
  have D₁ := parts_data_two P' hc₀ hl' T0 T2 (slope_sq_le P'.k0.le k2 hl₁ hL hκ) hs hR (v hl' u₁)
    (v hl' u₂)
  have D := parts_data_two P' hc₀ hl T0 T2 (slope_sq_le P'.k0.le k2 le_rfl hL hκ) hs hR (v hl u₁)
    (v hl u₂)
  have hA : deepSet (Nf := Nf) L m l y₀ ⊆ deepSet L m l₁ y₀ :=
    heightSet_mono (by omega) (by omega)
  have g₁ := exchanged_clean h0 D₁ T1 ht (w u₁) (w u₂) 1
  have g₂ := exchanged_clean h0 D₁ T1 ht (w u₁) (w u₂) 2
  -- the exchange over the action
  have hsupp : ∀ z : Site4D Nf, finePart κ L m y₀ (fun i ↦ L * c₀ i) z ≠ 0 →
      z ∈ placeBox (blockBase L y₀) (4 * L) ((m - 3) * L) := by
    intro z hz
    have h1 := pt_mem_place (v := blockBase (Nf := Nf) L y₀)
      (mem_heightSet.mp (mem_of_finePart_ne hz))
    rwa [pt_rel] at h1
  have h1 := hF (blockBase L y₀) (4 * L) ((m - 3) * L) _ U₁ U₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR' hT
    D₁ D hA (w u₁) (w u₂) hsupp
  have e3 := mul_le_mul_of_nonneg_left (data_error_le (m := m) (y₀ := y₀) (l := l₁) P'.k0 k2 hL
    (fun i ↦ L * c₀ i) T₀ (decay κ L ^ (L * R)) U₁ U₂) K1
  have e3' := mul_le_mul_of_nonneg_left (data_error_le (m := m) (y₀ := y₀) (l := l) P'.k0 k2 hL
    (fun i ↦ L * c₀ i) T₀ (decay κ L ^ (L * R)) U₁ U₂) Q0
  have h2 := action_pays P' hc₀ h₁ h₂ g₁ g₂
  have h3 := gain_ge P' hc₀ h0 hl' e1
  have h4 := sum_inner_le P' hc₀ hl' e1
  have h4' := sum_inner_le P' hc₀ hl e1
  have h5 := sum_rim_le (Nf := Nf) (Nc := Nc) (y₀ := y₀) (l := l₁) P'.k0 k2 hL P.grid P.room hl'
    hc₀ T0 T2
  have h5' := sum_rim_le (Nf := Nf) (Nc := Nc) (y₀ := y₀) (l := l) P'.k0 k2 hL P.grid P.room hl hc₀
    T0 T2
  have X0 : 0 ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4)
      (pow_nonneg q0.le _))
  have b1 := blockNumber_one_le l
  have Q2 : Q ≤ 1 := (le_mul_of_one_le_right Q0 b1).trans Q1
  have S0 : 0 ≤ smallNumber α₁ α₂ e κ s₁ *
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) :=
    mul_nonneg (smallNumber_nonneg P'.k0.le P'.s0)
      (winSum_nonneg P'.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y)
  have key := pay_two_numbers a₁ c1 K1 Q0 K2 (by linarith only [a₁, a₂]) (by linarith only [a₁, a₂])
    (blockNumber_nonneg l₁) (Real.sqrt_pos.mpr T0)
    (winSum_nonneg P'.k0 k2 hL fun y ↦ blockGap_nonneg L U₁ U₂ y)
    (winSum_nonneg P'.k0 k2 hL fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y) S0 X0 d0 E0
    (h1.trans (by linarith only [e3, e3'])) h2 h3 h4 h4' Q1 Q2 h5 h5' hρ
  have ρ0 : 0 ≤ ρ := by linarith only [X0, d0, E0, hρ]
  have f1 : 0 ≤ (8 / c₁ + 2 / α₁) * payNumberTwo α₁ α₂ c₁ K₁ l₁ := by
    have h6 := mul_nonneg (by linarith only [K1, c1] : 0 ≤ 3 / 2 * K₁ + 12 * c₁)
      (blockNumber_nonneg l₁)
    refine mul_nonneg (add_nonneg (div_nonneg (by norm_num) c1.le) (div_nonneg (by norm_num) a₁.le))
      ?_
    unfold payNumberTwo
    linarith only [h6, a₁, a₂]
  refine key.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ ρ0)) f1)
  have h7 : 0 ≤ 4 / T₀ := div_nonneg (by norm_num) T0.le
  unfold wallFactor
  linarith only [h7]

end Paid

/-! ## Section 3. The numbers of the closing inequality -/

section Numbers

variable {α₁ α₂ c₁ K₁ K₂ T₀ : ℝ} {l₁ : ℕ}

/-- **(3) `closingNumber`.** The number of the closing inequality over an action at two radii. It
    reads the short radius of the rows, and neither the cell of the exchange nor the number of the
    sites. -/
def closingNumber (α₁ α₂ c₁ K₁ : ℝ) (l₁ : ℕ) : ℝ :=
  1000000000000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) + 7464960 * (1 + α₁ / α₂) / α₂ +
    (8 / c₁ + 2 / α₁) * payNumberTwo α₁ α₂ c₁ K₁ l₁

/-- The parts of the number. -/
theorem closingNumber_parts (a₁ : 0 < α₁) (a₂ : 0 < α₂) (c1 : 0 < c₁) (K1 : 0 ≤ K₁) :
    1000000000000 ≤ closingNumber α₁ α₂ c₁ K₁ l₁ ∧
      212544000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) + 7464960 * (1 + α₁ / α₂) / α₂ ≤
        closingNumber α₁ α₂ c₁ K₁ l₁ ∧
      (8 / c₁ + 2 / α₁) * payNumberTwo α₁ α₂ c₁ K₁ l₁ ≤ closingNumber α₁ α₂ c₁ K₁ l₁ := by
  have a0 := div_nonneg a₁.le a₂.le
  have h1 : 0 ≤ 15137303328 * (3840 * (α₁ / α₂) ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h2 : 0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith only [a0])) a₂.le
  have h3 : 0 ≤ (8 / c₁ + 2 / α₁) * payNumberTwo α₁ α₂ c₁ K₁ l₁ := by
    refine mul_nonneg (add_nonneg (div_nonneg (by norm_num) c1.le) (div_nonneg (by norm_num) a₁.le))
      ?_
    have h5 := mul_nonneg (by linarith only [K1, c1] : 0 ≤ 3 / 2 * K₁ + 12 * c₁)
      (blockNumber_nonneg l₁)
    unfold payNumberTwo
    linarith only [h5, a₁, a₂]
  refine ⟨?_, ?_, ?_⟩
  · unfold closingNumber
    linarith only [h1, h2, h3]
  · unfold closingNumber
    linarith only [h3]
  · unfold closingNumber
    linarith only [h1, h2]

/-- The factor beside the wall is at least one and at least four over the number of the sites. -/
theorem wallFactor_ge (a₁ : 0 < α₁) (a₂ : 0 < α₂) (c1 : 0 < c₁) (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂)
    (T0 : 0 < T₀) : 1 ≤ wallFactor α₁ α₂ c₁ K₁ K₂ T₀ ∧ 4 / T₀ ≤ wallFactor α₁ α₂ c₁ K₁ K₂ T₀ := by
  have h1 := div_nonneg K2 (Real.sqrt_nonneg T₀)
  have h2 : 0 ≤ 4 / T₀ := div_nonneg (by norm_num) T0.le
  unfold wallFactor
  exact ⟨by linarith only [h1, h2, a₁, a₂, c1, K1], by linarith only [h1, a₁, a₂, c1, K1]⟩

/-- The claim near the wall of a small window, in numbers. -/
theorem trivial_two_numbers {A B j M L d E ξ : ℝ} (A1 : 1 ≤ A) (j1 : 1 ≤ j) (M1 : 1 ≤ M)
    (L1 : 1 ≤ L) (d0 : 0 ≤ d) (E0 : 0 ≤ E) (B0 : 0 ≤ B) (h : 1 ≤ B * ξ) :
    (9 * L) ^ 2 ≤ 10000000 * (A ^ 3 * (j * (B * (M * (L ^ 6 * d + L ^ 4 * ξ) + E)))) := by
  have A0 := zero_le_one.trans A1
  have j0 := zero_le_one.trans j1
  have M0 := zero_le_one.trans M1
  have L0 := zero_le_one.trans L1
  have h2 : L ^ 2 ≤ M * L ^ 4 :=
    (pow_le_pow_right₀ L1 (by norm_num)).trans (le_mul_of_one_le_left (pow_nonneg L0 4) M1)
  have h3 : L ^ 2 ≤ B * ξ * (M * L ^ 4) :=
    h2.trans (le_mul_of_one_le_left (mul_nonneg M0 (pow_nonneg L0 4)) h)
  have h4 : L ^ 2 ≤ B * (M * (L ^ 6 * d + L ^ 4 * ξ) + E) := by
    have h5 : 0 ≤ B * (M * (L ^ 6 * d)) :=
      mul_nonneg B0 (mul_nonneg M0 (mul_nonneg (pow_nonneg L0 6) d0))
    have h6 := mul_nonneg B0 E0
    have e1 : B * (M * (L ^ 6 * d + L ^ 4 * ξ) + E) =
        B * (M * (L ^ 6 * d)) + B * ξ * (M * L ^ 4) + B * E := by ring
    rw [e1]
    linarith only [h3, h5, h6]
  have X0 := (sq_nonneg L).trans h4
  have h7 : B * (M * (L ^ 6 * d + L ^ 4 * ξ) + E) ≤
      A ^ 3 * (j * (B * (M * (L ^ 6 * d + L ^ 4 * ξ) + E))) :=
    (le_mul_of_one_le_left X0 j1).trans
      (le_mul_of_one_le_left (mul_nonneg j0 X0) (one_le_pow₀ A1))
  linarith only [h4, h7, sq_nonneg L]

end Numbers

/-! ## Section 4. Two pairs over an action at one depth of the window -/

section Depth

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **(4) `WindowActionTwo`.** AN ACTION OF THE FINE FIELD OVER THE WINDOWS OF ONE BLOCK STEP, WITH
    ITS EXCHANGE READ AT TWO RADII: a gauge invariant function `F` of the fields on the fine torus
    that falls when two fields, clean at `t`, exchange their parts in a box of the side `T`. The
    short radius `l₁` holds the boxes of the rows; the cell `l` of the exchange is small against the
    side `L`, and its number `Q` is small against the number of a block. -/
structure WindowActionTwo (F : (Link4D Nf → SU2Group) → ℝ) (Nc : Fin 4 → ℕ)
    (J L m l₁ l T R' : ℕ) (c₁ K₁ Q K₂ T₀ t E : ℝ) : Prop where
  side : L = 2 ^ J
  step : 0 < J
  grid : ∀ μ, Nf μ = L * Nc μ
  room : ∀ μ, m + 4 ≤ Nc μ
  cell : 0 < l₁
  nested : l₁ ≤ l
  cells : 4 * l ≤ L
  fine : ((l : ℝ) / L) ^ 2 ≤ T₀
  margin : R' ≤ 4 * L
  inside : (m - 3) * L + R' ≤ T
  hold : m * L ≤ T
  gain : 0 < c₁
  third : 0 ≤ K₁
  rest : 0 ≤ Q
  few : Q * blockNumber l ≤ 1
  wall : 0 ≤ K₂
  size : 0 < T₀
  small : 16 * T₀ ≤ 1
  clean : 19 * T₀ ≤ t
  error : 0 ≤ E
  exchange : ExchangesPartsTwo F t T₀ c₁ K₁ Q K₂ E l₁ l R' T
  gauge : ∀ (g : Site4D Nf → SU2Group) U, F (gaugeTransform4D g U) = F U

variable [∀ μ, NeZero (Nc μ)] {J L m l₁ l T R R' : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {F : (Link4D Nf → SU2Group) → ℝ}
  {α₁ α₂ δ e σ κ s₁ T₀ c₁ K₁ Q K₂ E t d A B : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

/-- **(4) `closeSq_two`.** THE CLOSENESS OF TWO PAIRS THAT CANNOT SAVE OVER AN ACTION at one coarse
    site, deep in the window, by the wall, by what they can save and by the error of the exchange,
    with a number that reads the radius of the rows alone, and a factor beside these three. -/
theorem closeSq_two (W : WindowActionTwo F Nc J L m l₁ l T R' c₁ K₁ Q K₂ T₀ t E)
    (P' : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (p₁ : LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V) (p₂ : LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V)
    (u₁ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₁)
    (u₂ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₂)
    (d0 : 0 ≤ d) (hA : A = closingNumber α₁ α₂ c₁ K₁ l₁)
    (hB : B = wallFactor α₁ α₂ c₁ K₁ K₂ T₀) (hs₁ : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hs : 10 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hR : decay κ L ^ (L * R) ≤ T₀ / 4) :
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤ 40 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 *
      (B * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 * decay κ L ^ (L * R)) + E))) := by
  have P := P'.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := P'.k1.trans (by norm_num)
  obtain ⟨A1, A2, A3⟩ := closingNumber_parts (l₁ := l₁) P.a₁ P.a₂ W.gain W.third
  rw [← hA] at A1 A2 A3
  have B1 := (wallFactor_ge P.a₁ P.a₂ W.gain W.third W.wall W.size).1
  rw [← hB] at B1
  have A5 : 1 ≤ A := le_trans (by norm_num) A1
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have m1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact pow_nonneg (decay_facts P'.k0 k2 hL).1.le _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 * ξ) + E := ⟨_, rfl⟩
  have m0 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := zero_le_one.trans m1
  have L0 : (0 : ℝ) ≤ L := zero_le_one.trans L1
  have x1 : 0 ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) :=
    mul_nonneg m0 (mul_nonneg (pow_nonneg L0 6) d0)
  have x2 : 0 ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * ξ) :=
    mul_nonneg m0 (mul_nonneg (pow_nonneg L0 4) ξ0)
  have E0 := W.error
  have e1 : ρ = (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) + (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * ξ) + E := by
    rw [hρ]
    ring
  have ρ0 : 0 ≤ ρ := by linarith only [e1, x1, x2, E0]
  have ρB : ρ ≤ B * ρ := le_mul_of_one_le_left ρ0 B1
  have d1 : d ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) :=
    (le_mul_of_one_le_left d0 (one_le_pow₀ L1)).trans
      (le_mul_of_one_le_left (mul_nonneg (pow_nonneg L0 6) d0) m1)
  have ρ1 : (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) + d + E ≤ ρ := by
    rw [← hξ]
    linarith only [e1, d1]
  have ρ2 : (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) ≤ B * ρ :=
    le_trans (by linarith only [e1, x2, E0]) ρB
  have ρ4 : (m : ℝ) ^ 4 * decay κ L ^ (L * R) ≤ B * ρ := by
    have h1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ξ0 (one_le_pow₀ (n := 4) L1)) m0
    rw [← hξ]
    exact le_trans (by linarith only [h1, e1, x1, E0]) ρB
  have k0 : 0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ := div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg zero_le_one (div_nonneg P.a₁.le P.a₂.le))) P.a₂.le
  -- the two inputs of the closing inequality
  have paid := window_pays_two P' hc₀ W.cell W.nested W.cells W.size W.small W.fine hs₁ hR
    W.exchange W.margin W.inside W.hold W.clean W.gain W.third W.rest W.few W.wall E0 d0 p₁.save
      p₂.save u₁ u₂ ρ1
  rw [← hB] at paid
  have cost := cost_over_le P' d0 p₁.save p₂.save p₁.clean p₂.clean fun i ↦ L * c₀ i
  have S0 : 0 ≤ smallNumber α₁ α₂ e κ s₁ *
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) :=
    mul_nonneg (smallNumber_nonneg P'.k0.le P'.s0)
      (winSum_nonneg P'.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y)
  have h1 := closeSq_sum_le_of P' hc₀ A1 (ρ0.trans ρB) ρ4 k0 A2
    (paid.trans (mul_le_mul_of_nonneg_right A3 (add_nonneg S0 (ρ0.trans ρB))))
      (cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ρ2 k0))) hs
  have h2 := closeSq_centre_of P' hc₀ h1
  rw [← hξ, ← hρ]
  linarith only [h2]

/-- **(4) `near_two`.** TWO PAIRS THAT CANNOT SAVE OVER AN ACTION, ready for the exchange, at the
    distance `R` from the wall of the window. -/
theorem near_two (W : WindowActionTwo F Nc J L m l₁ l T R' c₁ K₁ Q K₂ T₀ t E)
    (P' : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (p₁ : LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V) (p₂ : LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V)
    (u₁ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₁)
    (u₂ : CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₂)
    (d0 : 0 ≤ d) (hA : A = closingNumber α₁ α₂ c₁ K₁ l₁)
    (hB : B = wallFactor α₁ α₂ c₁ K₁ K₂ T₀) (hs₁ : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hκ : κ = 1 / (30 * (A ^ 3 * ((J : ℝ) + 1) ^ 2)))
    (hs : 10 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) : ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ 10000000 * (A ^ 3 * (((J : ℝ) + 1) ^ 2 * (B * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d +
        (L : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E)))) ∧
      (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
        ‖quat (r₁ (y', z)) - quat (r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks L (pt y₀ c₀), ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  have P := P'.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := P'.k1.trans (by norm_num)
  have A1 := (closingNumber_parts (l₁ := l₁) P.a₁ P.a₂ W.gain W.third).1
  rw [← hA] at A1
  obtain ⟨B1, B2⟩ := wallFactor_ge P.a₁ P.a₂ W.gain W.third W.wall W.size
  rw [← hB] at B1 B2
  have B0 : 0 ≤ B := zero_le_one.trans B1
  have A5 : 1 ≤ A := le_trans (by norm_num) A1
  have b0 : 0 < A ^ 3 := pow_pos (lt_of_lt_of_le zero_lt_one A5) 3
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have j1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hJ])
  have j0 : 0 < ((J : ℝ) + 1) ^ 2 := lt_of_lt_of_le zero_lt_one j1
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have m1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 := decay_pow_le P'.k0 k2 hL (mul_pos (mul_pos (by norm_num) b0) j0)
    (wall_slope b0 j0 hκ (le_refl (960 * A ^ 3))) R
  by_cases hR : decay κ L ^ (L * R) ≤ T₀ / 4
  · have hc : c₀ ∈ Win 4 (m - 4) := win_mono (by omega) (by omega) hc₀
    obtain ⟨s, s0, h3, hf, hl⟩ := near_of_close P' hc
      (closeSq_two W P' p₁ p₂ u₁ u₂ d0 hA hB hs₁ hs hc₀ hR)
    refine ⟨s, s0, h3.trans ?_, hf, hl⟩
    have h5 : B * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 * decay κ L ^ (L * R)) + E) ≤
        B * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 *
          Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg L) 4)))
          (zero_le_one.trans m1)) le_rfl) B0
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 j0.le) b0.le
    linarith only [h6]
  · have hR' : 1 ≤ B * Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2))) := by
      have h3 := mul_le_mul B2 ((not_le.mp hR).le.trans h2) (by linarith only [W.size]) B0
      refine le_trans (le_of_eq ?_) h3
      rw [div_mul_div_comm, mul_comm T₀, div_self (mul_ne_zero (by norm_num) W.size.ne')]
    refine ⟨9 * (L : ℝ), mul_nonneg (by norm_num) (zero_le_one.trans L1),
      trivial_two_numbers A5 j1 m1 L1 d0 W.error B0 hR', fun y' z _ _ ↦ ?_,
        apart_le_side hL P.grid (pairs_four P) U₁ U₂ _⟩
    exact (quat_sub_le_two _ _).trans (by linarith only [L1])

omit [∀ μ, NeZero (Nc μ)] in
/-- The crude closeness of two pairs may be taken as small as the numbers of the pairs allow. -/
theorem ready_least (P' : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (M0 : 0 ≤ 625 * (2048 * (slipNumber α₁ α₂ * e) + 17280000 * (((J : ℝ) + 1) ^ 2 * σ))) :
    ∃ s₂ : ℝ, s₂ ≤ s₁ ∧ s₂ ^ 2 =
      625 * (2048 * (slipNumber α₁ α₂ * e) + 17280000 * (((J : ℝ) + 1) ^ 2 * σ)) ∧
        Ready α₁ α₂ L J m y₀ δ e σ κ s₂ U₁ U₂ r₁ r₂ V := by
  obtain ⟨M, hM⟩ : ∃ M, M = 625 * (2048 * (slipNumber α₁ α₂ * e) +
    17280000 * (((J : ℝ) + 1) ^ 2 * σ)) := ⟨_, rfl⟩
  have h1 := P'.crude
  rw [← hM] at h1 M0 ⊢
  have h2 : √M ≤ s₁ := Real.sqrt_le_iff.mpr ⟨P'.s0, h1⟩
  have r0 := Real.sqrt_nonneg M
  refine ⟨√M, h2, Real.sq_sqrt M0, ?_⟩
  refine ⟨P'.pairs, P'.two, P'.k0, P'.k1, P'.gauge, ?_, r0, ?_, P'.q1, ?_⟩
  · rw [Real.sq_sqrt M0, hM]
  · linarith only [h2, P'.s1]
  · have h3 := pow_le_pow_left₀ (mul_nonneg (by norm_num) r0 : 0 ≤ 500 * √M)
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) 2
    linarith only [h3, P'.low]

end Depth

/-! ## Section 5. The theorem -/

section Statement

/-- **(5) `two_pairs_one_two`.** TWO PAIRS THAT CANNOT SAVE OVER AN ACTION ARE ONE, AT A RATE THAT
    READS THE RADIUS OF THE ROWS ALONE. There is a number `C` for `α₁` and `α₂` alone. Let `F` be an
    action over the windows of a block step of the side `L = 2 ^ J`, with its exchange read at two
    radii. Let two pairs of a fine field and frames lie over one coarse field, with fields that are
    clean at a quarter of the number `T₀` of the sites in the box of a window of `m` coarse sites a
    side, neither able to save more than `d` there over `F`, with energies at most `e` at the coarse
    sites. The energies are asked to be small in two ways: `C A ^ 6 (J + 1) ^ 6 (e + d L ^ 2) ≤ 1`
    with the closing number `A`, and `C (J + 1) ^ 6 (e + d L ^ 2) ≤ T₀`. Then one turn `g` of the
    fine lattice carries the second pair to the first: at every coarse site at a distance `R` from
    the wall of the window the frames differ by at most `s`, and the links of the cube by at most
    `s` in the fourth powers, where `s ^ 2` is at most `10 ^ 7 A ^ 3 (J + 1) ^ 2 B` times
    `m ^ 4 (L ^ 6 d + L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))) + E`. The factor `B` holds what
    reads the number of the sites; the rate of the fall and `A` are free of it and of the cell. -/
theorem two_pairs_one_two {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (J L m l₁ l T R' : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (F : (Link4D Nf → SU2Group) → ℝ) (c₁ K₁ Q K₂ T₀ t E : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
      (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
      (d e A B : ℝ), WindowActionTwo F Nc J L m l₁ l T R' c₁ K₁ Q K₂ T₀ t E → 0 ≤ d → 0 ≤ e →
        A = closingNumber α₁ α₂ c₁ K₁ l₁ → B = wallFactor α₁ α₂ c₁ K₁ K₂ T₀ →
          C * (A ^ 6 * (((J : ℝ) + 1) ^ 6 * (e + d * (L : ℝ) ^ 2))) ≤ 1 →
          C * (((J : ℝ) + 1) ^ 6 * (e + d * (L : ℝ) ^ 2)) ≤ T₀ →
            LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V → LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V →
              CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₁ →
              CleanOn (offOne quatHom) (T₀ / 4) (placeBox (blockBase L y₀) 0 (T + 1)) U₂ →
              ∃ g : Site4D Nf → SU2Group, ∀ (R : ℕ) (c₀ : Pt),
                c₀ ∈ Win (7 + R) (m - 7 - R) → ∃ s : ℝ, 0 ≤ s ∧
                  s ^ 2 ≤ 10000000 * (A ^ 3 * (((J : ℝ) + 1) ^ 2 * (B * ((m : ℝ) ^ 4 *
                    ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 *
                      Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E)))) ∧
                  (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
                    ‖quat (r₁ (y', z)) - quat (turnedFrames g r₂ (y', z))‖ ≤ s) ∧
                  ∑ l ∈ cubeLinks L (pt y₀ c₀),
                    ‖quat (U₁ l) - quat (turnedField g U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  obtain ⟨Cr, Cr0, hCr⟩ := exists_regular_const a₁ a₂
  have u1 := (one_div_pos.mpr a₁).le
  have u2 := (one_div_pos.mpr a₂).le
  have sl0 : 0 ≤ slipNumber α₁ α₂ := by
    unfold slipNumber
    linarith only [u1, u2]
  have N0 : 0 ≤ partNumber α₁ α₂ := by
    unfold partNumber
    linarith only [u1, u2]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr) := ⟨_, rfl⟩
  have s0 : 0 ≤ S := by linarith only [hS, sl0, Cr0]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 32400000000 + 1024 * slipNumber α₁ α₂ + 36864 * Cr +
      20995200000000000000 * S + 900 * partNumber α₁ α₂ + 225000000 * S := ⟨_, rfl⟩
  have c1 : 32400000000 ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c2 : 1024 * slipNumber α₁ α₂ ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c3 : 36864 * Cr ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c4 : 20995200000000000000 * S ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c5 : 900 * partNumber α₁ α₂ ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c6 : 225000000 * S ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c1
  refine ⟨C, C0, ?_⟩
  intro J L m l₁ l T R' Nf Nc _ _ F c₁ K₁ Q K₂ T₀ t E U₁ U₂ r₁ r₂ V y₀ d e A B W d0 e0 hA hB hX hY
    p₁ p₂ v₁ v₂
  have hL0 : 0 < L := by
    rw [W.side]
    exact Nat.two_pow_pos J
  have hL2 : 2 ≤ L := by
    rw [W.side]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt W.step)
  have h4 : ∀ μ, 4 ≤ Nc μ := fun μ ↦ (Nat.le_add_left 4 m).trans (W.room μ)
  have t1 : (1 : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hx : e ≤ e + d * (L : ℝ) ^ 2 := le_add_of_nonneg_right (mul_nonneg d0 (sq_nonneg _))
  have A1 := (closingNumber_parts (l₁ := l₁) a₁ a₂ W.gain W.third).1
  rw [← hA] at A1
  have A5 : 1 ≤ A := le_trans (by norm_num) A1
  obtain ⟨X, hXe⟩ : ∃ X, X = ((J : ℝ) + 1) ^ 6 * (e + d * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hXe]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans t1) 6) (e0.trans hx)
  rw [← hXe] at hX hY
  have X6 : 0 ≤ A ^ 6 * X := mul_nonneg (pow_nonneg (zero_le_one.trans A5) 6) X0
  have hX1 : C * X ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left X0 (one_le_pow₀ A5)) C0.le).trans hX
  obtain ⟨m1, m2, m3, m4, m5⟩ := pairs_numbers a₁ a₂ Cr0.le e0 hx t1 hXe hX1 c1 c2 c3
  obtain ⟨g, hG⟩ := exists_inGauge hL0 W.grid r₁ r₂
  have p₂' := lowOver_turned W.gauge p₂ g
  have q₁ := calm_over a₁.le a₂.le W.room (fun y h1 h2 ↦
    hCr L Nf Nc U₁ r₁ V y e d hL0 W.grid h4 e0 d0 m5 h1 h2) p₁.save p₁.clean p₁.low
  have q₂ := calm_over a₁.le a₂.le W.room (fun y h1 h2 ↦
    hCr L Nf Nc (turnedField g U₂) (turnedFrames g r₂) V y e d hL0 W.grid h4 e0 d0 m5 h1 h2)
      p₂'.save p₂'.clean p₂'.low
  have n6 : 900 * (A ^ 3) ^ 2 * partNumber α₁ α₂ * X ≤ 1 := by
    have h1 := part_of_one X6 c5 hX
    have h2 : 900 * (A ^ 3) ^ 2 * partNumber α₁ α₂ * X =
        900 * partNumber α₁ α₂ * (A ^ 6 * X) := by ring
    rwa [h2]
  have n7 : 225000000 * (A ^ 3) ^ 2 * S * X ≤ 1 := by
    have h1 := part_of_one X6 c6 hX
    have h2 : 225000000 * (A ^ 3) ^ 2 * S * X = 225000000 * S * (A ^ 6 * X) := by ring
    rwa [h2]
  have n1 := part_of_one X0 c1 hX1
  have n4 := part_of_one X0 c4 hX1
  have n8 : 1000000 * (S * X) ≤ T₀ := by
    have h1 := mul_le_mul_of_nonneg_right c6 X0
    have h2 := mul_nonneg s0 X0
    linarith only [h1, h2, hY]
  rw [hS] at n4 n7
  rw [hXe] at n1 n4 n6 n7
  obtain ⟨κ, s, hκ, P', hs⟩ := ready_of_small A5 Cr0.le hx
    ⟨a₁, a₂, W.side, W.grid, W.room, mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) e0, e0, m1, m2,
      m3, m4, q₁, q₂⟩ hL2 hG n1 n4 n6 n7
  -- the crude closeness is small against the number of the sites
  obtain ⟨x, hxd⟩ : ∃ x, x = e + d * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by
    rw [hxd]
    exact e0.trans hx
  obtain ⟨M, hM⟩ : ∃ M, M = 625 * (2048 * (slipNumber α₁ α₂ * e) +
      17280000 * (((J : ℝ) + 1) ^ 2 * (Cr * (e + d * (L : ℝ) ^ 2)))) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM, ← hxd]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg sl0 e0))
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg Cr0.le x0))))
  have M1 : M ≤ S * X := by
    have j2 : ((J : ℝ) + 1) ^ 2 ≤ ((J : ℝ) + 1) ^ 6 := pow_le_pow_right₀ t1 (by norm_num)
    have h1 : e ≤ ((J : ℝ) + 1) ^ 6 * x := by
      rw [← hxd] at hx
      exact hx.trans (le_mul_of_one_le_left x0 (one_le_pow₀ t1))
    have h2 := mul_le_mul_of_nonneg_left h1 sl0
    have h3 := mul_le_mul_of_nonneg_right j2 (mul_nonneg Cr0.le x0)
    have h5 : S * X = 625 * (2048 * (slipNumber α₁ α₂ * (((J : ℝ) + 1) ^ 6 * x)) +
        17280000 * (((J : ℝ) + 1) ^ 6 * (Cr * x))) := by
      rw [hS, hXe, hxd]
      ring
    rw [h5, hM, ← hxd]
    linarith only [h2, h3]
  obtain ⟨s₂, i1, i2, P''⟩ := ready_least P' (by rw [← hM]; exact M0)
  rw [← hM] at i2
  have hs₁ : (500 * s₂) ^ 2 ≤ T₀ / 4 := by
    rw [mul_pow, i2]
    linarith only [M1, n8]
  have hs' : 10 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₂) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans A5) 3) (sq_nonneg _))) (by norm_num)) hs
    unfold smallNumber
    linarith only [i1]
  exact ⟨g, fun R c₀ hc₀ ↦ near_two W P'' p₁ p₂' v₁ (cleanOn_turned v₂ g) d0 hA hB hs₁ hκ hs' hc₀⟩

end Statement

end

end Aperanton.TwoPairsOverTheActionOfALevelAreOneAtARateThatReadsTheRowsAlone4D
