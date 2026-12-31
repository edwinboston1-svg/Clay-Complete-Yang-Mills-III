/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
/-!
# The rest of two pairs that cannot save over an action is exchanged in a window

Namespace `Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D`.

## What it binds

One framed block step of side `L` over an action `F` of the fine SU(2) field. The energy of a pair
of a fine field and frames over a coarse field `V` is `F U` plus the rest of the energy of the
coarse sites of a window: `α₁` times the noises of the coarse links and `α₂ / L ^ 2` times what the
frames are above the least ones (`siteRest`, set 1222ty). Two pairs `(U₁, r₁)`, `(U₂, r₂)` that
cannot save more than `d` in the window against clean fields (`CannotSaveOver`), near one another in
one gauge (`Ready`, set 1222ro).

## What it proves

1. `le_of_all_multiples`: WHAT HOLDS FOR `a + t b` AT EVERY POSITIVE `t` HOLDS FOR `b`, and
   `siteEnergy_multiple`: the energy of a coarse site at the numbers `t α₁`, `t α₂` is its
   plaquettes plus `t` times its rest.
2. `siteCost_le_of_cannotSaveOver`: a clean pair that cannot save over an action keeps the cost of
   the frames of each coarse site within `d` of the least one. `calm_over`: so it is calm in the
   window (`Calm`), with its whole energy in the place of what it can save.
3. `exchange_rest_at`: THE EXCHANGE OF THE REST AT ONE COARSE SITE, with half of the weight times
   `α₁` times the gain of the means, and an error of the third order. `rim_rest_le`: the rest near
   the walls.
4. `action_pays`: WHAT THE ACTION PAYS. Half of `α₁` times the gains of the window is at most what
   `F` of the two fields with exchanged parts is above `F` of the two old ones, the closeness times
   the small number, `2 d`, and the walls.
5. `cost_over_le`: THE SPREAD OF THE FRAMED FIELDS of the two pairs, summed over the window, by the
   gaps of the plaquettes, the gains, the closeness times the energy, and `m ^ 4 L ^ 6 d`.

## The proof

The exchange of the energy of one coarse site (root 3015) holds for all numbers `α₁`, `α₂` at once.
At `t α₁`, `t α₂` it is linear in `t`, so its part with the factor `t` holds by itself: this is the
exchange of the rest. A pair saves at most its whole energy, `m ^ 4 e` in the window. With that
number the pairs are calm in the sense of root 3132, and the lemmas of that module read them. The
true number `d` enters where a pair is compared with its own changes: the frames of one site in 2
and 5, the exchange in the whole window in 4.

## The row

The uniqueness of the pairs that cannot save over the action of a level needs what the frames and
the noises pay in the exchange apart from the plaquettes, since the plaquettes are paid by the
action. The number `d` stands beside `m ^ 4 L ^ 6`, as for Wilson's action.

## The constants at the values the hypotheses force

At `α₁ = α₂ = 1` the error of the closeness is `1.56 * 10 ^ 11` times the small number, and the
walls have `41664`. The small number is the root of `87483 e`, plus the slope `κ` of the parts and
`500` times the crude closeness.

## The controls

Equal pairs: the gains and the closeness vanish and 4 reads `0 ≤ 2 d` and the walls. One multiple
`t` alone gives `b ≤ d` up to `c - a`: this is the forged claim.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`le_of_all_multiples`; `siteEnergy_multiple`; `sum_energy_sub_eq`; `siteCost_le_of_cannotSaveOver`;
`cannotSave_of_low`; `calm_over`; `exchange_rest_at`; `rim_rest_le`; `action_le_swapped`;
`action_pays`; `fieldDiff_at_of_frames`; `cost_over_le`.

## The domain of the statements

Coarse tori in four dimensions with `m + 4` sites a side at least, fine tori of `L` times the side,
`L = 2 ^ J` with `J ≥ 1`, SU(2), every real function `F` of the fine field, all `α₁, α₂ > 0`.
-/

set_option autoImplicit false

namespace Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt
  shift_pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up dn mem_sites up_self up_of_ne dn_self dn_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField turn size energy)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
open Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D (siteRest
  siteEnergy_eq CannotSaveOver)

/-! ## Section 1. The rest of the energy, from the energy at every multiple of its two numbers -/

section Multiples

/-- **(1) `le_of_all_multiples`.** What holds for `a + t b` at every positive `t` holds for `b`. -/
theorem le_of_all_multiples {a b c d : ℝ} (h : ∀ t : ℝ, 0 < t → a + t * b ≤ c + t * d) :
    b ≤ d := by
  by_contra hbd
  push Not at hbd
  have h1 : 0 < b - d := sub_pos.mpr hbd
  obtain ⟨t, ht⟩ : ∃ t, t = (|c - a| + 1) / (b - d) := ⟨_, rfl⟩
  have t0 : 0 < t := by
    rw [ht]
    exact div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) h1
  have h2 := h t t0
  have h3 : t * (b - d) = |c - a| + 1 := by
    rw [ht]
    exact div_mul_cancel₀ _ h1.ne'
  have h4 := le_abs_self (c - a)
  linarith only [h2, h3, h4]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- The energy of a coarse site at a multiple of its two numbers. -/
theorem siteEnergy_multiple (t α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    siteEnergy (t * α₁) (t * α₂) L U r V y = blockPlaq L U y + t * siteRest α₁ α₂ L U r V y := by
  unfold siteEnergy siteRest
  ring

end Multiples

/-! ## Section 2. Changes of the frames alone -/

section Frames

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L m T : ℕ} {α₁ α₂ δ s e σ : ℝ}
  {y₀ : Site4D Nc} {F : (Link4D Nf → SU2Group) → ℝ} {U : Link4D Nf → SU2Group}
  {r r' : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group} {c : Pt}

/-- **(2) `sum_energy_sub_eq`.** A change of the frames of one coarse site in a window changes the
    energy of the window by the change of the cost of these frames. -/
theorem sum_energy_sub_eq (hm : ∀ μ, m + 1 < Nc μ) (hc : c ∈ Win 2 (m - 1))
    (hr : ∀ y', y' ≠ pt y₀ c → ∀ z, r' (y', z) = r (y', z)) :
    ∑ b ∈ Win 1 m, siteEnergy α₁ α₂ L U r' V (pt y₀ b) -
      ∑ b ∈ Win 1 m, siteEnergy α₁ α₂ L U r V (pt y₀ b) =
        siteCost α₁ α₂ L U r' V (pt y₀ c) - siteCost α₁ α₂ L U r V (pt y₀ c) := by
  have hc2 : c ∈ Win 1 m := mem_win.mpr fun μ ↦ by
    have h1 := mem_win.mp hc μ
    omega
  -- the energies of the frames differ at one site
  have e1 : ∑ b ∈ Win 1 m, (cornerEnergy (cubeLinks L) U r' (pt y₀ b) -
      cornerEnergy (cubeLinks L) U r (pt y₀ b)) =
        cornerEnergy (cubeLinks L) U r' (pt y₀ c) - cornerEnergy (cubeLinks L) U r (pt y₀ c) :=
    sum_window_one (f := fun y ↦ cornerEnergy (cubeLinks L) U r' y -
      cornerEnergy (cubeLinks L) U r y) hm hc2 fun y hy ↦ by
        rw [cornerEnergy_congr (hr y hy), sub_self]
  -- the noises along one axis differ at two sites
  have e2 : ∀ ν, ∑ b ∈ Win 1 m, (linkNoise L U r' V (pt y₀ b) ν - linkNoise L U r V (pt y₀ b) ν) =
      linkNoise L U r' V (pt y₀ c) ν - linkNoise L U r V (pt y₀ c) ν +
        (linkNoise L U r' V (prev (pt y₀ c) ν) ν - linkNoise L U r V (prev (pt y₀ c) ν) ν) :=
    fun ν ↦ sum_window_two (f := fun y ↦ linkNoise L U r' V y ν - linkNoise L U r V y ν) hm hc ν
      fun y hy hy' ↦ by
        rw [linkNoise_congr (hr y hy) (hr _ hy'), sub_self]
  have e4 : ∀ y, siteEnergy α₁ α₂ L U r' V y - siteEnergy α₁ α₂ L U r V y =
      α₂ / (L : ℝ) ^ 2 * (cornerEnergy (cubeLinks L) U r' y - cornerEnergy (cubeLinks L) U r y) +
        α₁ * ∑ ν, (linkNoise L U r' V y ν - linkNoise L U r V y ν) := fun y ↦ by
    rw [sum_sub_distrib]
    change blockPlaq L U y + α₁ * ∑ ν, linkNoise L U r' V y ν +
        α₂ * ((cornerEnergy (cubeLinks L) U r' y - leastCorner L U y) / (L : ℝ) ^ 2) -
      (blockPlaq L U y + α₁ * ∑ ν, linkNoise L U r V y ν +
        α₂ * ((cornerEnergy (cubeLinks L) U r y - leastCorner L U y) / (L : ℝ) ^ 2)) = _
    ring
  rw [← sum_sub_distrib, sum_congr rfl fun b _ ↦ e4 (pt y₀ b), sum_add_distrib, ← mul_sum, e1,
    ← mul_sum, sum_comm, sum_congr rfl fun ν _ ↦ e2 ν]
  unfold siteCost
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  ring

/-- **(2) `siteCost_le_of_cannotSaveOver`.** If a clean field with its frames cannot save more than
    `δ` over an action, then no change of the frames of one coarse site in the window lowers their
    cost by more than `δ`. -/
theorem siteCost_le_of_cannotSaveOver (hm : ∀ μ, m + 1 < Nc μ)
    (h : CannotSaveOver F α₁ α₂ L y₀ m T s δ U r V)
    (hU : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U)
    (hc : c ∈ Win 2 (m - 1)) (hr : ∀ y', y' ≠ pt y₀ c → ∀ z, r' (y', z) = r (y', z)) :
    siteCost α₁ α₂ L U r V (pt y₀ c) ≤ siteCost α₁ α₂ L U r' V (pt y₀ c) + δ := by
  have h1 := h U r' (fun _ _ _ ↦ rfl) (fun y' hy' z ↦ hr y' (hy' c hc) z) hU
  have h2 := sum_energy_sub_eq (α₁ := α₁) (α₂ := α₂) (L := L) (U := U) (V := V) hm hc hr
  have h3 : ∀ q : Site4D Nc × Site4D Nf → SU2Group,
      ∑ b ∈ Win 1 m, siteEnergy α₁ α₂ L U q V (pt y₀ b) = ∑ b ∈ Win 1 m, blockPlaq L U (pt y₀ b) +
        ∑ b ∈ Win 1 m, siteRest α₁ α₂ L U q V (pt y₀ b) := fun q ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ ↦ siteEnergy_eq α₁ α₂ L U q V (pt y₀ b)
  rw [h3, h3] at h2
  linarith only [h1, h2]

/-- No pair can save more than its whole energy. -/
theorem cannotSave_of_low (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂)
    (hl : ∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ e) :
    CannotSave α₁ α₂ L y₀ m ((m : ℝ) ^ 4 * e) U r V := by
  intro U' q _ _
  have h1 : ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ (m : ℝ) ^ 4 * e := by
    refine (sum_le_sum fun c hc ↦
      hl c (win_mono (Nat.zero_le _) (Nat.le_succ m) hc)).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_win_one]
  have h2 : 0 ≤ ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U' q V (pt y₀ c) :=
    sum_nonneg fun c _ ↦ siteEnergy_nonneg h₁ h₂ L U' q V _
  linarith only [h1, h2]

/-- **(2) `calm_over`.** A pair with small energies in a window that cannot save over an action is
    calm there, with its whole energy in the place of what it can save, once the frames of such
    pairs are known to be regular. -/
theorem calm_over (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hreg : ∀ y : Site4D Nc, (∀ y', Within 2 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) →
      (∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
        siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) →
          size (cubeBox L) (framedField L U r y) ≤ σ)
    (h : CannotSaveOver F α₁ α₂ L y₀ m T s δ U r V)
    (hU : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U)
    (hl : ∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ e) :
    Calm α₁ α₂ L m y₀ ((m : ℝ) ^ 4 * e) e σ U r V := by
  refine ⟨cannotSave_of_low h₁ h₂ hl, hl, fun c hc ↦ hreg _ (fun y' hy' ↦ ?_) fun r' hr ↦ ?_⟩
  · have h1 := mem_win.mp hc 0
    obtain ⟨c', hc', rfl, -⟩ := within_win le_rfl hc hy'
    exact hl c' (win_mono (Nat.zero_le _) (by omega) hc')
  · exact siteCost_le_of_cannotSaveOver (fun μ ↦ lt_of_lt_of_le (by omega) (hm μ)) h hU hc hr

end Frames

/-! ## Section 3. The rest of the energy at one coarse site -/

section RestAt

variable {Nf Nc : Fin 4 → ℕ} {L J m R : ℕ} {y₀ : Site4D Nc} {b₀ c c₀ : Pt}
  {α₁ α₂ δ e σ s s₁ κ : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(3) `exchange_rest_at`.** THE EXCHANGE OF THE REST OF THE ENERGY AT ONE COARSE SITE of the
    window: two calm pairs, near one another there, exchange the parts of the window, and the noises
    and the energies of the frames lose half of the weight times `α₁` times the gain of the means,
    up to an error of the third order. The plaquettes do not enter. -/
theorem exchange_rest_at (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hJ : 2 ≤ L)
    (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hG : InGauge L r₁ r₂)
    (hn : ∀ c ∈ Win 4 (m - 4), NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s₁) (hs₁ : 500 * s₁ ≤ 1 / 2)
    (q1 : partNumber α₁ α₂ * e ≤ 1)
    (hE : 162 * e + 419904 * (500 * s₁) ^ 2 ≤ 1 / 100000000) (hc : c ∈ Win 6 (m - 6))
    (h : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s) (hs : s ≤ s₁) :
    siteRest α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₁ U₂)
        (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂) V (pt y₀ c) +
      siteRest α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₂ U₁)
        (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁) V (pt y₀ c) +
        1 / 2 * swapWeight κ L m y₀ b₀ c * (α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c)) ≤
      siteRest α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteRest α₁ α₂ L U₂ r₂ V (pt y₀ c) +
        (24000 * α₁ + 600000 * α₂) * (swapWeight κ L m y₀ b₀ c * (500 * s) ^ 2 *
          (√(partNumber α₁ α₂ * e) + κ + 500 * s)) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have k2 : κ ≤ 1 := k1.trans (by norm_num)
  have h1 := mem_win.mp hc 0
  have c1 : c ∈ Win 5 (m - 5) := win_mono (by norm_num) (by omega) hc
  have c2 : c ∈ Win 2 (m - 1) := win_mono (by norm_num) (by omega) hc
  have s0 := h.s0
  have t0 : 0 ≤ 500 * s := mul_nonneg (by norm_num) s0
  have t1 : 500 * s ≤ 1 / 2 := by linarith only [hs, hs₁]
  have p0 : ∀ z : Site4D Nf, 0 ≤ finePart κ L m y₀ b₀ z := fun z ↦ (placePart_bounds k0 k2 hL _).1
  have p1 : ∀ z : Site4D Nf, finePart κ L m y₀ b₀ z ≤ 1 := fun z ↦
    (placePart_bounds k0 k2 hL _).2.trans (by norm_num)
  have n0 : 0 ≤ partNumber α₁ α₂ * e := mul_nonneg (add_nonneg (add_nonneg zero_le_one
    (one_div_pos.mpr P.a₁).le) (add_nonneg (by norm_num) (one_div_pos.mpr P.a₂).le)) P.e0
  have hq := Real.sq_sqrt n0
  obtain ⟨a1, a2, a3⟩ := parts_at P.a₁ P.a₂ hL P.grid h4 P.e0 P.e1 P.first hc
  obtain ⟨b1, b2, b3⟩ := parts_at P.a₁ P.a₂ hL P.grid h4 P.e0 P.e1 P.second hc
  rw [← hq] at a1 a3 b1 b3
  have half : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
      Calm α₁ α₂ L m y₀ δ e σ U r V → ∀ ν, 1 / 2 ≤
        inner ℝ (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) :=
    fun p ν ↦ by
      have h2 := (calm_inner P.a₁ P.a₂ hL P.grid h4 P.e1 p c2 ν).trans P.e2
      linarith only [h2]
  have g1 : ∀ a ∈ sites (cubeBox L), ‖boxFrame L (pt y₀ c) r₁ (pt y₀ c) a -
      boxFrame L (pt y₀ c) r₂ (pt y₀ c) a‖ ≤ 500 * s := fun a ha ↦ by
    have hz := near_place hL P.grid (pt y₀ c) ha
    exact (frames_near hG h hz hz).trans (by linarith only [s0])
  have g2 : ∀ ν, ∀ a ∈ midBlock L,
      ‖boxFrame L (pt y₀ c) r₁ (shiftSite4D (pt y₀ c) ν) (ahead a ν L) -
        boxFrame L (pt y₀ c) r₂ (shiftSite4D (pt y₀ c) ν) (ahead a ν L)‖ ≤ 500 * s :=
    fun ν a ha ↦ by
      have hz := near_place hL P.grid (pt y₀ c) (ahead_mem_cube ha ν)
      have hz' := near_place hL P.grid (shiftSite4D (pt y₀ c) ν) (mid_mem_sites ha)
      rw [place_shift P.grid] at hz'
      exact (frames_near hG h hz hz').trans (by linarith only [s0])
  obtain ⟨E₁, E₂⟩ := swapped_energy_le (b₀ := b₀) P hJ k0 k1 hG hn hs₁ hc
  have e5 : ∀ t : ℝ, pairGain (t * α₁) L U₁ U₂ r₁ r₂ (pt y₀ c) = blockGap L U₁ U₂ (pt y₀ c) +
      t * α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c) := fun t ↦ by
    unfold pairGain
    rw [midDiff_eq hL P.grid h4]
    rfl
  -- the exchange of the whole energy, at every multiple of the two numbers
  refine le_of_all_multiples
    (a := blockPlaq L (swapField (finePart κ L m y₀ b₀) U₁ U₂) (pt y₀ c) +
      blockPlaq L (swapField (finePart κ L m y₀ b₀) U₂ U₁) (pt y₀ c) +
        1 / 2 * swapWeight κ L m y₀ b₀ c * blockGap L U₁ U₂ (pt y₀ c))
    (c := blockPlaq L U₁ (pt y₀ c) + blockPlaq L U₂ (pt y₀ c) +
      10368 * (swapWeight κ L m y₀ b₀ c * (500 * s) ^ 2 *
        (√(partNumber α₁ α₂ * e) + κ + 500 * s))) fun t ht ↦ ?_
  have h9 : siteEnergy (t * α₁) (t * α₂) L (swapField (finePart κ L m y₀ b₀) U₁ U₂)
        (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂) V (pt y₀ c) +
      siteEnergy (t * α₁) (t * α₂) L (swapField (finePart κ L m y₀ b₀) U₂ U₁)
        (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁) V (pt y₀ c) +
        1 / 2 * swapWeight κ L m y₀ b₀ c * pairGain (t * α₁) L U₁ U₂ r₁ r₂ (pt y₀ c) ≤
      siteEnergy (t * α₁) (t * α₂) L U₁ r₁ V (pt y₀ c) +
        siteEnergy (t * α₁) (t * α₂) L U₂ r₂ V (pt y₀ c) +
          (10368 + 24000 * (t * α₁) + 600000 * (t * α₂)) *
            (swapWeight κ L m y₀ b₀ c * (500 * s) ^ 2 *
              (√(partNumber α₁ α₂ * e) + κ + 500 * s)) :=
    swap_energy_le (mul_nonneg ht.le P.a₁.le) (mul_nonneg ht.le P.a₂.le) hJ P.grid h4 (pt y₀ c) V
      p0 p1 (slow_of_win k0 k1 hL P.grid P.room y₀ b₀ c1) t0 t1 (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr q1) (parts_or_near P hG hn hs₁) g1 g2
          (links_box_near hL P.grid h4 hG h) (framed_box_near h) a1 b1
            (fun ν ↦ (a2 ν).trans hq.ge) (fun ν ↦ (b2 ν).trans hq.ge) (half P.first)
              (half P.second) a3 b3 (E₁.trans hE) (E₂.trans hE)
  rw [e5, siteEnergy_multiple, siteEnergy_multiple, siteEnergy_multiple, siteEnergy_multiple] at h9
  refine le_trans (le_of_eq ?_) (h9.trans (le_of_eq ?_))
  · ring
  · ring

/-- **(3) `rim_rest_le`.** Near the walls of the window a swapped pair has nearly the rest of the
    energy of the old one. -/
theorem rim_rest_le (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ) (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    (hc : c ∈ Win 1 m) (hc' : c ∉ Win 6 (m - 6)) (U U' : Link4D Nf → SU2Group)
    (r r' : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    siteRest α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U U')
        (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r r') V (pt y₀ c) ≤
      siteRest α₁ α₂ L U r V (pt y₀ c) +
        (24 * α₁ + 5184 * α₂) * ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R))) := by
  refine le_of_all_multiples
    (a := blockPlaq L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U U') (pt y₀ c))
    (c := blockPlaq L U (pt y₀ c) + 256 * ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R)))) fun t ht ↦ ?_
  have h9 := rim_energy_le (y₀ := y₀) (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) k0 k1 hL hNf hm
    hc₀ hc hc' U U' r r' V
  rw [siteEnergy_multiple, siteEnergy_multiple] at h9
  refine h9.trans (le_of_eq ?_)
  ring

end RestAt

/-! ## Section 4. What the action has to pay for the exchange in a window -/

section Pays

variable {Nf Nc : Fin 4 → ℕ} {L J m R T : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {α₁ α₂ δ d e σ s s₁ κ : ℝ} {F : (Link4D Nf → SU2Group) → ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- Two pairs that cannot save over an action cannot save together when they exchange parts. -/
theorem action_le_swapped (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {b₀ : Pt}
    (h₁ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₁ r₁ V)
    (h₂ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₂ r₂ V)
    (g₁ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1))
      (swapField (finePart κ L m y₀ b₀) U₁ U₂))
    (g₂ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1))
      (swapField (finePart κ L m y₀ b₀) U₂ U₁)) :
    F U₁ + F U₂ + ∑ c ∈ Win 1 m, (siteRest α₁ α₂ L U₁ r₁ V (pt y₀ c) +
        siteRest α₁ α₂ L U₂ r₂ V (pt y₀ c)) ≤
      F (swapField (finePart κ L m y₀ b₀) U₁ U₂) + F (swapField (finePart κ L m y₀ b₀) U₂ U₁) +
        ∑ c ∈ Win 1 m, (siteRest α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₁ U₂)
            (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂) V (pt y₀ c) +
          siteRest α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₂ U₁)
            (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁) V (pt y₀ c)) + 2 * d := by
  have h3 := h₁ _ (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂)
    (fun _ _ hz ↦ swapField_of_zero (finePart_outside hL hNf hz))
      (fun _ hy _ ↦ swapFrames_of_zero (coarsePart_outside hy)) g₁
  have h5 := h₂ _ (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁)
    (fun _ _ hz ↦ swapField_of_zero (finePart_outside hL hNf hz))
      (fun _ hy _ ↦ swapFrames_of_zero (coarsePart_outside hy)) g₂
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [h3, h5]

/-- **(4) `action_pays`.** WHAT THE ACTION PAYS. Two pairs that cannot save more than `d` over an
    action exchange the parts of a window. Half of `α₁` times the gains of the means, summed with
    the weight of the exchange, is at most what the action of the two new fields is above the action
    of the two old ones, the closeness times the small number, `2 d`, and the walls. -/
theorem action_pays (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    (h₁ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₁ r₁ V)
    (h₂ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₂ r₂ V)
    (g₁ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1))
      (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂))
    (g₂ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1))
      (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁)) :
    F U₁ + F U₂ +
        1 / 2 * (α₁ * winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂)) ≤
      F (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂) +
        F (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁) +
          250000 * (24000 * α₁ + 600000 * α₂) * (smallNumber α₁ α₂ e κ s₁ *
            winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) + 2 * d +
              8 * (24 * α₁ + 5184 * α₂) *
                ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) := by
  classical
  have P := Q.pairs
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have hL := pairs_side P
  have a₁ := P.a₁
  have a₂ := P.a₂
  have C0 : 0 ≤ 24000 * α₁ + 600000 * α₂ := by linarith only [a₁, a₂]
  obtain ⟨X, hX⟩ : ∃ X, X = (24 * α₁ + 5184 * α₂) *
      ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R))) := ⟨_, rfl⟩
  have q0 := (decay_facts Q.k0 k2 hL).1
  have X0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (by linarith only [a₁, a₂]) (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4)
      (mul_nonneg (by norm_num) (pow_nonneg q0.le _)))
  have inn : ∀ c ∈ Win 6 (m - 6), c ∈ Win 4 (m - 4) := fun c hc ↦
    win_mono (by norm_num) (by omega) hc
  have hsub : Win 6 (m - 6) ⊆ Win 1 m := fun c hc ↦ win_mono (by norm_num) (Nat.sub_le m 6) hc
  -- the gain and the error of one site in the middle of the window
  obtain ⟨G, hG⟩ : ∃ G : Pt → ℝ, ∀ c, G c = 1 / 2 *
      (α₁ * (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c))) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Pt → ℝ, ∀ c, E c = 250000 * (24000 * α₁ + 600000 * α₂) *
      (smallNumber α₁ α₂ e κ s₁ *
        (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hin : ∀ c ∈ Win 6 (m - 6),
      siteRest α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₁ r₂) V (pt y₀ c) +
        siteRest α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₂ r₁) V (pt y₀ c) + G c ≤
      siteRest α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteRest α₁ α₂ L U₂ r₂ V (pt y₀ c) + E c := by
    intro c hc
    have h3 := exchange_rest_at (b₀ := fun i ↦ L * c₀ i) P Q.two Q.k0 Q.k1 Q.gauge
      (fun c' hc' ↦ nearPair_crude Q hc') Q.s1 Q.q1 Q.low hc (nearPair_close Q (inn c hc))
        (close_le Q (inn c hc))
    have w0 := swapWeight_nonneg (m := m) (y₀ := y₀) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL c
    have n0 := closeSq_nonneg J L U₁ U₂ r₁ r₂ (pt y₀ c)
    have h5 : (500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c))) ^ 2 =
        250000 * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c) := by
      rw [mul_pow, Real.sq_sqrt n0]
      norm_num
    have h6 : √(partNumber α₁ α₂ * e) + κ + 500 * √(closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) ≤
        smallNumber α₁ α₂ e κ s₁ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (close_le Q (inn c hc)) (by norm_num))
    rw [h5] at h3
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6
      (mul_nonneg w0 (mul_nonneg (by norm_num) n0 :
        0 ≤ 250000 * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) C0
    rw [hG, hE]
    linarith only [h3, h7]
  have h3 : ∀ c ∈ Win 1 m,
      siteRest α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₁ r₂) V (pt y₀ c) +
        siteRest α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₂ r₁) V (pt y₀ c) ≤
      siteRest α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteRest α₁ α₂ L U₂ r₂ V (pt y₀ c) +
        ((if c ∈ Win 6 (m - 6) then E c - G c else 0) + 2 * X) := fun c hc ↦ by
    by_cases hc' : c ∈ Win 6 (m - 6)
    · simp only [hc', ↓reduceIte]
      have h5 := hin c hc'
      linarith only [h5, X0]
    · simp only [hc', ↓reduceIte]
      have h5 := rim_rest_le (y₀ := y₀) a₁.le a₂.le Q.k0 k2 hL P.grid P.room hc₀ hc hc' U₁ U₂
        r₁ r₂ V
      have h6 := rim_rest_le (y₀ := y₀) a₁.le a₂.le Q.k0 k2 hL P.grid P.room hc₀ hc hc' U₂ U₁
        r₂ r₁ V
      rw [← hX] at h5 h6
      linarith only [h5, h6]
  have h5 := sum_le_sum h3
  have h6 : ∑ c ∈ Win 1 m, (if c ∈ Win 6 (m - 6) then E c - G c else 0) =
      ∑ c ∈ Win 6 (m - 6), E c - ∑ c ∈ Win 6 (m - 6), G c := by
    rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_sub_distrib]
  rw [sum_add_distrib (f := fun c ↦ siteRest α₁ α₂ L U₁ r₁ V (pt y₀ c) +
    siteRest α₁ α₂ L U₂ r₂ V (pt y₀ c)), sum_add_distrib (f := fun c ↦
      if c ∈ Win 6 (m - 6) then E c - G c else 0), h6, sum_const, nsmul_eq_mul, card_win_one] at h5
  have hsG : ∑ c ∈ Win 6 (m - 6), G c =
      1 / 2 * (α₁ * winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂)) := by
    unfold winSum
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun c _ ↦ hG c
  have hsE : ∑ c ∈ Win 6 (m - 6), E c = 250000 * (24000 * α₁ + 600000 * α₂) *
      (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂)) := by
    unfold winSum
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun c _ ↦ hE c
  rw [hsG, hsE] at h5
  have key := action_le_swapped hL P.grid h₁ h₂ g₁ g₂
  have h8 : 8 * (24 * α₁ + 5184 * α₂) * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) =
      (m : ℝ) ^ 4 * (2 * X) := by
    rw [hX]
    ring
  rw [h8]
  linarith only [key, h5]

end Pays

/-! ## Section 5. The difference of the framed fields, from the frames alone -/

section Framed

variable {Nf Nc : Fin 4 → ℕ} {L J m : ℕ} {y₀ : Site4D Nc} {c : Pt} {α₁ α₂ δ d e σ s : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(5) `fieldDiff_at_of_frames`.** THE DIFFERENCE OF THE FRAMED FIELDS AT A COARSE SITE of the
    window for two pairs of which no change of the frames of this site lowers their cost by more
    than `d`: it is paid by the differences of the plaquettes and by the gains of the means near the
    site, up to the closeness `s` times the energy, small parts of itself at the neighbours, and
    `d`. -/
theorem fieldDiff_at_of_frames (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hG : InGauge L r₁ r₂) (hc : c ∈ Win 4 (m - 4)) (hn : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s)
    (d0 : 0 ≤ d)
    (f₁ : ∀ r', (∀ y', y' ≠ pt y₀ c → ∀ z, r' (y', z) = r₁ (y', z)) →
      siteCost α₁ α₂ L U₁ r₁ V (pt y₀ c) ≤ siteCost α₁ α₂ L U₁ r' V (pt y₀ c) + d)
    (f₂ : ∀ r', (∀ y', y' ≠ pt y₀ c → ∀ z, r' (y', z) = r₂ (y', z)) →
      siteCost α₁ α₂ L U₂ r₂ V (pt y₀ c) ≤ siteCost α₁ α₂ L U₂ r' V (pt y₀ c) + d) :
    fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) ≤ 640 * nearSum 1 (blockGap L U₁ U₂) (pt y₀ c) +
      212336640 * (e * s ^ 2) + 3840 * (α₁ / α₂) ^ 2 *
        (72 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 46720000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c)))) +
            7464960 * (1 + α₁ / α₂) * (L : ℝ) ^ 4 * (d * ((L : ℝ) ^ 2 / α₂)) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have h1 := mem_win.mp hc 0
  have c1 : c ∈ Win 2 (m - 2) := win_mono (by norm_num) (by omega) hc
  have c2 : c ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) c1
  have one : ∀ μ, 1 ≤ c μ := fun μ ↦ le_trans (by norm_num) (mem_win.mp hc μ).1
  have e1 : ∀ ν, prev (pt y₀ c) ν = pt y₀ (dn c ν) := fun ν ↦ prev_pt y₀ one ν
  have c3 : ∀ ν, dn c ν ∈ Win 2 (m - 2) := fun ν ↦
    win_mono (by norm_num) (by omega) (dn_mem_win hc ν)
  have c5 : ∀ ν, dn c ν ∈ Win 2 (m - 1) := fun ν ↦ win_mono le_rfl (by omega) (c3 ν)
  have half : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
      Calm α₁ α₂ L m y₀ δ e σ U r V → ∀ ν,
        1 / 2 ≤ ‖stepMean L (blockWeight L) U r (pt y₀ c, ν)‖ ∧
          1 / 2 ≤ ‖stepMean L (blockWeight L) U r (prev (pt y₀ c) ν, ν)‖ := fun p ν ↦ by
    have h2 := (calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 p c2 ν).trans P.e2
    have h3 := (calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 p (c5 ν) ν).trans P.e2
    rw [e1]
    constructor
    · linarith only [h2]
    · linarith only [h3]
  have hτ : ∀ ν, linkNoise L U₁ r₁ V (pt y₀ c) ν ≤ e / α₁ ∧
      linkNoise L U₁ r₁ V (prev (pt y₀ c) ν) ν ≤ e / α₁ := fun ν ↦ by
    rw [e1]
    exact ⟨(parts_le P.a₁ P.a₂ hL (P.first.low c (win_mono (Nat.zero_le _) (by omega) hc))).2.1 ν,
      (parts_le P.a₁ P.a₂ hL (P.first.low _ (win_mono (Nat.zero_le _) (by omega) (c3 ν)))).2.1 ν⟩
  have h2 := fieldDiff_le P.a₁ P.a₂ hL P.grid h4 d0
    ((add_le_add (P.first.tame c c2) (P.second.tame c c2)).trans P.s2)
    f₁ f₂ (half P.first) (half P.second) hτ
  -- the gaps
  have h3 := gapDiff_framed_le (U₁ := U₁) (U₂ := U₂) hL P.grid h4 (T := 32 * s) fun z hz ↦
    frames_near hG hn hz hz
  rw [sum_nearSites_eq (blockGap L U₁ U₂)] at h3
  have h5 : ∑ a ∈ nearSites, blockPlaq L U₂ (pt (before (pt y₀ c)) a) ≤ 81 * e := by
    refine (sum_le_sum fun a ha ↦ (parts_le P.a₁ P.a₂ hL (calm_near P.second (by norm_num)
      (Nat.sub_le m 4) hc _ (within_near _ ha))).1).trans (le_of_eq ?_)
    rw [sum_const, card_nearSites, nsmul_eq_mul]
    norm_num
  have h6 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 8 * (32 * s) ^ 2)
  have h7 : 8 * (32 * s) ^ 2 * (81 * e) = 663552 * (e * s ^ 2) := by ring
  rw [h7] at h6
  -- the noises
  have τ0 : 0 ≤ e / α₁ := div_nonneg P.e0 P.a₁.le
  have j0 : (0 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := sq_nonneg _
  have D0 := fun y ↦ fieldDiff_nonneg L U₁ U₂ r₁ r₂ y
  have G0 := fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y
  have w0 : Within 1 (pt y₀ c) (pt y₀ c) := within_self 1 _
  have h8 : ∀ ν, noisePart L U₁ U₂ r₁ r₂ (e / α₁) (pt y₀ c) ν +
      noisePart L U₁ U₂ r₁ r₂ (e / α₁) (prev (pt y₀ c) ν) ν ≤
        18 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 11680000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c))) := fun ν ↦ by
    have w1 := within_shift (pt y₀ c) ν
    have w2 := within_prev (pt y₀ c) ν
    have h9 := (steps_at P c1 ν).2
    have h10 := (steps_at P (c3 ν) ν).2
    rw [← e1, shift_prev] at h10
    have h11 := noise_part_numbers τ0 (pairs_noise P) (linkGain_nonneg L U₁ U₂ r₁ r₂ (pt y₀ c) ν)
      ((linkGain_le_siteGain L U₁ U₂ r₁ r₂ _ ν).trans (le_nearSum G0 w0)) j0 (le_nearSum D0 w0)
        (le_nearSum D0 w1) h9
    have h12 := noise_part_numbers τ0 (pairs_noise P)
      (linkGain_nonneg L U₁ U₂ r₁ r₂ (prev (pt y₀ c) ν) ν)
      ((linkGain_le_siteGain L U₁ U₂ r₁ r₂ _ ν).trans (le_nearSum G0 w2)) j0 (le_nearSum D0 w2)
        (le_nearSum D0 w0) h10
    unfold noisePart
    linarith only [h11, h12]
  have h13 : ∑ ν, (noisePart L U₁ U₂ r₁ r₂ (e / α₁) (pt y₀ c) ν +
      noisePart L U₁ U₂ r₁ r₂ (e / α₁) (prev (pt y₀ c) ν) ν) ≤
        72 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 46720000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c))) := by
    refine (sum_le_sum fun ν _ ↦ h8 ν).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h14 := mul_le_mul_of_nonneg_left h13
    (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 3840 * (α₁ / α₂) ^ 2)
  linarith only [h2, h3, h6, h14]

end Framed
/-! ## Section 6. The framed fields over the window -/

section Cost

variable {Nf Nc : Fin 4 → ℕ} {L J m T : ℕ} {y₀ : Site4D Nc} {α₁ α₂ δ d e σ s s₁ κ : ℝ}
  {F : (Link4D Nf → SU2Group) → ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(6) `cost_over_le`.** WHAT THE FRAMED FIELDS COST OVER THE WINDOW. The differences of the
    framed fields of two clean pairs that cannot save more than `d` over an action, summed with the
    weight of the exchange. -/
theorem cost_over_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (d0 : 0 ≤ d)
    (h₁ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₁ r₁ V)
    (h₂ : CannotSaveOver F α₁ α₂ L y₀ m T s d U₂ r₂ V)
    (u₁ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U₁)
    (u₂ : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U₂) (b₀ : Pt) :
    winSum κ L m y₀ b₀ (fieldDiff L U₁ U₂ r₁ r₂) ≤
      640 * winSum κ L m y₀ b₀ (nearSum 1 (blockGap L U₁ U₂)) +
        212336640 * (e * winSum κ L m y₀ b₀ (closeSq J L U₁ U₂ r₁ r₂)) +
          3840 * (α₁ / α₂) ^ 2 *
            (72 * winSum κ L m y₀ b₀ (nearSum 1 (siteGain L U₁ U₂ r₁ r₂)) + 46720000 * (e / α₁ *
              (((J : ℝ) + 1) ^ 2 * winSum κ L m y₀ b₀ (nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂))))) +
                7464960 * (1 + α₁ / α₂) / α₂ * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d)) := by
  refine diff_le_of Q b₀ d0 fun c hc ↦ ?_
  have h0 := mem_win.mp hc 0
  have hm : ∀ μ, m + 1 < Nc μ := fun μ ↦ lt_of_lt_of_le (by omega) (Q.pairs.room μ)
  have c1 : c ∈ Win 4 (m - 4) := win_mono (by norm_num) (by omega) hc
  have c2 : c ∈ Win 2 (m - 1) := win_mono (by norm_num) (by omega) hc
  have h := fieldDiff_at_of_frames Q.pairs Q.gauge c1 (nearPair_close Q c1) d0
    (fun r' hr ↦ siteCost_le_of_cannotSaveOver hm h₁ u₁ c2 hr)
      fun r' hr ↦ siteCost_le_of_cannotSaveOver hm h₂ u₂ c2 hr
  rwa [Real.sq_sqrt (closeSq_nonneg J L U₁ U₂ r₁ r₂ _)] at h

end Cost

end

end Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
