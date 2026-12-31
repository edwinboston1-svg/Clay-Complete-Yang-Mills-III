/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D
/-!
# Two pairs that cannot save over the action of a level are one in one gauge

Namespace `Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D`.

## What it binds

One framed block step of side `L = 2 ^ J` over an action `F` of the fine SU(2) field
(`WindowAction`): gauge invariant, and falling when two clean fields exchange their parts
(`ExchangesParts`, set 1222uk) with the numbers `c₁`, `K₁`, `K₂`, `T₀`, the cell `l` and the error
`E`. Two pairs of a fine field and frames over one coarse field (`LowOver`), clean in the box of a
window, that cannot save more than `d` there, with energies at most `e` at its coarse sites.

## What it proves

1. `cannotSaveOver_turned`, `lowOver_turned`: A TURN OF THE FINE LATTICE keeps such pairs, for a
   gauge invariant action.
2. `overNumber`: THE NUMBER OF THE CLOSING INEQUALITY, a polynomial in the numbers of the action;
   `small_of_closing`: once the small number of the exchange is below a power of its inverse, the
   slope of the parts, the root of the energy and the crude closeness are small against `T₀`.
3. `apart_le_side`: two fields of a cube differ by at most `9 L` in the fourth powers, with no
   hypothesis.
4. `closeSq_over`, `near_over`: THE CLOSENESS AT A DEPTH `R` OF THE WINDOW by the wall, by `d` and
   by the error `E`.
5. `two_pairs_one_over`: TWO PAIRS THAT CANNOT SAVE OVER AN ACTION ARE ONE. One turn carries the
   second pair to the first, with frames and links of a cube within `s`, where `s ^ 2` is at most
   `10 ^ 7 A ^ 3 (J + 1) ^ 2 (m ^ 4 (L ^ 6 d + L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))) + E)`.

## The proof

The two pairs are put in one gauge by a mean over the shifted blocks (root 3014) and are calm there
(set 1222ul). They exchange a part of themselves that falls slowly away from one coarse place. Both
new pairs are allowed competitors, so the energy of the two new pairs is at least that of the old
ones up to `2 d`. The exchange over the action lowers the action by the weighted squares of the
differences of the plaquettes, the exchange of the rest lowers the noises, and set 1222un sums both.
This bounds the closeness by a small number times itself, the wall, `d` and `E`: the closing
inequality of set 1222ro. Where the wall is above `T₀ / 4` the claim is weaker than `s = 9 L`.

## The row

At a level above the first one the action of the fine field is known by its class: linear forms at
the unit field, second derivatives near it, and the exchange across clean layers. This module gives
the uniqueness of the least pair from these alone, so the pairs that carry the weight of a step lie
near one reference at every level.

## The constants at the values the hypotheses force

For a level in its class the numbers `1 / c₁`, `K₁`, `K₂`, `1 / T₀` and `l` are powers of `J + 1`
times absolute numbers, so `A` is one, and the condition `C A ^ 6 (J + 1) ^ 6 (e + d L ^ 2) ≤ 1`
asks the energy `e` below a power of `1 / (J + 1)` and `d` below such a power over `L ^ 2`. For `s`
below one, `d` is below `L ^ (-6)` over `m ^ 4` and `R` above a power of `J + 1`.

## The controls

`d = 0`, `E = 0` and a window that grows: the bound goes to zero and the pairs are one. The forged
claim says that any two fields of a cube differ by at most `4 L`.

## The field it works towards

The exchange of outsides at every level (roots 2982, 3002) and the chance of a rough place at the
next level, in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`loop_turned`; `cleanOn_turned`; `siteRest_turned`; `cannotSaveOver_turned`; `LowOver`;
`lowOver_turned`; `overNumber`; `payNumber_nonneg`; `overNumber_parts`; `small_of_closing`;
`trivial_numbers`; `quat_sub_le_two`; `apart_le_side`; `WindowAction`; `closeSq_over`; `near_over`;
`two_pairs_one_over`.

## The domain of the statements

Coarse tori in four dimensions with `m + 4` sites a side at least, fine tori of `L` times the side,
`L = 2 ^ J` with `J ≥ 1`, SU(2), every action with the properties of `WindowAction`, all
`α₁, α₂ > 0`, every coarse place at a depth of `7 + R` in the window.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom
  twoSided_quatHom pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.MovingMirror4D (IsLength loop)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
open Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (isLength_offOne)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D (siteRest
  siteEnergy_eq CannotSaveOver)
open Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
  (ExchangesParts)
open Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
open Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D

/-! ## Section 1. A pair over a gauge invariant action, after a turn of the fine lattice -/

section Turned

variable {Nf Nc : Fin 4 → ℕ} {L m T : ℕ} {α₁ α₂ δ e s : ℝ} {y₀ : Site4D Nc}
  {F : (Link4D Nf → SU2Group) → ℝ} {U : Link4D Nf → SU2Group}
  {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

/-- The product round a square after a turn. -/
theorem loop_turned (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group) (x : Site4D Nf)
    {μ ν : Fin 4} (h : μ ≠ ν) :
    loop (turnedField g U) x μ ν = g x * loop U x μ ν * (g x)⁻¹ := by
  change g x * U (x, μ) * (g (shiftSite4D x μ))⁻¹ *
      (g (shiftSite4D x μ) * U (shiftSite4D x μ, ν) * (g (shiftSite4D (shiftSite4D x μ) ν))⁻¹) *
      (g (shiftSite4D x ν) * U (shiftSite4D x ν, μ) *
        (g (shiftSite4D (shiftSite4D x ν) μ))⁻¹)⁻¹ *
      (g x * U (x, ν) * (g (shiftSite4D x ν))⁻¹)⁻¹ =
    g x * (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) * (g x)⁻¹
  rw [shiftSite4D_comm x h]
  group

/-- A turn keeps a field clean. -/
theorem cleanOn_turned {A : Set (Site4D Nf)} (h : CleanOn (offOne quatHom) s A U)
    (g : Site4D Nf → SU2Group) : CleanOn (offOne quatHom) s A (turnedField g U) := by
  intro x μ ν hμν h1 h2 h3 h4
  rw [loop_turned g U x hμν, (isLength_offOne twoSided_quatHom).conj]
  exact h x μ ν hμν h1 h2 h3 h4

variable [∀ μ, NeZero (Nf μ)]

/-- A turn keeps the rest of the energy of a coarse site. -/
theorem siteRest_turned (g : Site4D Nf → SU2Group) (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    siteRest α₁ α₂ L (turnedField g U) (turnedFrames g r) V y = siteRest α₁ α₂ L U r V y := by
  have h1 := siteEnergy_turned g α₁ α₂ L U r V y
  have h2 := siteEnergy_turned g 0 0 L U r V y
  have h3 : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      siteRest 0 0 L U r V y = 0 := fun U r ↦ by
    unfold siteRest
    rw [zero_mul, zero_mul, add_zero]
  rw [siteEnergy_eq, siteEnergy_eq] at h1 h2
  rw [h3, h3] at h2
  linarith only [h1, h2]

/-- **(1) `cannotSaveOver_turned`.** A pair that cannot save over a gauge invariant action cannot
    save over it after a turn of the fine lattice. -/
theorem cannotSaveOver_turned (hF : ∀ (g : Site4D Nf → SU2Group) U, F (gaugeTransform4D g U) = F U)
    (h : CannotSaveOver F α₁ α₂ L y₀ m T s δ U r V) (g : Site4D Nf → SU2Group) :
    CannotSaveOver F α₁ α₂ L y₀ m T s δ (turnedField g U) (turnedFrames g r) V := by
  have hg : ∀ (g : Site4D Nf → SU2Group) U, F (turnedField g U) = F U := fun g U ↦ hF g U
  intro U' r' hU hr hc
  obtain ⟨U'', hU''⟩ : ∃ U'', U'' = turnedField (fun z ↦ (g z)⁻¹) U' := ⟨_, rfl⟩
  obtain ⟨r'', hr''⟩ : ∃ r'', r'' = turnedFrames (fun z ↦ (g z)⁻¹) r' := ⟨_, rfl⟩
  have e1 : turnedField g U'' = U' := by
    rw [hU'']
    exact turnedField_inv' g U'
  have e2 : turnedFrames g r'' = r' := by
    rw [hr'']
    exact turnedFrames_inv' g r'
  have c1 : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) U'' := by
    rw [hU'']
    exact cleanOn_turned hc _
  have h1 := h U'' r'' (fun z μ hz ↦ by
      have h2 : U'' (z, μ) = turnedField (fun z ↦ (g z)⁻¹) (turnedField g U) (z, μ) := by
        rw [hU'']
        change (g z)⁻¹ * U' (z, μ) * ((g (shiftSite4D z μ))⁻¹)⁻¹ =
          (g z)⁻¹ * turnedField g U (z, μ) * ((g (shiftSite4D z μ))⁻¹)⁻¹
        rw [hU z μ hz]
      rw [h2, turnedField_inv]) (fun y hy z ↦ by
      have h2 : r'' (y, z) = turnedFrames (fun z ↦ (g z)⁻¹) (turnedFrames g r) (y, z) := by
        rw [hr'']
        change (g z)⁻¹ * r' (y, z) = (g z)⁻¹ * turnedFrames g r (y, z)
        rw [hr y hy z]
      rw [h2, turnedFrames_inv]) c1
  rw [hg, ← e1, ← e2, hg, sum_congr rfl fun c _ ↦ siteRest_turned g α₁ α₂ L U r V (pt y₀ c),
    sum_congr rfl fun c _ ↦ siteRest_turned g α₁ α₂ L U'' r'' V (pt y₀ c)]
  exact h1

/-- **(1) `LowOver`.** A PAIR THAT CANNOT SAVE OVER AN ACTION, clean on the box of the window, with
    small energies at its coarse sites. -/
structure LowOver (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m T : ℕ)
    (t d e : ℝ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) : Prop where
  save : CannotSaveOver F α₁ α₂ L y₀ m T t d U r V
  clean : CleanOn (offOne quatHom) t (placeBox (blockBase L y₀) 0 (T + 1)) U
  low : ∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ e

/-- A turn keeps such a pair. -/
theorem lowOver_turned {d : ℝ} (hF : ∀ (g : Site4D Nf → SU2Group) U, F (gaugeTransform4D g U) = F U)
    (h : LowOver F α₁ α₂ L y₀ m T s d e U r V) (g : Site4D Nf → SU2Group) :
    LowOver F α₁ α₂ L y₀ m T s d e (turnedField g U) (turnedFrames g r) V where
  save := cannotSaveOver_turned hF h.save g
  clean := cleanOn_turned h.clean g
  low c hc := (siteEnergy_turned g α₁ α₂ L U r V _).le.trans (h.low c hc)

end Turned

/-! ## Section 2. The numbers of the closing inequality over an action -/

section Numbers

variable {α₁ α₂ c₁ K₁ K₂ T₀ e κ s₁ : ℝ} {l : ℕ}

/-- **(2) `overNumber`.** The number of the closing inequality over an action. -/
def overNumber (α₁ α₂ c₁ K₁ K₂ T₀ : ℝ) (l : ℕ) : ℝ :=
  1000000000000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) + 7464960 * (1 + α₁ / α₂) / α₂ +
    (8 / c₁ + 2 / α₁) * payNumber α₁ α₂ c₁ K₁ K₂ T₀ l + 4 / T₀

theorem payNumber_nonneg (a₁ : 0 < α₁) (a₂ : 0 < α₂) (c1 : 0 < c₁) (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂) :
    0 ≤ payNumber α₁ α₂ c₁ K₁ K₂ T₀ l := by
  have h1 := mul_nonneg (by linarith only [K1, c1] : 0 ≤ 3 / 2 * K₁ + 12 * c₁)
    (blockNumber_nonneg l)
  have h2 := div_nonneg K2 (Real.sqrt_nonneg T₀)
  unfold payNumber
  linarith only [h1, h2, a₁, a₂, c1, K1]

/-- The parts of the number. -/
theorem overNumber_parts (a₁ : 0 < α₁) (a₂ : 0 < α₂) (c1 : 0 < c₁) (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂)
    (T0 : 0 < T₀) : 1000000000000 ≤ overNumber α₁ α₂ c₁ K₁ K₂ T₀ l ∧
      212544000 + 15137303328 * (3840 * (α₁ / α₂) ^ 2) + 7464960 * (1 + α₁ / α₂) / α₂ ≤
        overNumber α₁ α₂ c₁ K₁ K₂ T₀ l ∧
      (8 / c₁ + 2 / α₁) * payNumber α₁ α₂ c₁ K₁ K₂ T₀ l ≤ overNumber α₁ α₂ c₁ K₁ K₂ T₀ l ∧
      4 ≤ overNumber α₁ α₂ c₁ K₁ K₂ T₀ l * T₀ := by
  have a0 := div_nonneg a₁.le a₂.le
  have h1 : 0 ≤ 15137303328 * (3840 * (α₁ / α₂) ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h2 : 0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith only [a0])) a₂.le
  have h3 : 0 ≤ (8 / c₁ + 2 / α₁) * payNumber α₁ α₂ c₁ K₁ K₂ T₀ l :=
    mul_nonneg (add_nonneg (div_nonneg (by norm_num) c1.le) (div_nonneg (by norm_num) a₁.le))
      (payNumber_nonneg a₁ a₂ c1 K1 K2)
  have h4 : 0 ≤ 4 / T₀ := div_nonneg (by norm_num) T0.le
  have h5 : 4 / T₀ ≤ overNumber α₁ α₂ c₁ K₁ K₂ T₀ l := by
    unfold overNumber
    linarith only [h1, h2, h3]
  refine ⟨?_, ?_, ?_, (div_le_iff₀ T0).mp h5⟩
  · unfold overNumber
    linarith only [h1, h2, h3, h4]
  · unfold overNumber
    linarith only [h3, h4]
  · unfold overNumber
    linarith only [h1, h2, h4]

/-- **(2) `small_of_closing`.** Once the small number of the exchange is below a power of the
    inverse of the closing number, the slope of the parts, the root of the energy and the crude
    closeness are small against the number `T₀` of the action. -/
theorem small_of_closing {A j : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (A1 : 1 ≤ A) (j1 : 1 ≤ j)
    (T0 : 0 < T₀) (hA : 4 ≤ A * T₀) (e0 : 0 ≤ e) (k0 : 0 ≤ κ) (s0 : 0 ≤ s₁)
    (s1 : 500 * s₁ ≤ 1 / 2) (hs : 10 * (A ^ 3 * j * smallNumber α₁ α₂ e κ s₁) ≤ 1) :
    κ ≤ T₀ ∧ 9 * √e ≤ T₀ / 4 ∧ (500 * s₁) ^ 2 ≤ T₀ / 4 := by
  have r1 : √e ≤ √(partNumber α₁ α₂ * e) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 := (one_div_pos.mpr a₁).le
    have h2 := (one_div_pos.mpr a₂).le
    have h3 : 1 ≤ partNumber α₁ α₂ := by
      unfold partNumber
      linarith only [h1, h2]
    exact le_mul_of_one_le_left e0 h3
  have r0 := Real.sqrt_nonneg e
  have r2 := r0.trans r1
  obtain ⟨S, hS⟩ : ∃ S, S = smallNumber α₁ α₂ e κ s₁ := ⟨_, rfl⟩
  have e1 : S = √(partNumber α₁ α₂ * e) + κ + 500 * s₁ := hS
  have S0 : 0 ≤ S := by
    rw [e1]
    linarith only [r2, k0, s0]
  have h1 : A ≤ A ^ 3 * j :=
    (le_self_pow₀ A1 (by norm_num)).trans (le_mul_of_one_le_right
      (pow_nonneg (zero_le_one.trans A1) 3) j1)
  have h2 : 10 * (A * S) ≤ 1 := by
    rw [← hS] at hs
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 S0) (by norm_num)).trans hs
  have h3 := mul_le_mul_of_nonneg_right h2 T0.le
  have h4 := mul_le_mul_of_nonneg_right hA S0
  have h5 : 40 * S ≤ T₀ := by linarith only [h3, h4]
  have h6 := mul_le_mul_of_nonneg_left s1 (mul_nonneg (by norm_num) s0 : 0 ≤ 500 * s₁)
  refine ⟨by linarith only [h5, e1, r2, k0, s0], by linarith only [h5, e1, r0, r1, k0, s0], ?_⟩
  rw [sq]
  linarith only [h5, h6, e1, r2, k0, s0]

/-- The claim near the wall of a small window, in numbers. -/
theorem trivial_numbers {A j M L d E ξ : ℝ} (A1 : 1 ≤ A) (j1 : 1 ≤ j) (M1 : 1 ≤ M) (L1 : 1 ≤ L)
    (d0 : 0 ≤ d) (E0 : 0 ≤ E) (T0 : 0 < T₀) (hA : 4 ≤ A * T₀) (hξ : T₀ / 4 ≤ ξ) :
    (9 * L) ^ 2 ≤ 10000000 * (A ^ 3 * (j * (M * (L ^ 6 * d + L ^ 4 * ξ) + E))) := by
  have A0 := zero_le_one.trans A1
  have j0 := zero_le_one.trans j1
  have M0 := zero_le_one.trans M1
  have L0 := zero_le_one.trans L1
  have ξ0 : 0 ≤ ξ := (div_nonneg T0.le (by norm_num)).trans hξ
  have h1 : 1 ≤ A ^ 3 * ξ := by
    have h2 := mul_le_mul_of_nonneg_left hξ A0
    have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ A1 (by norm_num : 3 ≠ 0)) ξ0
    linarith only [h2, h3, hA]
  have h2 : L ^ 2 ≤ j * (M * L ^ 4) := by
    have h3 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
    have h4 : L ^ 4 ≤ M * L ^ 4 := le_mul_of_one_le_left (pow_nonneg L0 4) M1
    exact h3.trans (h4.trans (le_mul_of_one_le_left (mul_nonneg M0 (pow_nonneg L0 4)) j1))
  have h3 : L ^ 2 ≤ A ^ 3 * ξ * (j * (M * L ^ 4)) :=
    h2.trans (le_mul_of_one_le_left (mul_nonneg j0 (mul_nonneg M0 (pow_nonneg L0 4))) h1)
  have h4 : 0 ≤ A ^ 3 * (j * (M * (L ^ 6 * d))) := mul_nonneg (pow_nonneg A0 3)
    (mul_nonneg j0 (mul_nonneg M0 (mul_nonneg (pow_nonneg L0 6) d0)))
  have h5 : 0 ≤ A ^ 3 * (j * E) := mul_nonneg (pow_nonneg A0 3) (mul_nonneg j0 E0)
  have e1 : A ^ 3 * (j * (M * (L ^ 6 * d + L ^ 4 * ξ) + E)) =
      A ^ 3 * (j * (M * (L ^ 6 * d))) + A ^ 3 * ξ * (j * (M * L ^ 4)) + A ^ 3 * (j * E) := by ring
  rw [e1]
  linarith only [h3, h4, h5, sq_nonneg L]

end Numbers

/-! ## Section 3. Two fields of a cube, with no hypothesis -/

section Apart

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] in
theorem quat_sub_le_two (g h : SU2Group) : ‖quat g - quat h‖ ≤ 2 := by
  have h1 := norm_sub_le (quat g) (quat h)
  rw [norm_quat, norm_quat] at h1
  linarith only [h1]

/-- **(3) `apart_le_side`.** The fourth powers of the differences of any two fields over a cube. -/
theorem apart_le_side [∀ μ, NeZero (Nc μ)] (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) :
    ∑ l ∈ cubeLinks L y, ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ (9 * (L : ℝ)) ^ 4 := by
  have h1 : ∀ l ∈ (cubeLinks L y : Finset (Link4D Nf)),
      ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ 2 ^ 4 := fun l _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (quat_sub_le_two _ _) 4
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  have h2 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 4 * (3 * (L : ℝ)) ^ 4 := by
    exact_mod_cast card_cubeLinks_le_side hL hNf h4 y
  have h3 : 0 ≤ (L : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg L) 4
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by norm_num)).trans ?_
  rw [mul_pow, mul_pow]
  linarith only [h3]

end Apart

/-! ## Section 4. Two pairs over an action at one depth of the window -/

section Depth

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **(4) `WindowAction`.** AN ACTION OF THE FINE FIELD OVER THE WINDOWS OF ONE BLOCK STEP: a gauge
    invariant function `F` of the fields on the fine torus that falls when two fields, clean at `t`,
    exchange their parts in a box of the side `T`, for parts that move slowly over cells of side
    `l`; the window of `m` coarse sites a side fits into the box. -/
structure WindowAction (F : (Link4D Nf → SU2Group) → ℝ) (Nc : Fin 4 → ℕ) (J L m l T R' : ℕ)
    (c₁ K₁ K₂ T₀ t E : ℝ) : Prop where
  side : L = 2 ^ J
  step : 0 < J
  grid : ∀ μ, Nf μ = L * Nc μ
  room : ∀ μ, m + 4 ≤ Nc μ
  cell : 0 < l
  cells : 4 * l ≤ L
  margin : R' ≤ 4 * L
  inside : (m - 3) * L + R' ≤ T
  gain : 0 < c₁
  third : 0 ≤ K₁
  wall : 0 ≤ K₂
  size : 0 < T₀
  small : 16 * T₀ ≤ 1
  clean : 19 * T₀ ≤ t
  error : 0 ≤ E
  exchange : ExchangesParts F t T₀ c₁ K₁ K₂ E l R' T
  gauge : ∀ (g : Site4D Nf → SU2Group) U, F (gaugeTransform4D g U) = F U

variable [∀ μ, NeZero (Nc μ)] {J L m l T R R' : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {F : (Link4D Nf → SU2Group) → ℝ}
  {α₁ α₂ δ e σ κ s₁ T₀ c₁ K₁ K₂ E t d A : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

/-- **(4) `closeSq_over`.** THE CLOSENESS OF TWO PAIRS THAT CANNOT SAVE OVER AN ACTION at one coarse
    site, deep in the window, by the wall, by what they can save and by the error of the exchange
    over the action. -/
theorem closeSq_over (W : WindowAction F Nc J L m l T R' c₁ K₁ K₂ T₀ t E)
    (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (p₁ : LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V) (p₂ : LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V)
    (d0 : 0 ≤ d) (hA : A = overNumber α₁ α₂ c₁ K₁ K₂ T₀ l)
    (hs : 10 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hR : decay κ L ^ (L * R) ≤ T₀ / 4) :
    closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c₀) ≤ 40 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 *
      ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 * decay κ L ^ (L * R)) + E)) := by
  have P := Q.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  obtain ⟨A1, A2, A3, A4⟩ := overNumber_parts (l := l) P.a₁ P.a₂ W.gain W.third W.wall W.size
  rw [← hA] at A1 A2 A3 A4
  have A5 : 1 ≤ A := le_trans (by norm_num) A1
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have j1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hJ])
  obtain ⟨g1, g2, g3⟩ := small_of_closing P.a₁ P.a₂ A5 j1 W.size A4 P.e0 Q.k0.le Q.s0 Q.s1 hs
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have m1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact pow_nonneg (decay_facts Q.k0 k2 hL).1.le _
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
  have d1 : d ≤ (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) :=
    (le_mul_of_one_le_left d0 (one_le_pow₀ L1)).trans
      (le_mul_of_one_le_left (mul_nonneg (pow_nonneg L0 6) d0) m1)
  have ρ1 : (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) + d + E ≤ ρ := by
    rw [← hξ]
    linarith only [e1, d1]
  have ρ2 : (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d) ≤ ρ := by linarith only [e1, x2, E0]
  have ρ4 : (m : ℝ) ^ 4 * decay κ L ^ (L * R) ≤ ρ := by
    have h1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ξ0 (one_le_pow₀ (n := 4) L1)) m0
    rw [← hξ]
    linarith only [h1, e1, x1, E0]
  have k0 : 0 ≤ 7464960 * (1 + α₁ / α₂) / α₂ := div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg zero_le_one (div_nonneg P.a₁.le P.a₂.le))) P.a₂.le
  -- the two inputs of the closing inequality
  have paid := window_pays Q hc₀ W.cell W.cells W.size W.small g1 g2 g3 hR W.exchange W.margin
    W.inside W.clean W.gain W.third W.wall E0 d0 p₁.save p₂.save p₁.clean p₂.clean ρ1
  have cost := cost_over_le Q d0 p₁.save p₂.save p₁.clean p₂.clean fun i ↦ L * c₀ i
  have S0 : 0 ≤ smallNumber α₁ α₂ e κ s₁ *
      winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) :=
    mul_nonneg (smallNumber_nonneg Q.k0.le Q.s0)
      (winSum_nonneg Q.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y)
  have h1 := closeSq_sum_le_of Q hc₀ A1 ρ0 ρ4 k0 A2
    (paid.trans (mul_le_mul_of_nonneg_right A3 (add_nonneg S0 ρ0)))
      (cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ρ2 k0))) hs
  have h2 := closeSq_centre_of Q hc₀ h1
  rw [← hξ, ← hρ]
  linarith only [h2]

/-- **(4) `near_over`.** TWO PAIRS THAT CANNOT SAVE OVER AN ACTION, ready for the exchange, at the
    distance `R` from the wall of the window. -/
theorem near_over (W : WindowAction F Nc J L m l T R' c₁ K₁ K₂ T₀ t E)
    (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (p₁ : LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V) (p₂ : LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V)
    (d0 : 0 ≤ d) (hA : A = overNumber α₁ α₂ c₁ K₁ K₂ T₀ l)
    (hκ : κ = 1 / (30 * (A ^ 3 * ((J : ℝ) + 1) ^ 2)))
    (hs : 10 * (A ^ 3 * ((J : ℝ) + 1) ^ 2 * smallNumber α₁ α₂ e κ s₁) ≤ 1)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) : ∃ s : ℝ, 0 ≤ s ∧
      s ^ 2 ≤ 10000000 * (A ^ 3 * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d +
        (L : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E))) ∧
      (∀ y' z, NearBlock L (pt y₀ c₀) z → NearBlock L y' z →
        ‖quat (r₁ (y', z)) - quat (r₂ (y', z))‖ ≤ s) ∧
      ∑ l ∈ cubeLinks L (pt y₀ c₀), ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4 ≤ s ^ 4 := by
  have P := Q.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  obtain ⟨A1, -, -, A4⟩ := overNumber_parts (l := l) P.a₁ P.a₂ W.gain W.third W.wall W.size
  rw [← hA] at A1 A4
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
  have h2 := decay_pow_le Q.k0 k2 hL (mul_pos (mul_pos (by norm_num) b0) j0)
    (wall_slope b0 j0 hκ (le_refl (960 * A ^ 3))) R
  by_cases hR : decay κ L ^ (L * R) ≤ T₀ / 4
  · have hc : c₀ ∈ Win 4 (m - 4) := win_mono (by omega) (by omega) hc₀
    obtain ⟨s, s0, h3, hf, hl⟩ := near_of_close Q hc (closeSq_over W Q p₁ p₂ d0 hA hs hc₀ hR)
    refine ⟨s, s0, h3.trans ?_, hf, hl⟩
    have h5 : (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 * decay κ L ^ (L * R)) + E ≤
        (m : ℝ) ^ 4 * ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 *
          Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2
        (pow_nonneg (Nat.cast_nonneg L) 4))) (zero_le_one.trans m1)) le_rfl
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 j0.le) b0.le
    linarith only [h6]
  · have hR' : T₀ / 4 ≤ Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2))) :=
      (not_le.mp hR).le.trans h2
    refine ⟨9 * (L : ℝ), mul_nonneg (by norm_num) (zero_le_one.trans L1),
      trivial_numbers A5 j1 m1 L1 d0 W.error W.size A4 hR', fun y' z _ _ ↦ ?_,
        apart_le_side hL P.grid (pairs_four P) U₁ U₂ _⟩
    exact (quat_sub_le_two _ _).trans (by linarith only [L1])

end Depth

/-! ## Section 5. The theorem -/

section Statement

/-- **(5) `two_pairs_one_over`.** TWO PAIRS THAT CANNOT SAVE OVER AN ACTION ARE ONE. There is a
    number `C` for `α₁` and `α₂` alone. Let `F` be an action over the windows of a block step of the
    side `L = 2 ^ J`, with the number `A` of its closing inequality. Let two pairs of a fine field
    and frames lie over one coarse field, clean in the box of a window of `m` coarse sites a side,
    neither able to save more than `d` there over `F`, with energies at most `e` at the coarse
    sites, and `C A ^ 6 (J + 1) ^ 6 (e + d L ^ 2) ≤ 1`. Then one turn `g` of the fine lattice
    carries the second pair to the first: at every coarse site at a distance `R` from the wall of
    the window the frames differ by at most `s`, and the links of the cube by at most `s` in the
    fourth powers, where `s ^ 2` is at most `10 ^ 7 A ^ 3 (J + 1) ^ 2` times
    `m ^ 4 (L ^ 6 d + L ^ 4 exp (- R / (960 A ^ 3 (J + 1) ^ 2))) + E`. -/
theorem two_pairs_one_over {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (J L m l T R' : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (F : (Link4D Nf → SU2Group) → ℝ) (c₁ K₁ K₂ T₀ t E : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
      (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
      (d e A : ℝ), WindowAction F Nc J L m l T R' c₁ K₁ K₂ T₀ t E → 0 ≤ d → 0 ≤ e →
        A = overNumber α₁ α₂ c₁ K₁ K₂ T₀ l →
          C * (A ^ 6 * (((J : ℝ) + 1) ^ 6 * (e + d * (L : ℝ) ^ 2))) ≤ 1 →
            LowOver F α₁ α₂ L y₀ m T t d e U₁ r₁ V → LowOver F α₁ α₂ L y₀ m T t d e U₂ r₂ V →
              ∃ g : Site4D Nf → SU2Group, ∀ (R : ℕ) (c₀ : Pt),
                c₀ ∈ Win (7 + R) (m - 7 - R) → ∃ s : ℝ, 0 ≤ s ∧
                  s ^ 2 ≤ 10000000 * (A ^ 3 * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 *
                    ((L : ℝ) ^ 6 * d + (L : ℝ) ^ 4 *
                      Real.exp (-((R : ℝ) / (960 * A ^ 3 * ((J : ℝ) + 1) ^ 2)))) + E))) ∧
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
  have s0 : 0 ≤ 625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr) := by linarith only [sl0, Cr0]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 32400000000 + 1024 * slipNumber α₁ α₂ + 36864 * Cr +
      20995200000000000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) +
        900 * partNumber α₁ α₂ +
          225000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) := ⟨_, rfl⟩
  have c1 : 32400000000 ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c2 : 1024 * slipNumber α₁ α₂ ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c3 : 36864 * Cr ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c4 : 20995200000000000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) ≤ C := by
    linarith only [hC, sl0, Cr0, s0, N0]
  have c5 : 900 * partNumber α₁ α₂ ≤ C := by linarith only [hC, sl0, Cr0, s0, N0]
  have c6 : 225000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) ≤ C := by
    linarith only [hC, sl0, Cr0, s0, N0]
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c1
  refine ⟨C, C0, ?_⟩
  intro J L m l T R' Nf Nc _ _ F c₁ K₁ K₂ T₀ t E U₁ U₂ r₁ r₂ V y₀ d e A W d0 e0 hA hX p₁ p₂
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
  obtain ⟨A1, -, -, -⟩ := overNumber_parts (l := l) a₁ a₂ W.gain W.third W.wall W.size
  rw [← hA] at A1
  have A5 : 1 ≤ A := le_trans (by norm_num) A1
  obtain ⟨X, hXe⟩ : ∃ X, X = ((J : ℝ) + 1) ^ 6 * (e + d * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hXe]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans t1) 6) (e0.trans hx)
  rw [← hXe] at hX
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
  have n7 : 225000000 * (A ^ 3) ^ 2 *
      (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) * X ≤ 1 := by
    have h1 := part_of_one X6 c6 hX
    have h2 : 225000000 * (A ^ 3) ^ 2 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) * X =
        225000000 * (625 * (2048 * slipNumber α₁ α₂ + 17280000 * Cr)) * (A ^ 6 * X) := by ring
    rwa [h2]
  have n1 := part_of_one X0 c1 hX1
  have n4 := part_of_one X0 c4 hX1
  rw [hXe] at n1 n4 n6 n7
  obtain ⟨κ, s, hκ, Q, hs⟩ := ready_of_small A5 Cr0.le hx
    ⟨a₁, a₂, W.side, W.grid, W.room, mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) e0, e0, m1, m2,
      m3, m4, q₁, q₂⟩ hL2 hG n1 n4 n6 n7
  exact ⟨g, fun R c₀ hc₀ ↦ near_over W Q p₁ p₂' d0 hA hκ hs hc₀⟩

end Statement

end

end Aperanton.TwoPairsThatCannotSaveOverTheActionOfALevelAreOneInOneGauge4D
