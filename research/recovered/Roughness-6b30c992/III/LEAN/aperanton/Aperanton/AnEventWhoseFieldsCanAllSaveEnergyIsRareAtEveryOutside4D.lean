/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HealingAtEveryOutsideFromACleaningOnABallWhoseRadiusTheFieldChooses4D
import Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
import Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
/-!
# An event whose fields can all save energy is rare at every outside

Namespace `Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D`.

## What it binds

`stepSetCondExpectW` (the mean over a set of links, the other links held, under the weight of a
block step times a fine weight; here the sharpness of the step is zero, so it is the conditional
mean under the fine weight alone) and its tower law `stepSetCondExpectW_tower`;
`stepSetCondExpectW_le_of_cleaning` (root 2761), the chance of an event from a map that cleans its
fields; `wilsonBoltzmann4D`, `plaquetteHolonomy4D`, `probHaar`; the four links of a plaquette and
their count (`card_filter_mem_plaqLinks_le`). The group is any compact group, `s` any continuous
function of a plaquette, and the torus has any sides.

## What it proves

1. `exists_level_of_growth`: A LAW OF GROWTH THAT A BOUNDED SEQUENCE BREAKS. For all numbers `C`,
   `K`, `B`, `η` there is one length `n` such that every sequence with `η ≤ a 0` and
   `a i ≤ K B ^ i` up to `n` breaks, at some step below `n`, one of the two bounds `a i ≤ C D`,
   `(a i) ^ 5 ≤ C ^ 5 D ^ 4`, `D` the gap to the next term.
2. `setMean_le_of_saving`: AN EVENT WHOSE FIELDS CAN ALL SAVE IS RARE. The links off a set `S` are
   held. If every field of the event can be changed on `S` so that `A` falls by `δ`, its mean under
   `exp (- β A)` times a factor that moves by at most `exp b` is at most
   `exp (b - β δ / 2) / m ^ #S`, `m` the mass of a neighbourhood of the unit that moves `A` by at
   most `δ / 2`. `setMean_le_of_inner`: a bound over a set of links at every outside is a bound over
   every larger set.
3. `exists_const_of_saving`: ONE CONSTANT FOR EVERY TORUS, EVERY COUPLING AND EVERY OUTSIDE, for the
   weight of Wilson with any continuous function `s` of the plaquette and any number of free links.
4. `fieldPlaq`, `boxSum`, `InnerOf`, `under`, `above`, `down`, `sum_down_sub`: a change of a field
   inside a box of `ℤ⁴` carried to a torus whose sides are above the side of the box: the change of
   the sum over all plaquettes of the torus is the change of the sum over the box.
5. `CanSave s E δ R`: every field on `ℤ⁴` whose plaquette at the origin lies in `E` can be changed
   inside a box of half side at most `R` so that the sum of `s` over the box rises by `δ`.
   `exists_chance_le_of_canSave`: FROM THIS PROPERTY OF THE FIELDS ON `ℤ⁴` THE CHANCE AT EVERY
   OUTSIDE. There is `C` such that on every torus with sides above `2 R`, for every plaquette, every
   set of free links that holds the ball of radius `R` round it, every value of the other links,
   every coupling `β ≥ 0` and every factor that moves by at most `exp b` over the ball, the
   plaquette lies in `E` with a chance of at most `C exp (b - β δ / 2)`.

## The proof

The cleaning map of root 2761 is taken constant: every field of the event goes to one field of least
`A` with the same outside. All fields of the event lie `δ` above it, the fields near it `δ / 2`
below them, and the mass of these fields is at least `m ^ #S`.

## The row

Root 2761 bounds the chance of an event from a map that cleans its fields, with the volume that the
map loses; root 2860 supplies such a map for a coarse field near the unit. Here the outside is any
field, the coarse field is absent, and the only property asked is one of single fields on `ℤ⁴`.

## The constants at the values the hypotheses force

For SU(2) with `s = Re tr` a plaquette moves by at most `8 t` when its links are moved by `t`, so
`m` is the mass of a ball of the radius `δ / (96 n)`, `n = 4 (2 R) ^ 4` the number of free links,
and `C = m ^ (-n)`. AGAINST THE QUANTITY IT STANDS BESIDE (`qm_const.cjs` in the working folder): at
`R = 1`, `δ = 1` the bound falls below one from `β = 7.6 · 10 ^ 3`, at `R = 8` from
`β = 5.7 · 10 ^ 7`. `C` is fixed before the torus, before `β` and before the outside.

## The controls

`E` empty: the property holds and the chance is zero. `s` constant: every field has the same sum,
the property fails for every nonempty `E`, and the chance of `E` is its mass at every `β`. A group
with loops that no contraction removes, such as SO(3): an outside can force a line of rough
plaquettes through the centre of every ball, the chance there stays positive at large `β`, and the
property fails.

## The field it works towards

The chance of a rough plaquette at every outside at the finest level of a ladder of block steps, the
first step of the recursion in the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`
(section 8), for the orders of the annulus means (root 2371) in the second hypothesis of root 2908,
the end theorem of SU(2).

## The names it supplies

`exists_level_of_growth`; `exists_least_held`; `setMean_le_of_saving`; `setMean_le_of_inner`;
`exists_nhds_fourLinks`; `card_plaquettes_reading_le`; `abs_sum_plaquettes_sub_le`;
`exists_const_of_saving`; `fieldPlaq`; `InnerOf`; `boxSum`; `innerOf_bounds`; `innerOf_mono`;
`innerOf_bounds_step`; `fieldPlaq_eq_of_out`; `under`; `above`; `down`; `fieldOver`; `BallLink`;
`under_zero`; `under_add_single`; `ballLink_mono`; `under_above`; `above_mem`; `above_under`;
`down_fieldOver`; `down_off`; `down_shift`; `plaquette_down`; `fieldPlaq_fieldOver`; `sum_down_sub`;
`card_ballLink_le`; `CanSave`; `canSave_torus`; `exists_chance_le_of_canSave`.

## The domain of the statements

Every compact group with its Haar probability, every continuous function of a plaquette, every torus
of four dimensions with sides above `2 R`, every `β ≥ 0`. `CanSave` is a property of the fields on
`ℤ⁴` that a user of the last statement supplies; for SU(2) and rough plaquettes the module
`ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D` proves it.
-/

set_option autoImplicit false

namespace Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D (stapledBlockKer stapledBlockKer_pos)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_tower stepSetCondExpectW_mono stepSetCondExpectW_const
  abs_stepSetCondExpectW_le measurable_stepSetCondExpectW)
open Aperanton.CleaningOnABallTheFieldChooses4D (stepSetCondExpectW_le_of_cleaning)
open Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D
  renaming plaqLinks → plaqEdges, mem_plaqLinks → mem_plaqEdges
open Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
  (card_filter_mem_plaqLinks_le)

/-! ## Section 1. A sequence that grows as fast as its gaps ask -/

section Growth

/-- **(1) `exists_level_of_growth`.** For all numbers `C, K, B, η` there is one length `n` such that
    no sequence that starts at `η` or above and stays below `K B ^ i` up to `n` can have
    `a i ≤ C D` and `(a i) ^ 5 ≤ C ^ 5 D ^ 4` at every step below `n`, `D` the gap to the next
    term. The first bound makes the sequence grow by a fixed factor, the second one, as soon as the
    sequence is large, by any factor. -/
theorem exists_level_of_growth {C K B η : ℝ} (hC : 0 < C) (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ n : ℕ, ∀ a : ℕ → ℝ, η ≤ a 0 → (∀ i ≤ n, a i ≤ K * B ^ i) →
      ∃ i < n, ¬ (a i ≤ C * (a (i + 1) - a i) ∧
        a i ^ 5 ≤ C ^ 5 * (a (i + 1) - a i) ^ 4) := by
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hCi : 0 < 1 / C := one_div_pos.mpr hC
  have hq : 1 < 1 + 1 / C := by linarith
  obtain ⟨i₀, hi₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop
    ((2 * B) ^ 4 * C ^ 5 / η)).exists
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop (K * B ^ i₀ / η)).exists
  refine ⟨i₀ + j, fun a ha0 haK ↦ by_contra fun hno ↦ ?_⟩
  have hall : ∀ i < i₀ + j, a i ≤ C * (a (i + 1) - a i) ∧
      a i ^ 5 ≤ C ^ 5 * (a (i + 1) - a i) ^ 4 := fun i hi ↦ by_contra fun h ↦ hno ⟨i, hi, h⟩
  have g1 : ∀ i, i ≤ i₀ + j → (1 + 1 / C) ^ i * η ≤ a i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact ha0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (hall i (by omega)).1
      have h3 : a i * (1 / C) ≤ a (i + 1) - a i := by
        rw [mul_one_div, div_le_iff₀ hC, mul_comm]
        exact h2
      calc (1 + 1 / C) ^ (i + 1) * η = (1 + 1 / C) * ((1 + 1 / C) ^ i * η) := by ring
        _ ≤ (1 + 1 / C) * a i := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = a i + a i * (1 / C) := by ring
        _ ≤ a (i + 1) := by linarith
  have g2 : ∀ i, i₀ ≤ i → i < i₀ + j → 2 * B * a i ≤ a (i + 1) := by
    intro i hi hi'
    have h1 : (2 * B) ^ 4 * C ^ 5 ≤ a i := by
      have h2 : (2 * B) ^ 4 * C ^ 5 ≤ (1 + 1 / C) ^ i₀ * η := (div_le_iff₀ hη).mp hi₀
      exact h2.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hi) hη.le).trans
        (g1 i hi'.le))
    have hpos : 0 < a i := lt_of_lt_of_le (by positivity) h1
    obtain ⟨h2, h3⟩ := hall i hi'
    have hD : 0 ≤ a (i + 1) - a i := by
      by_contra h
      have h4 := mul_neg_of_pos_of_neg hC (not_le.mp h)
      linarith
    have h4 : (2 * B * a i) ^ 4 ≤ (a (i + 1) - a i) ^ 4 := by
      have h5 : (2 * B) ^ 4 * C ^ 5 * a i ^ 4 ≤ a i * a i ^ 4 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h6 : C ^ 5 * (2 * B * a i) ^ 4 ≤ C ^ 5 * (a (i + 1) - a i) ^ 4 := by
        calc C ^ 5 * (2 * B * a i) ^ 4 = (2 * B) ^ 4 * C ^ 5 * a i ^ 4 := by ring
          _ ≤ a i * a i ^ 4 := h5
          _ = a i ^ 5 := by ring
          _ ≤ C ^ 5 * (a (i + 1) - a i) ^ 4 := h3
      exact le_of_mul_le_mul_left h6 (by positivity)
    have h7 := (pow_le_pow_iff_left₀ (by positivity) hD four_ne_zero).mp h4
    linarith
  have g3 : ∀ k, k ≤ j → (2 * B) ^ k * η ≤ a (i₀ + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := g1 i₀ (by omega)
      have h2 : (1 : ℝ) ≤ (1 + 1 / C) ^ i₀ := one_le_pow₀ hq.le
      have h3 : 1 * η ≤ (1 + 1 / C) ^ i₀ * η := mul_le_mul_of_nonneg_right h2 hη.le
      rw [pow_zero, Nat.add_zero]
      exact h3.trans h1
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := g2 (i₀ + k) (by omega) (by omega)
      calc (2 * B) ^ (k + 1) * η = 2 * B * ((2 * B) ^ k * η) := by ring
        _ ≤ 2 * B * a (i₀ + k) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ a (i₀ + (k + 1)) := h2
  have h1 := (g3 j le_rfl).trans (haK (i₀ + j) le_rfl)
  have h2 : K * B ^ i₀ < 2 ^ j * η := (div_lt_iff₀ hη).mp hj
  have h3 : (2 : ℝ) ^ j * η * B ^ j ≤ K * B ^ i₀ * B ^ j := by
    calc (2 : ℝ) ^ j * η * B ^ j = (2 * B) ^ j * η := by
          rw [mul_pow]
          ring
      _ ≤ K * B ^ (i₀ + j) := h1
      _ = K * B ^ i₀ * B ^ j := by
          rw [pow_add]
          ring
  exact absurd (le_of_mul_le_mul_right h3 (pow_pos hB0 j)) (not_le.mpr h2)

end Growth

/-! ## Section 2. The mean of an event whose fields can all save, the outside held -/

section Mean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ μ, NeZero (Nf μ)] in
/-- A continuous function has a least value over the fields with given links off a set. -/
theorem exists_least_held (S : Link4D Nf → Prop) {A : (Link4D Nf → G) → ℝ} (hA : Continuous A)
    (U : Link4D Nf → G) : ∃ Y : Link4D Nf → G, (∀ e, ¬ S e → Y e = U e) ∧
      ∀ Z : Link4D Nf → G, (∀ e, ¬ S e → Z e = U e) → A Y ≤ A Z := by
  have hc : IsClosed {Z : Link4D Nf → G | ∀ e, ¬ S e → Z e = U e} := by
    have h : {Z : Link4D Nf → G | ∀ e, ¬ S e → Z e = U e} =
        ⋂ e, ⋂ (_ : ¬ S e), {Z : Link4D Nf → G | Z e = U e} := by
      ext Z
      simp
    rw [h]
    exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply e) continuous_const
  obtain ⟨Y, hY, hmin⟩ := hc.isCompact.exists_isMinOn ⟨U, fun _ _ ↦ rfl⟩ hA.continuousOn
  exact ⟨Y, hY, fun Z hZ ↦ hmin hZ⟩

/-- **(2) `setMean_le_of_saving`.** AN EVENT WHOSE FIELDS CAN ALL SAVE IS RARE AT EVERY OUTSIDE.
    The density of the links of `S`, the others held at `U`, is `exp (- β A)` times a factor that
    moves by at most `exp b` over the fields with this outside. If every field of the event can
    be changed on `S` so that `A` falls by `δ`, and `A` rises by at most `δ / 2` when every link
    of `S` is moved by an element of a set of the mass `m`, then the mean of the event is at most
    `exp (b - β δ / 2) / m ^ #S`: all fields of the event lie `δ` above the least value of `A`
    over the fields with this outside, and the fields near a field of least value `δ / 2` below
    them. -/
theorem setMean_le_of_saving {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {A h : (Link4D Nf → G) → ℝ} (hA : Continuous A) (hh : Continuous h) (hpos : ∀ U, 0 < h U)
    (S : Link4D Nf → Prop) [DecidablePred S] {f : (Link4D Nf → G) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ U', 0 ≤ f U') (hf1 : ∀ U', f U' ≤ 1) {β δ b : ℝ} (hβ : 0 ≤ β)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hb : ∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
      stapledBlockKer G s a U₁ Vc * h U₁ ≤
        Real.exp b * (stapledBlockKer G s a U₂ Vc * h U₂))
    {M : Set G} (hM : MeasurableSet M) {m : ℝ} (hm : 0 < m) (hMm : m ≤ (probHaar G).real M)
    (hmod : ∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
      (∀ e, S e → (U₁ e)⁻¹ * U₂ e ∈ M) → A U₂ ≤ A U₁ + δ / 2)
    (hsave : ∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
      ∃ Y : Link4D Nf → G, (∀ e, ¬ S e → Y e = U e) ∧ A Y + δ ≤ A U') :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a
      (fun U' ↦ Real.exp (-(β * A U')) * h U') S f Vc U ≤
        Real.exp (b - β * (δ / 2)) / m ^ (Finset.univ.filter S).card := by
  classical
  obtain ⟨Y, hY, hmin⟩ := exists_least_held S hA U
  have hW : Continuous fun U' : Link4D Nf → G ↦ Real.exp (-(β * A U')) * h U' :=
    (Real.continuous_exp.comp (continuous_const.mul hA).neg).mul hh
  have key := stepSetCondExpectW_le_of_cleaning (Nc := Nc) (J := Unit) hs a hW
    (fun U' ↦ mul_pos (Real.exp_pos _) (hpos U')) S hfm hf0 hf1 {()}
    (fun _ ↦ Finset.univ.filter S) (fun _ ↦ Real.exp (b - β * (δ / 2)))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ e he ↦ (Finset.mem_filter.mp he).2)
    (N := fun e ↦ (fun g ↦ (Y e)⁻¹ * g) ⁻¹' M) (fun e ↦ measurable_const_mul _ hM) hm
    (fun e ↦ ?_) Vc U ?_
  · rw [Finset.sum_singleton] at key
    exact key
  · rw [measureReal_def, measure_preimage_mul, ← measureReal_def]
    exact hMm
  · intro U' hU' hf
    refine ⟨(), Finset.mem_singleton_self _, fun Z hZoff hZon ↦ ?_⟩
    have hZ : ∀ e, ¬ S e → Z e = U e := fun e he ↦
      (hZoff e fun hc ↦ he (Finset.mem_filter.mp hc).2).trans (hU' e he)
    obtain ⟨X, hX, hsv⟩ := hsave U' hU' hf
    have h1 : A Z ≤ A Y + δ / 2 := hmod Y Z hY hZ fun e he ↦
      hZon e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
    have h2 : A Y ≤ A X := hmin X hX
    have h3 : A Z + δ / 2 ≤ A U' := by linarith
    have h4 := hb U' Z hU' hZ
    have h5 : Real.exp (-(β * A U')) ≤ Real.exp (-(β * (δ / 2))) * Real.exp (-(β * A Z)) := by
      rw [← Real.exp_add]
      have h6 := mul_le_mul_of_nonneg_left h3 hβ
      exact Real.exp_le_exp.mpr (by linarith)
    calc stapledBlockKer G s a U' Vc * (Real.exp (-(β * A U')) * h U') =
          Real.exp (-(β * A U')) * (stapledBlockKer G s a U' Vc * h U') := by ring
      _ ≤ Real.exp (-(β * (δ / 2))) * Real.exp (-(β * A Z)) *
          (Real.exp b * (stapledBlockKer G s a Z Vc * h Z)) :=
          mul_le_mul h5 h4 (mul_pos (stapledBlockKer_pos G hs a U' Vc) (hpos U')).le
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      _ = Real.exp (b - β * (δ / 2)) *
          (stapledBlockKer G s a Z Vc * (Real.exp (-(β * A Z)) * h Z)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring

/-- **(3) `setMean_le_of_inner`.** A bound of the mean over a set of links at every outside is a
    bound of the mean over every larger set at every outside. -/
theorem setMean_le_of_inner {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T] (hST : ∀ e, S e → T e)
    {f : (Link4D Nf → G) → ℝ} (hfm : Measurable f) {B : ℝ} (hfB : ∀ U, |f U| ≤ B) {c : ℝ}
    (Vc : Link4D Nc → G)
    (hc : ∀ U, stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 W S f Vc U ≤ c)
    (U : Link4D Nf → G) :
    stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 W T f Vc U ≤ c := by
  have h0 : Continuous fun _ : G ↦ (0 : ℝ) := continuous_const
  rw [← stepSetCondExpectW_tower G h0 0 hW hWpos S T hST hfm hfB Vc U]
  refine (stepSetCondExpectW_mono G h0 0 hW hWpos T
    (measurable_stepSetCondExpectW G h0 0 hW S hfm Vc) measurable_const
    (fun U' ↦ abs_stepSetCondExpectW_le G h0 0 hW hWpos S hfm hfB Vc U')
    (fun _ ↦ le_rfl) hc Vc U).trans (le_of_eq ?_)
  exact stepSetCondExpectW_const G h0 0 hW hWpos T c Vc U

end Mean

/-! ## Section 3. The sum over the plaquettes, and a constant free of the torus and the coupling -/

section Plaquettes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A neighbourhood of the unit such that four links moved inside it change a continuous function
    of their plaquette by at most `ε`, wherever they are. -/
theorem exists_nhds_fourLinks {s : G → ℝ} (hs : Continuous s) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Set G, IsOpen M ∧ (1 : G) ∈ M ∧ ∀ a b c d a' b' c' d' : G,
      a⁻¹ * a' ∈ M → b⁻¹ * b' ∈ M → c⁻¹ * c' ∈ M → d⁻¹ * d' ∈ M →
        |s (a' * b' * c'⁻¹ * d'⁻¹) - s (a * b * c⁻¹ * d⁻¹)| ≤ ε := by
  have hΦ : Continuous fun p : (G × G × G × G) × (G × G × G × G) ↦
      s (p.2.1 * p.1.1 * (p.2.2.1 * p.1.2.1) * (p.2.2.2.1 * p.1.2.2.1)⁻¹ *
        (p.2.2.2.2 * p.1.2.2.2)⁻¹) - s (p.2.1 * p.2.2.1 * p.2.2.2.1⁻¹ * p.2.2.2.2⁻¹) := by
    fun_prop
  have h1 : ∀ᶠ n : G × G × G × G in 𝓝 (1, 1, 1, 1), ∀ x ∈ (Set.univ : Set (G × G × G × G)),
      |s (x.1 * n.1 * (x.2.1 * n.2.1) * (x.2.2.1 * n.2.2.1)⁻¹ * (x.2.2.2 * n.2.2.2)⁻¹) -
        s (x.1 * x.2.1 * x.2.2.1⁻¹ * x.2.2.2⁻¹)| < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    refine (hΦ.abs.tendsto ((1, 1, 1, 1), x)).eventually (gt_mem_nhds ?_)
    simpa only [mul_one, sub_self, abs_zero] using hε
  obtain ⟨T, hT, hTs⟩ := h1.exists_mem
  obtain ⟨M₁, hM₁, T₁, hT₁, hsub₁⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨M₂, hM₂, T₂, hT₂, hsub₂⟩ := mem_nhds_prod_iff.mp hT₁
  obtain ⟨M₃, hM₃, M₄, hM₄, hsub₃⟩ := mem_nhds_prod_iff.mp hT₂
  obtain ⟨M, hMs, hMo, h1M⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hM₁ hM₂) (inter_mem hM₃ hM₄))
  refine ⟨M, hMo, h1M, fun a b c d a' b' c' d' ha hb hc hd ↦ ?_⟩
  have h4 := hTs _ (hsub₁ (Set.mk_mem_prod (hMs ha).1.1 (hsub₂ (Set.mk_mem_prod (hMs hb).1.2
    (hsub₃ (Set.mk_mem_prod (hMs hc).2.1 (hMs hd).2.2)))))) (a, b, c, d) (Set.mem_univ _)
  simpa only [mul_inv_cancel_left] using h4.le

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- At most six plaquettes for each link read a set of links. -/
theorem card_plaquettes_reading_le (S : Link4D N → Prop) [DecidablePred S]
    [DecidablePred fun p : Plaquette4D N ↦ ∃ e, S e ∧ e ∈ plaqEdges p] :
    (Finset.univ.filter fun p : Plaquette4D N ↦ ∃ e, S e ∧ e ∈ plaqEdges p).card ≤
      6 * (Finset.univ.filter S).card := by
  classical
  have hsub : (Finset.univ.filter fun p : Plaquette4D N ↦ ∃ e, S e ∧ e ∈ plaqEdges p) ⊆
      (Finset.univ.filter S).biUnion fun e ↦
        Finset.univ.filter fun p : Plaquette4D N ↦ e ∈ plaqEdges p := by
    intro p hp
    obtain ⟨e, he, hep⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hep⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 6 fun e _ ↦ card_filter_mem_plaqLinks_le e).trans ?_
  rw [smul_eq_mul, mul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The sum over the plaquettes moves by at most `6 ε` for each moved link. -/
theorem abs_sum_plaquettes_sub_le {s : G → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {M : Set G}
    (h1 : (1 : G) ∈ M) (hM : ∀ a b c d a' b' c' d' : G,
      a⁻¹ * a' ∈ M → b⁻¹ * b' ∈ M → c⁻¹ * c' ∈ M → d⁻¹ * d' ∈ M →
        |s (a' * b' * c'⁻¹ * d'⁻¹) - s (a * b * c⁻¹ * d⁻¹)| ≤ ε)
    (S : Link4D N → Prop) [DecidablePred S] {U₁ U₂ : Link4D N → G}
    (hoff : ∀ e, ¬ S e → U₁ e = U₂ e) (hon : ∀ e, S e → (U₁ e)⁻¹ * U₂ e ∈ M) :
    |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U₂ p) -
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U₁ p)| ≤
        6 * (Finset.univ.filter S).card * ε := by
  classical
  have hall : ∀ e, (U₁ e)⁻¹ * U₂ e ∈ M := fun e ↦ by
    by_cases he : S e
    · exact hon e he
    · rw [hoff e he, inv_mul_cancel]
      exact h1
  have hp : ∀ p : Plaquette4D N,
      |s (plaquetteHolonomy4D U₂ p) - s (plaquetteHolonomy4D U₁ p)| ≤
        if ∃ e, S e ∧ e ∈ plaqEdges p then ε else 0 := fun p ↦ by
    split_ifs with h
    · exact hM _ _ _ _ _ _ _ _ (hall _) (hall _) (hall _) (hall _)
    · have hn : ∀ e ∈ plaqEdges p, U₂ e = U₁ e := fun e he ↦
        (hoff e fun hS ↦ h ⟨e, hS, he⟩).symm
      have e1 : plaquetteHolonomy4D U₂ p = plaquetteHolonomy4D U₁ p := by
        unfold plaquetteHolonomy4D
        dsimp only
        rw [hn _ ((mem_plaqEdges p _).mpr (Or.inl rfl)),
          hn _ ((mem_plaqEdges p _).mpr (Or.inr (Or.inl rfl))),
          hn _ ((mem_plaqEdges p _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
          hn _ ((mem_plaqEdges p _).mpr (Or.inr (Or.inr (Or.inr rfl))))]
      rw [e1, sub_self, abs_zero]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hp p).trans ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hε
  exact_mod_cast card_plaquettes_reading_le S

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **(4) `exists_const_of_saving`.** ONE CONSTANT FOR EVERY TORUS, EVERY COUPLING, EVERY OUTSIDE.
    For a continuous function `s` of the plaquette, a gain `δ` and a number `n` of links there is
    `C` such that for every torus, every set `S` of at most `n` links and every value of the
    links off `S`: if every field of an event can be changed on `S` so that the sum of `s` over
    all plaquettes rises by `δ`, then under Wilson's weight at any coupling `β ≥ 0`, times any
    factor that moves by at most `exp b` over the links of `S`, the mean of the event over `S` is
    at most `C exp (b - β δ / 2)`. -/
theorem exists_const_of_saving {s : G → ℝ} (hs : Continuous s) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (S : Link4D Nf → Prop) [DecidablePred S] (h f : (Link4D Nf → G) → ℝ) (β b : ℝ)
      (Vc : Link4D Nc → G) (U : Link4D Nf → G),
      (Finset.univ.filter S).card ≤ n → Continuous h → (∀ U', 0 < h U') → Measurable f →
      (∀ U', 0 ≤ f U') → (∀ U', f U' ≤ 1) → 0 ≤ β →
      (∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ S e → U₁ e = U e) → (∀ e, ¬ S e → U₂ e = U e) →
        h U₁ ≤ Real.exp b * h U₂) →
      (∀ U' : Link4D Nf → G, (∀ e, ¬ S e → U' e = U e) → 0 < f U' →
        ∃ Y : Link4D Nf → G, (∀ e, ¬ S e → Y e = U e) ∧
          ∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p) + δ ≤
            ∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D Y p)) →
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D s β U' * h U') S f Vc U ≤
          C * Real.exp (b - β * (δ / 2)) := by
  have hε : 0 < δ / (2 * (6 * (n : ℝ) + 1)) := by positivity
  obtain ⟨M, hMo, h1M, hM⟩ := exists_nhds_fourLinks hs hε
  have hm : 0 < (probHaar G).real M := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hMo.measure_pos _ ⟨1, h1M⟩).ne' (measure_ne_top _ _)
  have hm1 : (probHaar G).real M ≤ 1 := measureReal_le_one
  refine ⟨((probHaar G).real M ^ n)⁻¹, by positivity, ?_⟩
  intro Nf Nc _ _ S _ h f β b Vc U hn hh hpos hfm hf0 hf1 hβ hb hsave
  have hA : Continuous fun U' : Link4D Nf → G ↦
      -∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p) :=
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)).neg
  have eW : (fun U' : Link4D Nf → G ↦ wilsonBoltzmann4D s β U' * h U') = fun U' ↦
      Real.exp (-(β * -∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D U' p))) * h U' := by
    funext U'
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [mul_neg, neg_neg]
  rw [eW]
  refine (setMean_le_of_saving (δ := δ) (b := b) continuous_const 0 hA hh hpos S hfm hf0 hf1 hβ
    Vc U ?_
    hMo.measurableSet hm le_rfl ?_ ?_).trans ?_
  · intro U₁ U₂ h₁ h₂
    rw [stapledBlockKer_zero, stapledBlockKer_zero, one_mul, one_mul]
    exact hb U₁ U₂ h₁ h₂
  · intro U₁ U₂ h₁ h₂ hon
    have h3 := abs_sum_plaquettes_sub_le hε.le h1M hM S
      (fun e he ↦ (h₁ e he).trans (h₂ e he).symm) hon
    have h4 : 6 * ((Finset.univ.filter S).card : ℝ) * (δ / (2 * (6 * (n : ℝ) + 1))) ≤ δ / 2 := by
      have h5 : ((Finset.univ.filter S).card : ℝ) ≤ n := by exact_mod_cast hn
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_le_mul_of_nonneg_right h5 hδ.le]
    have h6 := (abs_le.mp (h3.trans h4)).1
    linarith
  · intro U' h₁ hf
    obtain ⟨Y, hY, hY'⟩ := hsave U' h₁ hf
    exact ⟨Y, hY, by linarith⟩
  · rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact inv_anti₀ (pow_pos hm n) (pow_le_pow_of_le_one hm.le hm1 hn)

end Plaquettes

/-! ## Section 4. From the links of `Z^4` to the links of a torus -/

section Torus

variable {G : Type*} [Group G]

/-- The product of a field on the links of `Z^4` round the plaquette at `x` in the plane of `μ` and
    `ν`. -/
def fieldPlaq (b : (Fin 4 → ℤ) → Fin 4 → G) (x : Fin 4 → ℤ) (μ ν : Fin 4) : G :=
  b x μ * b (x + Pi.single μ 1) ν * (b (x + Pi.single ν 1) μ)⁻¹ * (b x ν)⁻¹

/-- The link at `x` along `μ` lies in the box `[-R, R]^4` and in none of its faces. -/
def InnerOf (R : ℕ) (x : Fin 4 → ℤ) (μ : Fin 4) : Prop :=
  -(R : ℤ) ≤ x μ ∧ x μ < R ∧ ∀ ν, ν ≠ μ → -(R : ℤ) < x ν ∧ x ν < R

/-- The sum of a function of the plaquette over the plaquettes of the box `[-R, R]^4`. -/
def boxSum (s : G → ℝ) (b : (Fin 4 → ℤ) → Fin 4 → G) (R : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R,
    ∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      if x pl.1.1 < R ∧ x pl.1.2 < R then s (fieldPlaq b x pl.1.1 pl.1.2) else 0

theorem innerOf_bounds {R : ℕ} {x : Fin 4 → ℤ} {μ : Fin 4} (h : InnerOf R x μ) (ν : Fin 4) :
    -(R : ℤ) ≤ x ν ∧ x ν < R := by
  by_cases hν : ν = μ
  · subst hν
    exact ⟨h.1, h.2.1⟩
  · exact ⟨(h.2.2 ν hν).1.le, (h.2.2 ν hν).2⟩

theorem innerOf_mono {R R' : ℕ} (hR : R ≤ R') {x : Fin 4 → ℤ} {μ : Fin 4} (h : InnerOf R x μ) :
    InnerOf R' x μ := by
  have hR' : (R : ℤ) ≤ R' := by exact_mod_cast hR
  refine ⟨by linarith [h.1], by linarith [h.2.1], fun ν hν ↦ ?_⟩
  have h1 := h.2.2 ν hν
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The link one step on from a site: inside only if the site has room on both sides. -/
theorem innerOf_bounds_step {R : ℕ} {x : Fin 4 → ℤ} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (h : InnerOf R (x + Pi.single μ 1) ν) (i : Fin 4) : -(R : ℤ) ≤ x i ∧ x i < R := by
  by_cases hi : i = μ
  · subst hi
    have h1 := h.2.2 i hμν
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    constructor <;> omega
  · have h1 := innerOf_bounds h i
    rwa [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at h1

/-- Two fields that agree off the inner links of a box have the same plaquettes at every site that
    is not in the half open box. -/
theorem fieldPlaq_eq_of_out {R : ℕ} {u b : (Fin 4 → ℤ) → Fin 4 → G}
    (hu : ∀ y μ, ¬ InnerOf R y μ → u y μ = b y μ) {y : Fin 4 → ℤ} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (h : ¬ ∀ i, -(R : ℤ) ≤ y i ∧ y i < R) : fieldPlaq u y μ ν = fieldPlaq b y μ ν := by
  unfold fieldPlaq
  rw [hu _ _ fun hi ↦ h (innerOf_bounds hi), hu _ _ fun hi ↦ h (innerOf_bounds_step hμν hi),
    hu _ _ fun hi ↦ h (innerOf_bounds_step hμν.symm hi), hu y ν fun hi ↦ h (innerOf_bounds hi)]

variable {N : Fin 4 → ℕ}

/-- The site of the torus under the site `y` of `Z^4`, with `x₀` under the origin. -/
def under (x₀ : Site4D N) (y : Fin 4 → ℤ) : Site4D N := fun μ ↦ x₀ μ + (y μ : ZMod (N μ))

/-- The site of `Z^4` over a site of the torus whose coordinates start at `-R`. -/
def above (x₀ : Site4D N) (R : ℕ) (x : Site4D N) : Fin 4 → ℤ :=
  fun μ ↦ ((x μ - x₀ μ + (R : ZMod (N μ))).val : ℤ) - R

/-- The field of the torus that reads a field of `Z^4` at the sites over its own. -/
def down (x₀ : Site4D N) (R : ℕ) (u : (Fin 4 → ℤ) → Fin 4 → G) : Link4D N → G :=
  fun e ↦ u (above x₀ R e.1) e.2

/-- The field of `Z^4` over a field of the torus. -/
def fieldOver (x₀ : Site4D N) (U : Link4D N → G) : (Fin 4 → ℤ) → Fin 4 → G :=
  fun y μ ↦ U (under x₀ y, μ)

/-- The links of the torus under the inner links of the box of half side `R` round `x₀`. -/
def BallLink (x₀ : Site4D N) (R : ℕ) (e : Link4D N) : Prop :=
  ∃ y, InnerOf R y e.2 ∧ under x₀ y = e.1

theorem under_zero (x₀ : Site4D N) : under x₀ 0 = x₀ := by
  funext μ
  unfold under
  rw [Pi.zero_apply, Int.cast_zero, add_zero]

theorem under_add_single (x₀ : Site4D N) (y : Fin 4 → ℤ) (μ : Fin 4) :
    under x₀ (y + Pi.single μ 1) = shiftSite4D (under x₀ y) μ := by
  funext ν
  unfold under shiftSite4D
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    push_cast
    ring
  · rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem ballLink_mono {x₀ : Site4D N} {R R' : ℕ} (hR : R ≤ R') {e : Link4D N}
    (h : BallLink x₀ R e) : BallLink x₀ R' e := by
  obtain ⟨y, hy, hye⟩ := h
  exact ⟨y, innerOf_mono hR hy, hye⟩

variable [∀ μ, NeZero (N μ)]

theorem under_above (x₀ : Site4D N) (R : ℕ) (x : Site4D N) : under x₀ (above x₀ R x) = x := by
  funext μ
  unfold under above
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

theorem above_mem (x₀ : Site4D N) (R : ℕ) (x : Site4D N) (μ : Fin 4) :
    -(R : ℤ) ≤ above x₀ R x μ ∧ above x₀ R x μ < N μ - R := by
  have h := ZMod.val_lt (x μ - x₀ μ + (R : ZMod (N μ)))
  unfold above
  constructor <;> omega

theorem above_under (x₀ : Site4D N) (R : ℕ) {y : Fin 4 → ℤ}
    (hy : ∀ μ, -(R : ℤ) ≤ y μ ∧ y μ < N μ - R) : above x₀ R (under x₀ y) = y := by
  funext μ
  have h := hy μ
  unfold above under
  have e : x₀ μ + (y μ : ZMod (N μ)) - x₀ μ + (R : ZMod (N μ)) = ((y μ + R : ℤ) : ZMod (N μ)) := by
    push_cast
    ring
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

omit [Group G] in
theorem down_fieldOver (x₀ : Site4D N) (R : ℕ) (U : Link4D N → G) :
    down x₀ R (fieldOver x₀ U) = U := by
  funext e
  unfold down fieldOver
  rw [under_above]

omit [Group G] in
/-- Off the ball the new field of the torus is the old one. -/
theorem down_off {x₀ : Site4D N} {R : ℕ} {U : Link4D N → G} {u : (Fin 4 → ℤ) → Fin 4 → G}
    (hu : ∀ y μ, ¬ InnerOf R y μ → u y μ = fieldOver x₀ U y μ) {e : Link4D N}
    (he : ¬ BallLink x₀ R e) : down x₀ R u e = U e := by
  have h : ¬ InnerOf R (above x₀ R e.1) e.2 := fun hi ↦ he ⟨_, hi, under_above x₀ R e.1⟩
  unfold down
  rw [hu _ _ h]
  unfold fieldOver
  rw [under_above]

omit [Group G] in
/-- A step on the torus is read as a step on `Z^4`: where the torus closes, the two links lie in the
    faces of the box or outside of it, and there the field is the one of the torus. -/
theorem down_shift {x₀ : Site4D N} {R : ℕ} (hR : ∀ μ, 2 * R < N μ) {U : Link4D N → G}
    {u : (Fin 4 → ℤ) → Fin 4 → G} (hu : ∀ y μ, ¬ InnerOf R y μ → u y μ = fieldOver x₀ U y μ)
    (x : Site4D N) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    u (above x₀ R (shiftSite4D x μ)) ν = u (above x₀ R x + Pi.single μ 1) ν := by
  have e1 : under x₀ (above x₀ R x + Pi.single μ 1) = shiftSite4D x μ := by
    rw [under_add_single, under_above]
  have hb := above_mem x₀ R x μ
  have hN := hR μ
  by_cases h : above x₀ R x μ + 1 < N μ - R
  · have e2 : above x₀ R (shiftSite4D x μ) = above x₀ R x + Pi.single μ 1 := by
      rw [← e1]
      refine above_under x₀ R fun i ↦ ?_
      by_cases hi : i = μ
      · subst hi
        rw [Pi.add_apply, Pi.single_eq_same]
        constructor <;> omega
      · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact above_mem x₀ R x i
    rw [e2]
  · have h1 : ¬ InnerOf R (above x₀ R x + Pi.single μ 1) ν := fun hi ↦ by
      have h2 := (hi.2.2 μ hμν).2
      rw [Pi.add_apply, Pi.single_eq_same] at h2
      omega
    have h4 : above x₀ R (shiftSite4D x μ) μ = -R := by
      have h5 : (x μ - x₀ μ + (R : ZMod (N μ))).val + 1 = N μ := by
        have h6 : above x₀ R x μ = ((x μ - x₀ μ + (R : ZMod (N μ))).val : ℤ) - R := rfl
        have h7 := ZMod.val_lt (x μ - x₀ μ + (R : ZMod (N μ)))
        omega
      have h8 : shiftSite4D x μ μ - x₀ μ + (R : ZMod (N μ)) = 0 := by
        have h9 : (((x μ - x₀ μ + (R : ZMod (N μ))).val + 1 : ℕ) : ZMod (N μ)) = 0 := by
          rw [h5]
          exact ZMod.natCast_self _
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h9
        unfold shiftSite4D
        rw [Function.update_self, ← h9]
        ring
      unfold above
      rw [h8, ZMod.val_zero, Nat.cast_zero, zero_sub]
    have h2 : ¬ InnerOf R (above x₀ R (shiftSite4D x μ)) ν := fun hi ↦ by
      have h3 := (hi.2.2 μ hμν).1
      omega
    rw [hu _ _ h1, hu _ _ h2]
    unfold fieldOver
    rw [under_above, e1]

/-- The plaquettes of the new field of the torus are the plaquettes of the field of `Z^4`. -/
theorem plaquette_down {x₀ : Site4D N} {R : ℕ} (hR : ∀ μ, 2 * R < N μ) {U : Link4D N → G}
    {u : (Fin 4 → ℤ) → Fin 4 → G} (hu : ∀ y μ, ¬ InnerOf R y μ → u y μ = fieldOver x₀ U y μ)
    (p : Plaquette4D N) :
    plaquetteHolonomy4D (down x₀ R u) p = fieldPlaq u (above x₀ R p.1) p.2.1.1 p.2.1.2 := by
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  unfold plaquetteHolonomy4D down fieldPlaq
  dsimp only
  rw [down_shift hR hu p.1 hne, down_shift hR hu p.1 hne.symm]

omit [∀ μ, NeZero (N μ)] in
/-- The plaquette of the torus at the site under the origin. -/
theorem fieldPlaq_fieldOver (U : Link4D N → G) (p : Plaquette4D N) :
    fieldPlaq (fieldOver p.1 U) 0 p.2.1.1 p.2.1.2 = plaquetteHolonomy4D U p := by
  unfold fieldPlaq fieldOver plaquetteHolonomy4D
  dsimp only
  rw [under_add_single, under_add_single, under_zero]

/-- **(5) `sum_down_sub`.** The change of the sum over all plaquettes of the torus is the change of
    the sum over the plaquettes of the box. -/
theorem sum_down_sub {x₀ : Site4D N} {R : ℕ} (hR : ∀ μ, 2 * R < N μ) (s : G → ℝ)
    {U : Link4D N → G} {u : (Fin 4 → ℤ) → Fin 4 → G}
    (hu : ∀ y μ, ¬ InnerOf R y μ → u y μ = fieldOver x₀ U y μ) :
    ∑ p : Plaquette4D N, s (plaquetteHolonomy4D (down x₀ R u) p) -
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) =
        boxSum s u R - boxSum s (fieldOver x₀ U) R := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℤ) → ℝ, g = fun y ↦
      ∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (s (fieldPlaq u y pl.1.1 pl.1.2) -
        s (fieldPlaq (fieldOver x₀ U) y pl.1.1 pl.1.2)) := ⟨_, rfl⟩
  have hout : ∀ y : Fin 4 → ℤ, (¬ ∀ i, -(R : ℤ) ≤ y i ∧ y i < R) →
      ∀ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (fieldPlaq u y pl.1.1 pl.1.2) -
        s (fieldPlaq (fieldOver x₀ U) y pl.1.1 pl.1.2) = 0 := fun y hy pl ↦ by
    rw [fieldPlaq_eq_of_out hu (ne_of_lt pl.2) hy, sub_self]
  have e1 : ∑ p : Plaquette4D N, s (plaquetteHolonomy4D (down x₀ R u) p) -
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) = ∑ x : Site4D N, g (above x₀ R x) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, hg]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun pl _ ↦ ?_
    have e2 := plaquette_down hR (U := U) (u := fieldOver x₀ U) (fun _ _ _ ↦ rfl) (x, pl)
    rw [down_fieldOver] at e2
    rw [plaquette_down hR hu (x, pl), e2]
  have hinj : Function.Injective (above x₀ R) := fun x y h ↦ by
    rw [← under_above x₀ R x, h, under_above]
  have e3 : ∑ x : Site4D N, g (above x₀ R x) = ∑ y ∈ Finset.univ.image (above x₀ R), g y :=
    (Finset.sum_image fun x _ y _ h ↦ hinj h).symm
  have e4 : boxSum s u R - boxSum s (fieldOver x₀ U) R =
      ∑ y ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R, g y := by
    unfold boxSum
    rw [← Finset.sum_sub_distrib, hg]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pl _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [hout y (fun hy ↦ h ⟨(hy _).2, (hy _).2⟩) pl, sub_self]
  rw [e1, e3, e4]
  refine (Finset.sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_).symm
  · have hy' := fun i ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    refine Finset.mem_image.mpr ⟨under x₀ y, Finset.mem_univ _,
      above_under x₀ R fun i ↦ ⟨(hy' i).1, ?_⟩⟩
    have h1 := hR i
    have h2 := (hy' i).2
    omega
  · rw [hg]
    exact Finset.sum_eq_zero fun pl _ ↦ hout y (fun h ↦ hy (Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Icc.mpr ⟨(h i).1, (h i).2.le⟩)) pl

/-- The number of the links of a ball is bounded by its half side alone. -/
theorem card_ballLink_le (x₀ : Site4D N) (R : ℕ) [DecidablePred (BallLink x₀ R)] :
    (Finset.univ.filter (BallLink x₀ R)).card ≤ (2 * R) ^ 4 * 4 := by
  classical
  have hsub : Finset.univ.filter (BallLink x₀ R) ⊆
      ((Fintype.piFinset fun _ : Fin 4 ↦ Finset.Ico (-(R : ℤ)) R) ×ˢ
        (Finset.univ : Finset (Fin 4))).image fun q ↦ (under x₀ q.1, q.2) := by
    intro e he
    obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_image.mpr ⟨(y, e.2), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr (innerOf_bounds hy i),
        Finset.mem_univ _⟩, ?_⟩
    dsimp only
    rw [hye]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  have h1 : ((R : ℤ) - -(R : ℤ)).toNat = 2 * R := by omega
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Ico, h1,
    Finset.card_univ, Fintype.card_fin]

end Torus

/-! ## Section 5. The chance at every outside from a saving on `Z^4` -/

section Chance

variable {G : Type*} [Group G]

/-- **EVERY FIELD WITH A PLAQUETTE IN `E` CAN SAVE `δ` IN A BOX OF HALF SIDE AT MOST `R`**: a field
    on the links of `Z^4` whose plaquette at the origin, in some plane, lies in `E` can be changed
    on the inner links of a box of half side at most `R` so that the sum of `s` over the
    plaquettes of this box rises by `δ`. -/
def CanSave (s : G → ℝ) (E : Set G) (δ : ℝ) (R : ℕ) : Prop :=
  ∀ (b : (Fin 4 → ℤ) → Fin 4 → G) (pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
    fieldPlaq b 0 pl.1.1 pl.1.2 ∈ E → ∃ R' ≤ R, ∃ u : (Fin 4 → ℤ) → Fin 4 → G,
      (∀ y μ, ¬ InnerOf R' y μ → u y μ = b y μ) ∧ boxSum s b R' + δ ≤ boxSum s u R'

/-- The same on every torus with sides above `2 R`, round every plaquette. -/
theorem canSave_torus {s : G → ℝ} {E : Set G} {δ : ℝ} {R : ℕ} (h : CanSave s E δ R)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hR : ∀ μ, 2 * R < N μ) (U : Link4D N → G)
    (p : Plaquette4D N) (hp : plaquetteHolonomy4D U p ∈ E) :
    ∃ Y : Link4D N → G, (∀ e, ¬ BallLink p.1 R e → Y e = U e) ∧
      ∑ q : Plaquette4D N, s (plaquetteHolonomy4D U q) + δ ≤
        ∑ q : Plaquette4D N, s (plaquetteHolonomy4D Y q) := by
  obtain ⟨R', hR', u, hu, hsv⟩ := h (fieldOver p.1 U) p.2 (by rwa [fieldPlaq_fieldOver])
  have h1 := sum_down_sub (x₀ := p.1) (R := R') (fun μ ↦ by have := hR μ; omega) s hu
  exact ⟨down p.1 R' u, fun e he ↦ down_off hu fun hb ↦ he (ballLink_mono hR' hb), by linarith⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **(6) `exists_chance_le_of_canSave`.** THE CHANCE OF A PLAQUETTE IN `E` AT EVERY OUTSIDE OF
    A FIXED BALL. For a compact group, a continuous function `s` of the plaquette and a set `E` of
    values from which every field can save `δ` in a box of half side at most `R` there is `C` such
    that, for every torus with sides above `2 R`, every plaquette `p`, every set `T` of links that
    holds the ball of radius `R` round `p`, every value of the links off `T`, every coupling
    `β ≥ 0` and every factor `h` that moves by at most `exp b` when the links of the ball are
    changed: the mean over the links of `T`, under Wilson's weight times `h`, of the event that `p`
    lies in `E` is at most `C exp (b - β δ / 2)`. `C` reads neither the torus nor `β` nor the
    outside. -/
theorem exists_chance_le_of_canSave {s : G → ℝ} (hs : Continuous s) {E : Set G}
    (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hsave : CanSave s E δ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T] (h : (Link4D Nf → G) → ℝ)
      (β b : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → Continuous h → (∀ U', 0 < h U') →
      0 ≤ β → (∀ U₁ U₂ : Link4D Nf → G, (∀ e, ¬ BallLink p.1 R e → U₁ e = U₂ e) →
        h U₁ ≤ Real.exp b * h U₂) →
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D s β U' * h U') T
        (fun U' ↦ E.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) Vc U ≤
          C * Real.exp (b - β * (δ / 2)) := by
  classical
  obtain ⟨C, hC, hall⟩ := exists_const_of_saving (G := G) hs hδ ((2 * R) ^ 4 * 4)
  refine ⟨C, hC, ?_⟩
  intro Nf Nc _ _ p T _ h β b Vc U hN hT hh hpos hβ hb
  have hW : Continuous fun U' : Link4D Nf → G ↦ wilsonBoltzmann4D s β U' * h U' :=
    (continuous_wilsonBoltzmann4D G hs β).mul hh
  have hfm : Measurable fun U' : Link4D Nf → G ↦
      E.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p) :=
    (measurable_const.indicator hE).comp (continuous_plaquetteHolonomy4D G p).measurable
  have hf0 : ∀ U' : Link4D Nf → G, 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p) :=
    fun U' ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hf1 : ∀ U' : Link4D Nf → G, E.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p) ≤ 1 :=
    fun U' ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  refine setMean_le_of_inner hW (fun U' ↦ mul_pos (Real.exp_pos _) (hpos U')) (BallLink p.1 R) T hT
    hfm (B := 1) (fun U' ↦ by rw [abs_of_nonneg (hf0 U')]; exact hf1 U') Vc (fun U₀ ↦ ?_) U
  refine hall Nf Nc (BallLink p.1 R) h _ β b Vc U₀ (card_ballLink_le p.1 R) hh hpos hfm hf0 hf1 hβ
    (fun U₁ U₂ h₁ h₂ ↦ hb U₁ U₂ fun e he ↦ (h₁ e he).trans (h₂ e he).symm) fun U' h₁ hf ↦ ?_
  have hp : plaquetteHolonomy4D U' p ∈ E := by
    by_contra hn
    rw [Set.indicator_of_notMem hn] at hf
    exact lt_irrefl _ hf
  obtain ⟨Y, hY, hsv⟩ := canSave_torus hsave hN U' p hp
  exact ⟨Y, fun e he ↦ (hY e he).trans (h₁ e he), hsv⟩

end Chance

end

end Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
