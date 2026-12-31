/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
import Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
/-!
# The chance that a pair can save over the action of a level is small at every outside

Namespace `Aperanton.TheChanceThatAPairCanSaveOverTheActionOfALevelIsSmallAtEveryOutside4D`.

## What it binds

One block step of the side `L` over an action `F` of the fine SU(2) link fields of a torus in four
dimensions: the weight of the fine links and of the frames is `exp (- β F / 2)` times the density
`restDensity` of the frames and of the coarse links, at the sharpnesses `α₁ β / 4` and
`α₂ β / (2 L ^ 2)`. A window of `m` coarse sites a side, and in it the energy `overEnergy`: the
action and the rests of the energies of the coarse sites (`siteRest`, set 1222ty). The action has a
slope at clean fields (`SlopeAtClean`, set 1222up).

## What it proves

1. `chance_of_saving_good`, `chance_of_saving_good_on`: AN EVENT WHOSE POINTS CAN ALL SAVE AGAINST
   GOOD POINTS IS RARE. The weight is `exp (- H)` up to a factor, every point of the event has a
   point of a set `G` with a value of `H` lower by `D`, and `H` is nearly constant in small balls
   round the points of `G` alone.
2. `restDensity_compare`, `overWeight_compare`: THE WEIGHT AGAINST THE ENERGIES. Two points with the
   same variables off the window have weights whose ratio is the exponential of the difference of
   their energies, up to counted normalisations.
3. `saveOver`, `isOpen_saveOver`, `mem_saveOver`: THE PAIRS THAT CAN SAVE more than `δ` by a change
   inside the window to a field that is strictly `s`-clean there are an open set, and it holds every
   pair without the property `CannotSaveOver` at a smaller number of cleanness.
4. `overEnergy_move_le`: THE ENERGY NEAR A CLEAN POINT rises by little when the inner variables move
   to near elements. `windowRest_move_le`: the same for the rests of the energies, at every point.
5. `chance_of_can_save_over`, `chance_of_saveOver`: THE CHANCE. At every outside, with any set of
   free variables that holds the inner ones, the event has a chance of at most
   `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)`, for every natural number `M` above four
   times `saveNumber`.

## The proof

Among the good points over the held variables one has a value of `H` within one of the infimum. The
event has at most the weight `exp (1 - D)` times that of this point, and the small ball round it has
nearly its weight. For a step the good points are the clean fields, for there the action has a
slope. The rests of the energies are compared by root 3009 at every multiple of `α₁` and `α₂`, and
the part without plaquettes follows by division. Strict cleanness makes the event open.

## The row

Root 3010 has the chance for Wilson's energy, whose change is bounded at every field. For the action
of a level the slope stands at clean fields, and the event is taken against clean competitors. A
pair outside the event has the property that the decay of the energies (set 1222ty) and the exchange
of parts (sets 1222un, 1222uo) take.

## The constants at the values the hypotheses force

`saveNumber` is `β (1 + H t + 24 α₁ + 5184 α₂) m ^ 4 L ^ 4`. With `β` the coupling and `m`, `L`, `H`
at most the exponential of a multiple of the square root of its logarithm, `log M` is of the order
`log β`, and the exponent is negative once `β δ` is above a multiple of `m ^ 4 L ^ 4 log β`: so for
`δ` the power `β ^ (- 1 / 2)`. The condition `4 ≤ (t - s) saveNumber` holds for `t = 2 s` and `s` an
inverse power of the logarithm of the coupling.

## The controls

At `δ = 0` and `b = 0` the bound is above one. The forged claim keeps the number of cleanness when
the links move.

## The field it works towards

One field, up to a turn, for a step over the action of a level at every outside, and with it the
exchange of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`chance_of_saving_good`; `chance_of_saving_good_on`; `restDensity`; `restDensity_pos`;
`restDensity_compare`; `overWeight`; `overEnergy`; `overWeight_pos`; `continuous_overWeight`;
`overWeight_compare`; `SquareIn`; `strictClean`; `cleanOn_of_strictClean`; `continuous_offOne_loop`;
`isOpen_strictClean`; `siteRest_eq_sub`; `continuous_overEnergy`; `saveOver`;
`isOpen_exists_change`; `isOpen_saveOver`; `mem_saveOver`; `mem_place_of_block`; `links_move_le`;
`windowRest_move_le`; `clean_of_near`; `overEnergy_move_le`; `chance_of_can_save_over`;
`saveNumber`; `chance_of_saveOver`.

## The domain of the statements

SU(2), tori in four dimensions with `Nf = L Nc` and at least `m + 4` coarse sites a side, every
coarse field, every outside, every continuous action with a slope at clean fields.
-/

set_option autoImplicit false

namespace Aperanton.TheChanceThatAPairCanSaveOverTheActionOfALevelIsSmallAtEveryOutside4D



noncomputable section

open MeasureTheory Function
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt
  rel)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase
  eq_pt_of_coarseOf)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat smallBall smallBall_pos smallBall_le_one smallBall_ge
  continuous_frameDensity_joint)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
open Aperanton.MovingMirror4D (loop)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (pt_mem_place)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D (siteRest
  siteEnergy_eq CannotSaveOver)
open Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
  (le_of_all_multiples siteEnergy_multiple)
open Aperanton.TheActionOfALevelHasASmallSlopeAtCleanFields4D (SlopeAtClean norm_loop_sub_le)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. An event whose points can all save against good points is rare -/

section Saving

variable {I : Type*} [DecidableEq I]

/-- **(1) `chance_of_saving_good`.** AN EVENT WHOSE POINTS CAN ALL SAVE AGAINST GOOD POINTS IS RARE.
    The coordinates off `S` are held at `x₀`. The weight `ω` is `exp (- H)` up to a factor `K` over
    the points with the same held coordinates. `H` rises by at most one when the coordinates of `Q`
    move to near elements, AT THE POINTS OF THE SET `G` ONLY; and every point of the event `E` has
    another one in `G`, with the same held coordinates, at which `H` is lower by `D`. Then the event
    has a chance of at most `K ^ 2 exp (2 - D)` over the probability of the near elements at the
    places of `Q`. -/
theorem chance_of_saving_good {S Q : Finset I} (hQ : Q ⊆ S) (x₀ : I → SU2Group)
    {ω H : (I → SU2Group) → ℝ} (hω : ∀ x, 0 < ω x) {K D ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    {B : ℝ} (hB : ∀ x, B ≤ H x)
    (h1 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      ω x' ≤ K * Real.exp (H x - H x') * ω x) {G : Set (I → SU2Group)}
    (h2 : ∀ x ∈ G, ∀ x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      (∀ i ∈ Q, x' i ∈ nearSet ε (x i)) → H x' ≤ H x + 1)
    {E : Set (I → SU2Group)} (h3 : ∀ x ∈ E, (∀ i, i ∉ S → x i = x₀ i) →
      ∃ x' ∈ G, (∀ i, i ∉ S → x' i = x i) ∧ H x' + D ≤ H x) :
    (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have hs := smallBall_pos hε
  by_cases hne : ∃ x ∈ G, ∀ i, i ∉ S → x i = x₀ i
  swap
  · -- no good point over the held coordinates: the event is empty there
    have h4 : (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ =
        0 := by
      unfold lmarginal
      refine (lintegral_congr fun z ↦ ?_).trans lintegral_zero
      refine Set.indicator_of_notMem (fun hz ↦ hne ?_) _
      obtain ⟨x', hx', h5, -⟩ := h3 _ hz (updateFinset_off x₀ S z)
      exact ⟨x', hx', fun i hi ↦ (h5 i hi).trans (updateFinset_off x₀ S z i hi)⟩
    rw [h4]
    exact zero_le
  -- a good point of nearly least `H` over the held coordinates
  obtain ⟨F, hF⟩ : ∃ F : Set (I → SU2Group), F = {x | x ∈ G ∧ ∀ i, i ∉ S → x i = x₀ i} := ⟨_, rfl⟩
  have hbdd : BddBelow (H '' F) := ⟨B, by
    rintro _ ⟨x, -, rfl⟩
    exact hB x⟩
  have hF0 : F.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := hne
    rw [hF]
    exact ⟨x, hx, hx'⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁'⟩ := exists_lt_of_csInf_lt (hF0.image H)
    (lt_add_of_pos_right (sInf (H '' F)) one_pos)
  have hmin : ∀ x ∈ G, (∀ i, i ∉ S → x i = x₀ i) → H x₁ ≤ H x + 1 := fun x hx hx' ↦ by
    have h4 : sInf (H '' F) ≤ H x := csInf_le hbdd ⟨x, by
      rw [hF]
      exact ⟨hx, hx'⟩, rfl⟩
    linarith only [h4, hx₁']
  rw [hF] at hx₁
  obtain ⟨hx₁G, hx₁0⟩ := hx₁
  have hoff : ∀ z : ∀ _ : S, SU2Group, ∀ i, i ∉ S → updateFinset x₀ S z i = x₁ i := fun z i hi ↦ by
    rw [updateFinset_off x₀ S z i hi, hx₁0 i hi]
  -- the event
  have hnum : (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (K * Real.exp (1 - D) * ω x₁) := by
    unfold lmarginal
    have h4 : ∀ z : ∀ _ : S, SU2Group, E.indicator (fun x ↦ ENNReal.ofReal (ω x))
        (updateFinset x₀ S z) ≤ ENNReal.ofReal (K * Real.exp (1 - D) * ω x₁) := by
      intro z
      by_cases hz : updateFinset x₀ S z ∈ E
      · rw [Set.indicator_of_mem hz]
        obtain ⟨x', hx'G, hx', h5⟩ := h3 _ hz (updateFinset_off x₀ S z)
        have h6 := hmin x' hx'G fun i hi ↦ (hx' i hi).trans (updateFinset_off x₀ S z i hi)
        refine ENNReal.ofReal_le_ofReal ((h1 x₁ _ (hoff z)).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (hω x₁).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h5, h6])) hK.le
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    refine (lintegral_mono h4).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  -- the points near the point of nearly least `H`
  obtain ⟨T, hT⟩ : ∃ T : Set (∀ _ : S, SU2Group),
      T = {z | ∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (x₁ i)} := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hT]
    have h4 : {z : ∀ _ : S, SU2Group | ∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (x₁ i)} =
        {z | ∀ i ∈ Q.subtype (· ∈ S), z i ∈ nearSet ε (x₁ i)} := by
      ext z
      change (∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (x₁ i)) ↔
        ∀ i ∈ Q.subtype (· ∈ S), z i ∈ nearSet ε (x₁ i)
      exact forall_congr' fun i ↦ by rw [Finset.mem_subtype]
    rw [h4]
    exact measurableSet_near _ (fun i : S ↦ x₁ i) ε
  have hden : ENNReal.ofReal (ω x₁ / (K * Real.exp 1)) * ENNReal.ofReal (smallBall ε ^ Q.card) ≤
      (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ := by
    unfold lmarginal
    have h4 : ∀ z : ∀ _ : S, SU2Group, T.indicator
        (fun _ ↦ ENNReal.ofReal (ω x₁ / (K * Real.exp 1))) z ≤
          ENNReal.ofReal (ω (updateFinset x₀ S z)) := by
      intro z
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz]
        rw [hT] at hz
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        have h5 : H (updateFinset x₀ S z) ≤ H x₁ + 1 := h2 x₁ hx₁G _ (hoff z) fun i hi ↦ by
          have h6 := hz ⟨i, hQ hi⟩ hi
          have h7 : updateFinset x₀ S z i = z ⟨i, hQ hi⟩ := updateFinset_on x₀ S z ⟨i, hQ hi⟩
          rw [h7]
          exact h6
        refine (h1 (updateFinset x₀ S z) x₁ fun i hi ↦ (hoff z i hi).symm).trans ?_
        have h6 : K * Real.exp (H (updateFinset x₀ S z) - H x₁) ≤ K * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h5])) hK.le
        have h7 := mul_le_mul_of_nonneg_right h6 (hω (updateFinset x₀ S z)).le
        linarith only [h7]
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    refine le_trans (le_of_eq ?_) (lintegral_mono h4)
    rw [lintegral_indicator_const hTm, hT, near_mass_on hQ x₁ ε]
  have hp : 0 ≤ ω x₁ / (K * Real.exp 1) := div_nonneg (hω x₁).le (by positivity)
  have hq : 0 ≤ K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card := by positivity
  refine hnum.trans (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hden))
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hq]
  congr 1
  have h4 : Real.exp (2 - D) = Real.exp (1 - D) * Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4]
  field_simp

/-- **(1) `chance_of_saving_good_on`.** THE SAME WITH MORE FREE COORDINATES. The points save by
    moves of the coordinates of `S`; the chance is taken over any larger set `T` of free
    coordinates. -/
theorem chance_of_saving_good_on {S T Q : Finset I} (hQ : Q ⊆ S) (hST : S ⊆ T)
    {ω H : (I → SU2Group) → ℝ} (hωm : Measurable ω) (hω : ∀ x, 0 < ω x) {K D ε : ℝ} (hK : 0 < K)
    (hε : 0 < ε) {B : ℝ} (hB : ∀ x, B ≤ H x)
    (h1 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      ω x' ≤ K * Real.exp (H x - H x') * ω x) {G : Set (I → SU2Group)}
    (h2 : ∀ x ∈ G, ∀ x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      (∀ i ∈ Q, x' i ∈ nearSet ε (x i)) → H x' ≤ H x + 1)
    {E : Set (I → SU2Group)} (hE : MeasurableSet E) (h3 : ∀ x ∈ E,
      ∃ x' ∈ G, (∀ i, i ∉ S → x' i = x i) ∧ H x' + D ≤ H x) (x₀ : I → SU2Group) :
    (∫⋯∫⁻_T, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card) *
        (∫⋯∫⁻_T, (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have hωm' : Measurable fun x ↦ ENNReal.ofReal (ω x) := hωm.ennreal_ofReal
  have h4 := lmarginal_le_of_subset (μ := fun _ : I ↦ probHaar SU2Group) hST
    (hωm'.indicator hE)
    (hωm'.const_mul (ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card))) (by
      rw [lmarginal_const ENNReal.ofReal_ne_top]
      exact fun x ↦ chance_of_saving_good hQ x hω hK hε hB h1 h2 fun y hy _ ↦ h3 y hy)
  rw [lmarginal_const ENNReal.ofReal_ne_top] at h4
  exact h4 x₀

end Saving

/-! ## Section 2. The weight of a step over an action, against its energies -/

section Weight

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(2) `restDensity`.** The joint density of the frames and of the coarse field over the fine
    field, with the sharpnesses `α₁ β / 4` of the coarse links and `α₂ β / (2 L ^ 2)` of the
    frames. -/
def restDensity (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : ℝ :=
  frameDensity χ (cubeLinks L) (α₂ * β / (2 * (L : ℝ) ^ 2)) (α₁ * β / 4) L (blockWeight L) U r V

theorem restDensity_pos (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    0 < restDensity α₁ α₂ β L V U r :=
  frameDensity_pos (continuous_charPlaq SU2Group su2FundRep) _ _ _ _ _ _ _ _

variable {P : Finset (Site4D Nc)} {U U' : Link4D Nf → SU2Group}
  {r r' : Site4D Nc × Site4D Nf → SU2Group}

/-- **(2) `restDensity_compare`.** THE DENSITIES OF THE FRAMES AND THE COARSE LINKS OF TWO PAIRS
    THAT AGREE OFF `P` differ by the exponential of `β / 2` times the difference of the rests of
    their energies on `P`, up to counted normalisations. -/
theorem restDensity_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {α₁ α₂ β ε : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hβ : 0 ≤ β) (hε0 : 0 < ε)
    (hε₁ : α₁ * β / 4 * ε ≤ 1)
    (hε₂ : P.card * (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (V : Link4D Nc → SU2Group) (h : StepAgree L P U U' r r') :
    restDensity α₁ α₂ β L V U' r' ≤ (Real.exp 1 / smallBall ε) ^ (4 * P.card) *
      (Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card) *
        Real.exp (β / 2 * (∑ y ∈ P, siteRest α₁ α₂ L U r V y -
          ∑ y ∈ P, siteRest α₁ α₂ L U' r' V y)) * restDensity α₁ α₂ β L V U r := by
  have c1 := stepWeight_compare hL hNf hNc h₁ h₂ hβ hε0 hε₁ hε₂ V h
  have c2 := wilson_compare hL hNf β h.link
  obtain ⟨K, hK⟩ : ∃ K, K = (Real.exp 1 / smallBall ε) ^ (4 * P.card) *
    (Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card) := ⟨_, rfl⟩
  rw [← hK] at c1 ⊢
  have s1 : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      ∑ y ∈ P, siteEnergy α₁ α₂ L U r V y =
        ∑ y ∈ P, blockPlaq L U y + ∑ y ∈ P, siteRest α₁ α₂ L U r V y := fun U r ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ siteEnergy_eq α₁ α₂ L U r V y
  rw [s1, s1] at c1
  obtain ⟨D, hD⟩ : ∃ D, D = restDensity α₁ α₂ β L V U r := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = restDensity α₁ α₂ β L V U' r' := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wilsonBoltzmann4D χ β U := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = wilsonBoltzmann4D χ β U' := ⟨_, rfl⟩
  have d1 : stepWeight α₁ α₂ β L V U r = w * D := by
    rw [hw, hD]
    rfl
  have d2 : stepWeight α₁ α₂ β L V U' r' = w' * D' := by
    rw [hw', hD']
    rfl
  rw [d1, d2] at c1
  rw [← hw, ← hw'] at c2
  rw [← hD, ← hD']
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ y ∈ P, blockPlaq L U y := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = ∑ y ∈ P, blockPlaq L U' y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ y ∈ P, siteRest α₁ α₂ L U r V y := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = ∑ y ∈ P, siteRest α₁ α₂ L U' r' V y := ⟨_, rfl⟩
  rw [← hb, ← hb', ← hq, ← hq'] at c1
  rw [← hb, ← hb'] at c2
  rw [← hq, ← hq']
  have w0 : 0 < w' := by
    rw [hw']
    exact Real.exp_pos _
  have e1 : Real.exp (β / 2 * (b + q - (b' + q'))) =
      Real.exp (β / 2 * (b - b')) * Real.exp (β / 2 * (q - q')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : K * Real.exp (β / 2 * (b + q - (b' + q'))) * (w * D) =
      w' * (K * Real.exp (β / 2 * (q - q')) * D) := by
    rw [e1, c2]
    ring
  rw [e2] at c1
  exact le_of_mul_le_mul_left c1 w0

/-- **(2) `overWeight`.** THE WEIGHT OF A STEP OVER AN ACTION as a function of the fine links and
    the frames: the exponential of `- β F / 2`, and the density of the frames and the coarse
    links. -/
def overWeight (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (x : StepCell Nf Nc → SU2Group) : ℝ :=
  Real.exp (-(β / 2 * F (fieldOf x))) * restDensity α₁ α₂ β L V (fieldOf x) (framesOf x)

/-- **(2) `overEnergy`.** The energy of a step over an action, with the rests of a window. -/
def overEnergy (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (y₀ : Site4D Nc) (m : ℕ) (x : StepCell Nf Nc → SU2Group) : ℝ :=
  F (fieldOf x) + ∑ y ∈ windowSites y₀ m, siteRest α₁ α₂ L (fieldOf x) (framesOf x) V y

theorem overWeight_pos (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ β : ℝ) (L : ℕ)
    (V : Link4D Nc → SU2Group) (x : StepCell Nf Nc → SU2Group) : 0 < overWeight F α₁ α₂ β L V x :=
  mul_pos (Real.exp_pos _) (restDensity_pos _ _ _ _ _ _ _)

theorem continuous_overWeight {F : (Link4D Nf → SU2Group) → ℝ} (hF : Continuous F) (α₁ α₂ β : ℝ)
    (L : ℕ) (V : Link4D Nc → SU2Group) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ overWeight F α₁ α₂ β L V x := by
  have h1 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ F (fieldOf x) := by
    have h := hF.comp (continuous_fieldOf (Nf := Nf) (Nc := Nc))
    exact h
  have h2 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ Real.exp (-(β / 2 * F (fieldOf x))) :=
    Real.continuous_exp.comp (continuous_const.mul h1).neg
  have h0 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ ((fieldOf x, V), framesOf x) :=
    (continuous_fieldOf.prodMk continuous_const).prodMk continuous_framesOf
  have h3 := (continuous_frameDensity_joint (cubeLinks L) (α₂ * β / (2 * (L : ℝ) ^ 2))
    (α₁ * β / 4) L (blockWeight L)).comp h0
  have h4 := h2.mul h3
  exact h4

/-- **(2) `overWeight_compare`.** The weights of two points with the same variables off the inner
    ones of a window. -/
theorem overWeight_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    (F : (Link4D Nf → SU2Group) → ℝ) {α₁ α₂ β ε : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hβ : 0 ≤ β)
    (hε0 : 0 < ε) (hε₁ : α₁ * β / 4 * ε ≤ 1) {y₀ : Site4D Nc} {m : ℕ}
    (hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (V : Link4D Nc → SU2Group) {x x' : StepCell Nf Nc → SU2Group}
    (hx : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) :
    overWeight F α₁ α₂ β L V x' ≤ (Real.exp 1 / smallBall ε) ^ (4 * (windowSites y₀ m).card) *
      (Real.exp 1 / smallBall ε ^ (readFrames Nf L (windowSites y₀ m)).card) *
        Real.exp (β / 2 * overEnergy F α₁ α₂ L V y₀ m x -
          β / 2 * overEnergy F α₁ α₂ L V y₀ m x') * overWeight F α₁ α₂ β L V x := by
  have h3 := restDensity_compare hL hNf hNc h₁ h₂ hβ hε0 hε₁ hε₂ V (stepAgree_of_off y₀ hx)
  obtain ⟨K, hK⟩ : ∃ K, K = (Real.exp 1 / smallBall ε) ^ (4 * (windowSites y₀ m).card) *
    (Real.exp 1 / smallBall ε ^ (readFrames Nf L (windowSites y₀ m)).card) := ⟨_, rfl⟩
  rw [← hK] at h3 ⊢
  unfold overWeight overEnergy
  obtain ⟨D, hD⟩ : ∃ D, D = restDensity α₁ α₂ β L V (fieldOf x) (framesOf x) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = restDensity α₁ α₂ β L V (fieldOf x') (framesOf x') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ y ∈ windowSites y₀ m,
    siteRest α₁ α₂ L (fieldOf x) (framesOf x) V y := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = ∑ y ∈ windowSites y₀ m,
    siteRest α₁ α₂ L (fieldOf x') (framesOf x') V y := ⟨_, rfl⟩
  rw [← hD, ← hD', ← hq, ← hq'] at h3
  rw [← hD, ← hD', ← hq, ← hq']
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(β / 2 * F (fieldOf x')))).le
  refine h4.trans (le_of_eq ?_)
  have e1 : Real.exp (β / 2 * (F (fieldOf x) + q) - β / 2 * (F (fieldOf x') + q')) *
      Real.exp (-(β / 2 * F (fieldOf x))) =
        Real.exp (-(β / 2 * F (fieldOf x'))) * Real.exp (β / 2 * (q - q')) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (-(K * D)) * e1

end Weight

/-! ## Section 3. The pairs that can save over an action against clean competitors -/

section Save

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- **(3) `SquareIn`.** A square of the lattice with its four corners in a set of sites. -/
def SquareIn (A : Set (Site4D Nf)) (p : Site4D Nf × Fin 4 × Fin 4) : Prop :=
  p.2.1 ≠ p.2.2 ∧ p.1 ∈ A ∧ shiftSite4D p.1 p.2.1 ∈ A ∧ shiftSite4D p.1 p.2.2 ∈ A ∧
    shiftSite4D (shiftSite4D p.1 p.2.1) p.2.2 ∈ A

/-- **(3) `strictClean`.** The points whose products round all squares of a set of sites are
    strictly nearer to the unit than `s`. -/
def strictClean (Nc : Fin 4 → ℕ) (s : ℝ) (A : Set (Site4D Nf)) :
    Set (StepCell Nf Nc → SU2Group) :=
  {x | ∀ p, SquareIn A p → offOne quatHom (loop (fieldOf x) p.1 p.2.1 p.2.2) < s}

theorem cleanOn_of_strictClean {s : ℝ} {A : Set (Site4D Nf)} {x : StepCell Nf Nc → SU2Group}
    (h : x ∈ strictClean Nc s A) : CleanOn (offOne quatHom) s A (fieldOf x) :=
  fun y μ ν hμν h1 h2 h3 h4 ↦ (h (y, μ, ν) ⟨hμν, h1, h2, h3, h4⟩).le

theorem continuous_offOne_loop (y : Site4D Nf) (μ ν : Fin 4) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ offOne quatHom (loop (fieldOf x) y μ ν) := by
  have h1 : ∀ e : Link4D Nf, Continuous fun x : StepCell Nf Nc → SU2Group ↦ x (Sum.inl e) :=
    fun e ↦ continuous_apply _
  have h2 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ loop (fieldOf x) y μ ν := by
    have h := (((h1 (y, μ)).mul (h1 (shiftSite4D y μ, ν))).mul
      (h1 (shiftSite4D y ν, μ)).inv).mul (h1 (y, ν)).inv
    exact h
  have h3 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ quat (loop (fieldOf x) y μ ν) - 1 :=
    (continuous_quat.comp h2).sub continuous_const
  have h4 := h3.norm
  exact h4

theorem isOpen_strictClean [∀ μ, NeZero (Nf μ)] (s : ℝ) (A : Set (Site4D Nf)) :
    IsOpen (strictClean Nc s A) := by
  have h1 : strictClean Nc s A = ⋂ p : Site4D Nf × Fin 4 × Fin 4,
      {x | SquareIn A p → offOne quatHom (loop (fieldOf x) p.1 p.2.1 p.2.2) < s} := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [h1]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  by_cases hp : SquareIn A p
  · have h2 : {x : StepCell Nf Nc → SU2Group | SquareIn A p →
        offOne quatHom (loop (fieldOf x) p.1 p.2.1 p.2.2) < s} =
          {x | offOne quatHom (loop (fieldOf x) p.1 p.2.1 p.2.2) < s} := by
      ext x
      exact ⟨fun h ↦ h hp, fun h _ ↦ h⟩
    rw [h2]
    exact isOpen_lt (continuous_offOne_loop p.1 p.2.1 p.2.2) continuous_const
  · have h2 : {x : StepCell Nf Nc → SU2Group | SquareIn A p →
        offOne quatHom (loop (fieldOf x) p.1 p.2.1 p.2.2) < s} = Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ h ↦ absurd h hp⟩
    rw [h2]
    exact isOpen_univ

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nc μ)] in
theorem siteRest_eq_sub (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    siteRest α₁ α₂ L U r V y = siteEnergy α₁ α₂ L U r V y - siteEnergy 0 0 L U r V y := by
  unfold siteRest siteEnergy
  ring

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_overEnergy {F : (Link4D Nf → SU2Group) → ℝ} (hF : Continuous F) (α₁ α₂ : ℝ)
    (L : ℕ) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (m : ℕ) :
    Continuous (overEnergy (Nf := Nf) F α₁ α₂ L V y₀ m) := by
  have h1 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ F (fieldOf x) := by
    have h := hF.comp (continuous_fieldOf (Nf := Nf) (Nc := Nc))
    exact h
  have h2 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ ∑ y ∈ windowSites y₀ m,
      siteRest α₁ α₂ L (fieldOf x) (framesOf x) V y := by
    refine continuous_finsetSum _ fun y _ ↦ ?_
    have h := (continuous_siteEnergy (Nf := Nf) α₁ α₂ L V y).sub
      (continuous_siteEnergy (Nf := Nf) 0 0 L V y)
    refine h.congr fun x ↦ ?_
    exact (siteRest_eq_sub α₁ α₂ L (fieldOf x) (framesOf x) V y).symm
  have h3 := h1.add h2
  exact h3

/-- **(3) `saveOver`.** The values of all links and frames whose pair can save more than `δ` over an
    action by a change inside the window whose new field is strictly `s`-clean in the box of the
    window. -/
def saveOver (F : (Link4D Nf → SU2Group) → ℝ) (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m T : ℕ)
    (s δ : ℝ) (V : Link4D Nc → SU2Group) : Set (StepCell Nf Nc → SU2Group) :=
  {x | ∃ x' : StepCell Nf Nc → SU2Group, (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) ∧
    x' ∈ strictClean Nc s (placeBox (blockBase L y₀) 0 (T + 1)) ∧
      overEnergy F α₁ α₂ L V y₀ m x' + δ < overEnergy F α₁ α₂ L V y₀ m x}

/-- A set of points that some change out of a family of continuous ones brings into an open set, at
    a lower value of a continuous function, is open. -/
theorem isOpen_exists_change {X ι : Type*} [TopologicalSpace X] (M : ι → X → X)
    (hM : ∀ w, Continuous (M w)) {A : Set X} (hA : IsOpen A) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsOpen {x | ∃ w, M w x ∈ A ∧ f (M w x) < g x} := by
  have h : {x | ∃ w, M w x ∈ A ∧ f (M w x) < g x} = ⋃ w, (M w ⁻¹' A) ∩ {x | f (M w x) < g x} := by
    ext x
    rw [Set.mem_iUnion]
    exact Iff.rfl
  rw [h]
  exact isOpen_iUnion fun w ↦ (hA.preimage (hM w)).inter (isOpen_lt (hf.comp (hM w)) hg)

/-- **(3) `isOpen_saveOver`.** To be able to save more than `δ` against strictly clean fields is an
    open condition. -/
theorem isOpen_saveOver {F : (Link4D Nf → SU2Group) → ℝ} (hF : Continuous F) (α₁ α₂ : ℝ) (L : ℕ)
    (y₀ : Site4D Nc) (m T : ℕ) (s δ : ℝ) (V : Link4D Nc → SU2Group) :
    IsOpen (saveOver F α₁ α₂ L y₀ m T s δ V) := by
  classical
  have hWc := continuous_overEnergy hF α₁ α₂ L V y₀ m
  -- the values `w` of the inner variables put into `x`
  obtain ⟨M, hM, hM'⟩ : ∃ M : (StepCell Nf Nc → SU2Group) → (StepCell Nf Nc → SU2Group) →
      StepCell Nf Nc → SU2Group, (∀ w x, ∀ i ∈ innerCells Nf L y₀ m, M w x i = w i) ∧
        ∀ w x, ∀ i ∉ innerCells Nf L y₀ m, M w x i = x i :=
    ⟨fun w x i ↦ if i ∈ innerCells Nf L y₀ m then w i else x i,
      fun w x i hi ↦ ite_eq_left hi, fun w x i hi ↦ ite_eq_right hi⟩
  have hMc : ∀ w, Continuous (M w) := fun w ↦ continuous_pi fun i ↦ by
    by_cases hi : i ∈ innerCells Nf L y₀ m
    · rw [funext fun x ↦ hM w x i hi]
      exact continuous_const
    · rw [funext fun x ↦ hM' w x i hi]
      exact continuous_apply i
  have h2 : saveOver F α₁ α₂ L y₀ m T s δ V =
      {x | ∃ w, M w x ∈ strictClean Nc s (placeBox (blockBase L y₀) 0 (T + 1)) ∧
        overEnergy F α₁ α₂ L V y₀ m (M w x) + δ < overEnergy F α₁ α₂ L V y₀ m x} := by
    refine Set.ext fun x ↦ ⟨?_, ?_⟩
    · rintro ⟨x', h3, h4, h5⟩
      have h6 : M x' x = x' := funext fun i ↦ by
        by_cases hi : i ∈ innerCells Nf L y₀ m
        · exact hM _ x i hi
        · rw [hM' _ x i hi, h3 i hi]
      refine ⟨x', ?_⟩
      rw [h6]
      exact ⟨h4, h5⟩
    · rintro ⟨w, h3, h4⟩
      exact ⟨M w x, fun i hi ↦ hM' w x i hi, h3, h4⟩
  have h3 := isOpen_exists_change M hMc
    (isOpen_strictClean (Nc := Nc) s (placeBox (blockBase (Nf := Nf) L y₀) 0 (T + 1)))
    (f := fun x ↦ overEnergy F α₁ α₂ L V y₀ m x + δ) (g := overEnergy F α₁ α₂ L V y₀ m)
    (hWc.add continuous_const) hWc
  rw [h2]
  exact h3

/-- **(3) `mem_saveOver`.** A pair that can save more than `δ` against `s`-clean fields lies in the
    open set of every larger number of cleanness. -/
theorem mem_saveOver {F : (Link4D Nf → SU2Group) → ℝ} {α₁ α₂ : ℝ} {y₀ : Site4D Nc} {m T : ℕ}
    (hm : ∀ μ, m + 4 ≤ Nc μ) {s s' δ : ℝ} (hs : s < s') {V : Link4D Nc → SU2Group}
    {x : StepCell Nf Nc → SU2Group}
    (h : ¬ CannotSaveOver F α₁ α₂ L y₀ m T s δ (fieldOf x) (framesOf x) V) :
    x ∈ saveOver F α₁ α₂ L y₀ m T s' δ V := by
  by_contra hno
  refine h fun U' r' h1 h2 h3 ↦ ?_
  by_contra h4
  refine hno ⟨Sum.elim U' r', ?_, ?_, ?_⟩
  · rintro (⟨z, μ⟩ | ⟨y, z⟩) hi
    · exact h1 z μ fun c hc h5 ↦ hi (mem_innerCells.mpr ⟨c, hc, h5⟩)
    · exact h2 y (fun c hc h5 ↦ hi (mem_innerCells.mpr ⟨c, hc, h5⟩)) z
  · intro p hp
    exact (h3 p.1 p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).trans_lt hs
  · unfold overEnergy
    rw [sum_windowSites hm, sum_windowSites hm]
    exact not_le.mp h4

end Save

/-! ## Section 4. The energies near a clean point -/

section Moves

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- A fine site whose block is a place of a window lies in the box of the window. -/
theorem mem_place_of_block (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {y₀ : Site4D Nc} {i j : ℕ} {c : Fin 4 → ℕ} (hc : c ∈ Win i j) {z : Site4D Nf}
    (h : (coarseOf L z : Site4D Nc) = pt y₀ c) :
    z ∈ placeBox (blockBase L y₀) (L * i) (L * (j + 1)) := by
  have h1 := eq_pt_of_coarseOf hNf y₀ c (z := z) fun μ ↦ congrFun h μ
  have h2 : (pt (blockBase L y₀) fun μ ↦ L * c μ + (z μ).val % L) ∈
      placeBox (blockBase (Nf := Nf) L y₀) (L * i) (L * (j + 1)) := by
    refine pt_mem_place fun μ ↦ ?_
    have h3 := mem_win.mp hc μ
    have h4 := Nat.mod_lt (z μ).val hL
    have h5 := Nat.mul_le_mul_left L h3.1
    have h6 := Nat.mul_le_mul_left L h3.2
    have h7 := Nat.mul_succ L j
    refine ⟨h5.trans (Nat.le_add_right _ _), ?_⟩
    rw [Nat.succ_eq_add_one] at h7
    omega
  rw [← h1] at h2
  exact h2

/-- The links of two points whose inner variables are near. -/
theorem links_move_le {ε : ℝ} {y₀ : Site4D Nc} {m : ℕ} {x x' : StepCell Nf Nc → SU2Group}
    (h : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i)
    (hn : ∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) (e : Link4D Nf) :
    ‖quat (fieldOf x e) - quat (fieldOf x' e)‖ ≤ √ε := by
  rw [norm_sub_rev]
  by_cases he : (Sum.inl e : StepCell Nf Nc) ∈ innerCells Nf L y₀ m
  · exact norm_sub_le_of_near (hn _ (mem_readCells_link.mpr (mem_innerCells.mp he)))
  · have h4 : fieldOf x' e = fieldOf x e := h _ he
    rw [h4, sub_self, norm_zero]
    exact Real.sqrt_nonneg _

/-- **(4) `windowRest_move_le`.** The rests of the energies of a window when the inner variables
    that they read move to near elements. -/
theorem windowRest_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {α₁ α₂ ε : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (m : ℕ)
    {x x' : StepCell Nf Nc → SU2Group} (h : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i)
    (hn : ∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) :
    ∑ y ∈ windowSites y₀ m, siteRest α₁ α₂ L (fieldOf x') (framesOf x') V y ≤
      ∑ y ∈ windowSites y₀ m, siteRest α₁ α₂ L (fieldOf x) (framesOf x) V y +
        (windowSites y₀ m).card * ((24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √ε) := by
  refine le_of_all_multiples (a := ∑ y ∈ windowSites y₀ m, blockPlaq L (fieldOf x') y)
    (c := ∑ y ∈ windowSites y₀ m, blockPlaq L (fieldOf x) y +
      (windowSites y₀ m).card * (256 * (L : ℝ) ^ 4 * √ε)) fun t ht ↦ ?_
  have h3 := windowEnergy_move_le hL hNf hNc (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) V y₀ m h hn
  have h4 : ∀ x : StepCell Nf Nc → SU2Group, ∑ y ∈ windowSites y₀ m,
      siteEnergy (t * α₁) (t * α₂) L (fieldOf x) (framesOf x) V y =
        ∑ y ∈ windowSites y₀ m, blockPlaq L (fieldOf x) y +
          t * ∑ y ∈ windowSites y₀ m, siteRest α₁ α₂ L (fieldOf x) (framesOf x) V y := fun x ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ siteEnergy_multiple t α₁ α₂ L _ _ V y
  rw [h4, h4] at h3
  refine h3.trans (le_of_eq ?_)
  ring

/-- **(4) `clean_of_near`.** A field near a clean one is clean at a slightly larger number. -/
theorem clean_of_near {N : Fin 4 → ℕ} {U U' : Link4D N → SU2Group} {s d t : ℝ}
    {A : Set (Site4D N)} (hU : CleanOn (offOne quatHom) s A U)
    (h : ∀ e, ‖quat (U e) - quat (U' e)‖ ≤ d) (ht : s + 4 * d ≤ t) :
    CleanOn (offOne quatHom) t A U' := by
  intro y μ ν hμν h1 h2 h3 h4
  have h5 : ‖quat (loop U y μ ν) - 1‖ ≤ s := hU y μ ν hμν h1 h2 h3 h4
  have h6 := norm_loop_sub_le h y μ ν
  have h7 := norm_sub_le_norm_sub_add_norm_sub (quat (loop U' y μ ν)) (quat (loop U y μ ν)) 1
  rw [norm_sub_rev (quat (loop U' y μ ν)) (quat (loop U y μ ν))] at h7
  change ‖quat (loop U' y μ ν) - 1‖ ≤ t
  linarith only [h5, h6, h7, ht]

/-- **(4) `overEnergy_move_le`.** THE ENERGY OF A STEP OVER AN ACTION NEAR A CLEAN POINT. If the
    action has a slope at clean fields and the field of `x` is `s`-clean in the box of the window,
    then the energy rises by little when the inner variables of the window move to near elements. -/
theorem overEnergy_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {F : (Link4D Nf → SU2Group) → ℝ} {t s H E ε : ℝ} {R T : ℕ} (hF : SlopeAtClean F t H E R T)
    {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) {m : ℕ}
    (hm0 : 0 < m) (hR : R ≤ L * 2) (hT : L * m + R ≤ T) (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hst : s + 4 * √ε ≤ t) {x x' : StepCell Nf Nc → SU2Group}
    (hx : CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) (fieldOf x))
    (h : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i)
    (hn : ∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) :
    overEnergy F α₁ α₂ L V y₀ m x' ≤ overEnergy F α₁ α₂ L V y₀ m x +
      (H * (t * √ε) * ((L * m : ℕ) : ℝ) ^ 4 + E +
        (windowSites y₀ m).card * ((24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √ε)) := by
  have hq : 0 < √ε := Real.sqrt_pos.mpr hε
  have h3 := links_move_le (L := L) h hn
  have h4 : CleanOn (offOne quatHom) t (placeBox (blockBase L y₀) 0 (T + 1)) (fieldOf x) :=
    fun y μ ν hμν m1 m2 m3 m4 ↦ (hx y μ ν hμν m1 m2 m3 m4).trans (by linarith only [hst, hq])
  have h5 := clean_of_near hx h3 hst
  have h6 : ∀ z ν, fieldOf x' (z, ν) ≠ fieldOf x (z, ν) →
      z ∈ placeBox (blockBase L y₀) (L * 2) (L * m) := by
    intro z ν hne
    have h7 : (Sum.inl (z, ν) : StepCell Nf Nc) ∈ innerCells Nf L y₀ m := by
      by_contra hi
      exact hne (h _ hi)
    obtain ⟨c, hc, h8⟩ := mem_innerCells.mp h7
    have h9 := mem_place_of_block hL hNf hc h8
    rw [Nat.sub_add_cancel hm0] at h9
    exact h9
  have h7 := hF (blockBase L y₀) (L * 2) (L * m) (fieldOf x) (fieldOf x') (√ε) hR hT h4 h5 h6 hq
    (by linarith only [hst, hs0, hq]) h3
  have h8 := neg_le_abs (F (fieldOf x) - F (fieldOf x'))
  have h9 := windowRest_move_le hL hNf hNc h₁ h₂ V y₀ m h hn
  unfold overEnergy
  linarith only [h7, h8, h9]

end Moves

/-! ## Section 5. The chance that a pair can save over an action, at every outside -/

section Chance

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(5) `chance_of_can_save_over`.** An event whose pairs can all save `δ` over an action, against
    fields that are strictly `s`-clean in the box of the window, is rare at every outside, for a
    small `ε`. The action is continuous and has a slope at the fields that are `t`-clean, for `t`
    above `s + 4 √ε`. -/
theorem chance_of_can_save_over {L : ℕ} {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {m : ℕ} (hm0 : 0 < m) (hm : ∀ μ, m + 4 ≤ Nc μ)
    {F : (Link4D Nf → SU2Group) → ℝ} (hFc : Continuous F) {t s H E' : ℝ} {R T : ℕ}
    (hF : SlopeAtClean F t H E' R T) (hR : R ≤ L * 2) (hT : L * m + R ≤ T)
    {β δ ε b : ℝ} (hβ : 0 ≤ β) (hε0 : 0 < ε) (hs0 : 0 ≤ s) (hst : s + 4 * √ε ≤ t)
    (hε₁ : α₁ * β / 4 * ε ≤ 1) (hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (hε₃ : β / 2 * (H * (t * √ε) * ((L * m : ℕ) : ℝ) ^ 4 + E' +
      (windowSites y₀ m).card * ((24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (V : Link4D Nc → SU2Group) {h : (StepCell Nf Nc → SU2Group) → ℝ} (hhm : Measurable h)
    (h0 : ∀ x, 0 < h x) (hb : ∀ x x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x)
    {S : Finset (StepCell Nf Nc)} (hS : innerCells Nf L y₀ m ⊆ S)
    {A : Set (StepCell Nf Nc → SU2Group)} (hA : A ⊆ saveOver F α₁ α₂ L y₀ m T s δ V)
    (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, A.indicator (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β L V x))
        ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal ((Real.exp b * ((Real.exp 1 / smallBall ε) ^ (4 * (windowSites y₀ m).card) *
        (Real.exp 1 / smallBall ε ^ (readFrames Nf L (windowSites y₀ m)).card))) ^ 2 *
          Real.exp (2 - β / 2 * δ) / smallBall ε ^ (readCells Nf L y₀ m).card) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β L V x))
          ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have hs := smallBall_pos hε0
  have hNc : ∀ μ, 4 ≤ Nc μ := fun μ ↦ by
    have h3 := hm μ
    omega
  have hβ2 : 0 ≤ β / 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = (Real.exp 1 / smallBall ε) ^ (4 * (windowSites y₀ m).card) *
      (Real.exp 1 / smallBall ε ^ (readFrames Nf L (windowSites y₀ m)).card) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  have hWc := continuous_overEnergy hFc α₁ α₂ L V y₀ m
  obtain ⟨W, hW⟩ : ∃ W : (StepCell Nf Nc → SU2Group) → ℝ, ∀ x, W x =
      β / 2 * overEnergy F α₁ α₂ L V y₀ m x := ⟨_, fun _ ↦ rfl⟩
  have hWm : Measurable fun x : StepCell Nf Nc → SU2Group ↦ h x * overWeight F α₁ α₂ β L V x :=
    hhm.mul (continuous_overWeight hFc α₁ α₂ β L V).measurable
  have hω : ∀ x : StepCell Nf Nc → SU2Group, 0 < h x * overWeight F α₁ α₂ β L V x := fun x ↦
    mul_pos (h0 x) (overWeight_pos F α₁ α₂ β L V x)
  -- the energy has a least value
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hWc.continuousOn
  have hB : ∀ x, W z ≤ W x := fun x ↦ by
    rw [hW, hW]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hz x (Set.mem_univ x)) hβ2
  have h1 : ∀ x x' : StepCell Nf Nc → SU2Group, (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) →
      h x' * overWeight F α₁ α₂ β L V x' ≤
        Real.exp b * K * Real.exp (W x - W x') * (h x * overWeight F α₁ α₂ β L V x) := by
    intro x x' hx
    have h3 := overWeight_compare hL hNf hNc F h₁ h₂ hβ hε0 hε₁ hε₂ V hx
    rw [← hK, ← hW, ← hW] at h3
    have h4 := mul_le_mul (hb x x' hx) h3 (overWeight_pos F α₁ α₂ β L V x').le
      (mul_pos (Real.exp_pos b) (h0 x)).le
    refine h4.trans (le_of_eq ?_)
    ring
  have h2 : ∀ x ∈ {x : StepCell Nf Nc → SU2Group | CleanOn (offOne quatHom) s
      (placeBox (blockBase L y₀) 0 (T + 1)) (fieldOf x)}, ∀ x' : StepCell Nf Nc → SU2Group,
        (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) →
          (∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) → W x' ≤ W x + 1 := by
    intro x hxc x' hx hn
    have h4 := mul_le_mul_of_nonneg_left (overEnergy_move_le hL hNf hNc hF h₁ h₂ V y₀ hm0 hR hT hε0
      hs0 hst hxc hx hn) hβ2
    rw [mul_add, ← hW, ← hW] at h4
    linarith only [h4, hε₃]
  have h3 : ∀ x ∈ saveOver F α₁ α₂ L y₀ m T s δ V, ∃ x' ∈ {x : StepCell Nf Nc → SU2Group |
      CleanOn (offOne quatHom) s (placeBox (blockBase L y₀) 0 (T + 1)) (fieldOf x)},
        (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) ∧ W x' + β / 2 * δ ≤ W x := by
    rintro x ⟨x', h4, h5, h6⟩
    refine ⟨x', cleanOn_of_strictClean h5, h4, ?_⟩
    have h7 := mul_le_mul_of_nonneg_left h6.le hβ2
    rw [mul_add, ← hW, ← hW] at h7
    exact h7
  have h4 := chance_of_saving_good_on (readCells_subset L y₀ m) hS hWm hω
    (mul_pos (Real.exp_pos b) hK0) hε0 hB h1 h2
      (isOpen_saveOver hFc α₁ α₂ L y₀ m T s δ V).measurableSet h3 x₀
  rw [← hK]
  refine le_trans ?_ h4
  exact lmarginal_mono (fun x ↦ Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x) x₀

/-- **(5) `saveNumber`.** The inverse of the size of the moves round a clean competitor under which
    the weight of a step over an action changes by an absolute factor. -/
def saveNumber (α₁ α₂ H t β : ℝ) (m L : ℕ) : ℝ :=
  β * (1 + H * t + 24 * α₁ + 5184 * α₂) * ((m : ℝ) ^ 4 * (L : ℝ) ^ 4)

/-- **(5) `chance_of_saveOver`.** THE CHANCE THAT A PAIR CAN SAVE OVER AN ACTION, AT EVERY OUTSIDE.
    The inner variables of the window are free, and any others with them (the set `S`), all the rest
    is held at any `x₀`, and a positive factor `h` of the other parts of a longer chain changes by
    at most `exp b` when the inner variables move. The action `F` is continuous, with a slope `H t`
    at the fields that are `t`-clean in the box of the window, up to an error of at most `1 / β`.
    Then an event whose pairs can all save more than `δ` against fields that are strictly `s`-clean
    there has a chance of at most `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)`, for every
    natural number `M` above four times `saveNumber`. -/
theorem chance_of_saveOver {L : ℕ} {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {m M : ℕ} (hm0 : 0 < m)
    (hm : ∀ μ, m + 4 ≤ Nc μ) {F : (Link4D Nf → SU2Group) → ℝ} (hFc : Continuous F)
    {t s H E' : ℝ} {R T : ℕ} (hF : SlopeAtClean F t H E' R T) (hR : R ≤ L * 2)
    (hT : L * m + R ≤ T) (hH : 0 ≤ H)
    (ht : 0 ≤ t) {β δ b : ℝ} (hβ : 1 ≤ β) (hs0 : 0 ≤ s) (hE' : β * E' ≤ 1)
    (hst : 4 ≤ (t - s) * saveNumber α₁ α₂ H t β m L) (hM : 4 * saveNumber α₁ α₂ H t β m L < M)
    (V : Link4D Nc → SU2Group) {h : (StepCell Nf Nc → SU2Group) → ℝ} (hhm : Measurable h)
    (h0 : ∀ x, 0 < h x) (hb : ∀ x x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x)
    {S : Finset (StepCell Nf Nc)} (hS : innerCells Nf L y₀ m ⊆ S)
    {A : Set (StepCell Nf Nc → SU2Group)} (hA : A ⊆ saveOver F α₁ α₂ L y₀ m T s δ V)
    (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, A.indicator (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β L V x))
        ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (Real.exp (2 * b + 12 * (m : ℝ) ^ 4 - β / 2 * δ) *
        (M : ℝ) ^ (2040 * (m ^ 4 * L ^ 4))) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * overWeight F α₁ α₂ β L V x))
          ∂fun _ ↦ probHaar SU2Group) x₀ := by
  -- the size of the moves
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + H * t + 24 * α₁ + 5184 * α₂ := ⟨_, rfl⟩
  have hHt : 0 ≤ H * t := mul_nonneg hH ht
  have hB1 : 1 ≤ B := by
    rw [hB]
    linarith only [hHt, h₁, h₂]
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hm0)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have hβ0 : 0 < β := one_pos.trans_le hβ
  obtain ⟨w, hw⟩ : ∃ w, w = (m : ℝ) ^ 4 * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by
    rw [hw]
    exact one_le_mul_of_one_le_of_one_le hm1 hL4
  have hw0 : 0 ≤ w := zero_le_one.trans hw1
  obtain ⟨X, hX⟩ : ∃ X, X = β * B * w := ⟨_, rfl⟩
  have hX' : saveNumber α₁ α₂ H t β m L = X := by
    rw [hX, hB, hw]
    rfl
  rw [hX'] at hst hM
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hβ hB1) hw1
  have hX0 : 0 < X := one_pos.trans_le hX1
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / X := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hXη : X * η = 1 := by
    rw [hη, mul_one_div, div_self hX0.ne']
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact (div_le_one hX0).mpr hX1
  have hsq : √(η ^ 2) = η := Real.sqrt_sq hη0.le
  have hcard : ((windowSites y₀ m).card : ℝ) ≤ (m : ℝ) ^ 4 := by
    exact_mod_cast card_windowSites_le y₀ m
  have hc0 : (0 : ℝ) ≤ (windowSites y₀ m).card := Nat.cast_nonneg _
  -- every part of `B` times `β w η` is at most one
  have hpart : ∀ a, 0 ≤ a → a ≤ B → β * a * w * η ≤ 1 := fun a _ ha ↦ by
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hβ0.le) hw0) hη0.le
    rw [← hX, hXη] at h3
    exact h3
  have hst' : s + 4 * √(η ^ 2) ≤ t := by
    rw [hsq]
    have h3 := mul_le_mul_of_nonneg_right hst hη0.le
    rw [mul_assoc, hXη, mul_one] at h3
    linarith only [h3]
  have hε₁ : α₁ * β / 4 * η ^ 2 ≤ 1 := by
    have h3 := hpart α₁ h₁ (by rw [hB]; linarith only [hHt, h₁, h₂])
    have h4 : 0 ≤ β * α₁ * η := mul_nonneg (mul_nonneg hβ0.le h₁) hη0.le
    have h5 : β * α₁ * η ≤ β * α₁ * w * η := by
      have h6 := mul_le_mul_of_nonneg_left hw1 h4
      linarith only [h6]
    have h6 : β * α₁ * η * η ≤ β * α₁ * η := mul_le_of_le_one_right h4 hη1
    have h7 : α₁ * β / 4 * η ^ 2 = β * α₁ * η * η / 4 := by ring
    rw [h7]
    linarith only [h3, h4, h5, h6]
  have hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    rw [hsq]
    have h3 : α₂ * β / (2 * (L : ℝ) ^ 2) ≤ α₂ * β / 2 := by
      refine div_le_div_of_nonneg_left (mul_nonneg h₂ hβ0.le) (by norm_num) ?_
      have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      linarith only [h4]
    have h4 : α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * η) ≤
        α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : 0 ≤ α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) := by positivity
    have h6 := hpart (5184 * α₂) (by positivity) (by rw [hB]; linarith only [hHt, h₁, h₂])
    have h7 := mul_le_mul_of_nonneg_left h4 hc0
    have h8 := mul_le_mul_of_nonneg_right hcard h5
    have h9 : (m : ℝ) ^ 4 * (α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η)) =
        3 / 8 * (β * (5184 * α₂) * w * η) := by
      rw [hw]
      ring
    linarith only [h6, h7, h8, h9]
  have hε₃ : β / 2 * (H * (t * √(η ^ 2)) * ((L * m : ℕ) : ℝ) ^ 4 + E' +
      (windowSites y₀ m).card * ((24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    rw [hsq]
    have h3 := hpart (H * t + (24 * α₁ + 5184 * α₂)) (by positivity)
      (by rw [hB]; linarith only)
    have h4 : 0 ≤ (24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η := by positivity
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard h4) hβ0.le
    have h6 : β * (H * (t * η) * ((L * m : ℕ) : ℝ) ^ 4) +
        β * ((m : ℝ) ^ 4 * ((24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η)) =
          β * (H * t + (24 * α₁ + 5184 * α₂)) * w * η := by
      rw [hw, Nat.cast_mul]
      ring
    linarith only [h3, h5, h6, hE']
  -- the chance
  refine (chance_of_can_save_over h₁ h₂ hL hNf y₀ hm0 hm hFc hF hR hT hβ0.le (pow_pos hη0 2) hs0
    hst' hε₁ hε₂ hε₃ V hhm h0 hb hS hA x₀).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMη : 16 < η ^ 2 * (M : ℝ) ^ 2 := by
    have h3 : 4 < η * M := by
      have h4 := mul_lt_mul_of_pos_left hM hη0
      have h5 : η * (4 * X) = 4 := by
        rw [mul_comm η, mul_assoc, hXη, mul_one]
      rw [h5] at h4
      exact h4
    have h4 := mul_lt_mul'' h3 h3 (by norm_num) (by norm_num)
    linarith only [h4]
  have h3 := front_le (b := b) (D := β / 2 * δ) (smallBall_pos (pow_pos hη0 2))
    (smallBall_le_one (η ^ 2)) hM0 (smallBall_ge (Nat.cast_pos.mp hM0) hMη)
    (Nat.one_le_pow 4 m hm0) (Nat.one_le_pow 4 L hL) (card_windowSites_le y₀ m)
    (card_readFrames_le hL hNf y₀ m) (card_readCells_le hL hNf y₀ m)
  rw [Nat.cast_pow] at h3
  exact h3

end Chance

end

end Aperanton.TheChanceThatAPairCanSaveOverTheActionOfALevelIsSmallAtEveryOutside4D
