/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
/-!
# The energy inside a window of a block step is small except with a small chance, at every outside

Namespace
`Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D`.

## What it binds

`stepWeight` and `stepWeight_compare`, the weight of a fine field and the frames of one block step
of SU(2) against its energies (the module
`TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D`); `CannotSave`
and `window_energy_le`, the energy inside a window of a pair that cannot save (the module
`TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D`); `smallBall_ge`,
the probability of a small ball of SU(2) (root 2967); Mathlib's integrals `∫⋯∫⁻_S` over some of the
coordinates of a product, the others being held.

## What it proves

1. `chance_of_saving`, `chance_of_saving_on`: AN EVENT WHOSE POINTS CAN ALL SAVE IS RARE, in a
   product of copies of SU(2) over any index set. The weight is `exp (- H)` up to a factor `K` when
   the coordinates of a finite set `S` move; `H` rises by at most one when the coordinates of a part
   `Q` of `S` move to near elements and the others of `S` in any way; every point of the event can
   lower `H` by `D` inside `S`. Then the event has a chance of at most `K ^ 2 exp (2 - D)` over the
   probability of the near elements to the power of the number of `Q`, over any set of free
   coordinates that holds `S`, and at every value of the others.
2. `StepCell`, `innerCells`, `readCells`: the variables of a step over a held coarse field, the fine
   links and the frames; the inner ones of a window, and those of them that the energies of the
   window read, at most `85 (m L) ^ 4` (`card_readCells_le`). `stepAgree_of_off`: two points with
   the same variables off the inner ones agree at every coarse site off the window.
3. `continuous_siteEnergy`, `continuous_stepWeight`: the energies and the weight are continuous.
4. `chance_of_window_energy`: THE CHANCE OF A LARGE ENERGY INSIDE A WINDOW, AT EVERY OUTSIDE. For
   all positive `α₁`, `α₂` there are `C` and `θ < 1`, for all steps, tori and couplings: over every
   coarse field with plaquettes of at most `t` in a window of `m` coarse places a side, with any set
   of free links and frames that holds the inner ones and any values of the others, the energy
   `12 k` places inside the wall is at most `C (t ^ 2 m ^ 4 + δ) + C θ ^ k m ^ 4 L ^ 4`, except with
   a chance of at most `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 (m L) ^ 4)`.

## The proof

A pair with an energy above the bound of `window_energy_le` can save `δ` by a change inside the
window. The weight of the step is `exp (- β / 2 · energy)` up to counted normalisations, so the mass
of such pairs is at most that of the pairs near one of nearly least energy, times `exp (- β δ / 2)`
and the counted factors: `4 m ^ 4` for the coarse links, `81 (m L) ^ 4` for the frames that the
window reads, each twice, and `85 (m L) ^ 4` for the inner variables.

## The row

Root 2927 (`su2_rough_chance_le`) has a chance of this kind for one plaquette in a fixed ball under
Wilson's weight, by compactness, with a radius that depends on the size asked for. Here the window
has any number of places, the bound is a formula in `β`, `m`, `L` and `δ`, and the weight is that of
a block step with random frames over any coarse field with small plaquettes. Root 2967 has the
converse direction, a rough coarse plaquette over a clean fine field.

## The constants at the values the hypotheses force

`M` is a natural number above `4 β (128 + 12 α₁ + 2592 α₂) (m L) ^ 4`. AGAINST THE QUANTITY IT
STANDS BESIDE: with `δ = 8160 (m L) ^ 4 log M / β` the chance is at most
`exp (2 b + 12 m ^ 4) M ^ (- 2040 (m L) ^ 4)`, below every power of `β` as `m L` grows and below
`β ^ (- 2040)` at every window; the energy inside is then of the order
`t ^ 2 m ^ 4 + (m L) ^ 4 log β / β` for `k` a number times `log (β L)`, so a plaquette of the fine
field in the middle is of the order `t m ^ 2 + (m L) ^ 2 √(log β / β)`: small as soon as `t` is
small against `m ^ (- 2)` and `β` is large against `(m L) ^ 4 log β`.

## The controls

`t = 0`, `δ = 0`: the bound of the chance is above one. `h = 1`, `b = 0`, `S` all variables: the
chance under the whole weight of the step. `E` empty in `chance_of_saving`: both sides hold with
zero on the left. The forged claim leaves the hypothesis on the coarse plaquettes out: over a coarse
field with plaquettes far from the unit the fine field or the frames pay an energy of the order of
the number of the coarse places, whatever `β` is.

## The field it works towards

The chance of a rough place of a level at every outside, which the orders of the annulus means (root
2371) ask at every level, in the second hypothesis of the end theorem of SU(2) (root 2935). The
factor `h` takes the other parts of a longer chain of steps.

## The names it supplies

`updateFinset_off`; `updateFinset_on`; `near_mass_on`; `chance_of_saving`; `lmarginal_const`;
`chance_of_saving_on`; `StepCell`; `fieldOf`; `framesOf`; `InnerCell`; `innerCells`;
`mem_innerCells`; `readCells`; `mem_readCells_link`; `mem_readCells_frame`; `readCells_subset`;
`windowSites`; `mem_windowSites`; `sum_windowSites`; `card_windowSites_le`; `stepAgree_of_off`;
`card_readFrames_le`; `card_readCells_le`; `continuous_leastCorner`; `continuous_fieldOf`;
`continuous_framesOf`; `continuous_pairOf`; `continuous_blockPlaq`; `continuous_siteNoise`;
`continuous_frameExcess`; `continuous_siteEnergy`; `continuous_stepWeight`; `depthEnergy`;
`continuous_depthEnergy`; `windowEnergy_move_le`; `exists_saving`; `cellWeight`;
`chance_of_can_save`; `front_le`; `chance_of_window_energy`.

## The domain of the statements

Section 1: any index set with a decidable equality, copies of SU(2) with the invariant probability.
Sections 2 to 4: SU(2) in four dimensions; every `J ≥ 1`, every torus with the sides `2 ^ J * Nc μ`,
`m + 4 ≤ Nc μ`, `m ≥ 1`; `α₁`, `α₂` positive, `β ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D



noncomputable section

open MeasureTheory Function
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_one
  along_injective offOne offOne_nonneg cell cell_nonneg)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub quat_inv)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat smallBall smallBall_le_one smallBall_pos continuous_cornerEnergy
  continuous_noise continuous_stepMean continuous_frameDensity_joint smallBall_ge)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (card_win CannotSave window_energy_le)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. An event whose points can all save is rare, in a product of copies of SU(2) -/

section Saving

variable {I : Type*} [DecidableEq I]

theorem updateFinset_off (x₀ : I → SU2Group) (S : Finset I) (z : ∀ _ : S, SU2Group) :
    ∀ i, i ∉ S → updateFinset x₀ S z i = x₀ i := fun i hi ↦ by
  unfold updateFinset
  simp only [hi, ↓reduceDIte]

theorem updateFinset_on (x₀ : I → SU2Group) (S : Finset I) (z : ∀ _ : S, SU2Group) (i : S) :
    updateFinset x₀ S z i = z i := by
  unfold updateFinset
  simp only [i.2, ↓reduceDIte]

omit [DecidableEq I] in
/-- The coordinates of a set `S` that are near given ones at the places of a part `Q` of `S`. -/
theorem near_mass_on {S Q : Finset I} (hQ : Q ⊆ S) (q : I → SU2Group) (ε : ℝ) :
    (Measure.pi fun _ : S ↦ probHaar SU2Group)
      {z : ∀ _ : S, SU2Group | ∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (q i)} =
        ENNReal.ofReal (smallBall ε ^ Q.card) := by
  classical
  have h1 : {z : ∀ _ : S, SU2Group | ∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (q i)} =
      {z | ∀ i ∈ Q.subtype (· ∈ S), z i ∈ nearSet ε (q i)} := by
    ext z
    change (∀ i : S, (i : I) ∈ Q → z i ∈ nearSet ε (q i)) ↔
      ∀ i ∈ Q.subtype (· ∈ S), z i ∈ nearSet ε (q i)
    exact forall_congr' fun i ↦ by rw [Finset.mem_subtype]
  have h2 : (Q.subtype (· ∈ S)).card = Q.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi ↦ hQ hi]
  have h3 := near_mass_eq (Q.subtype (· ∈ S)) (fun i : S ↦ q i) ε
  rw [h1, ← h2, ← h3, ofReal_measureReal]

/-- **(1) `chance_of_saving`.** AN EVENT WHOSE POINTS CAN ALL SAVE IS RARE. The coordinates off `S`
    are held at `x₀`. The weight `ω` is `exp (- H)` up to a factor `K` over the points with the same
    held coordinates; `H` rises by at most one when the coordinates of `Q` move to near elements and
    the others of `S` in any way; and every point of the event `E` has another one, with the same
    held coordinates, at which `H` is lower by `D`. Then the event has a chance of at most
    `K ^ 2 exp (2 - D)` over the probability of the near elements at the places of `Q`. -/
theorem chance_of_saving {S Q : Finset I} (hQ : Q ⊆ S) (x₀ : I → SU2Group)
    {ω H : (I → SU2Group) → ℝ} (hω : ∀ x, 0 < ω x) {K D ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    {B : ℝ} (hB : ∀ x, B ≤ H x)
    (h1 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      ω x' ≤ K * Real.exp (H x - H x') * ω x)
    (h2 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      (∀ i ∈ Q, x' i ∈ nearSet ε (x i)) → H x' ≤ H x + 1)
    {E : Set (I → SU2Group)} (h3 : ∀ x ∈ E, (∀ i, i ∉ S → x i = x₀ i) →
      ∃ x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) ∧ H x' + D ≤ H x) :
    (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have hs := smallBall_pos hε
  -- a point of nearly least `H` over the held coordinates
  obtain ⟨F, hF⟩ : ∃ F : Set (I → SU2Group), F = {x | ∀ i, i ∉ S → x i = x₀ i} := ⟨_, rfl⟩
  have hF0 : x₀ ∈ F := by
    rw [hF]
    exact fun _ _ ↦ rfl
  have hbdd : BddBelow (H '' F) := ⟨B, by
    rintro _ ⟨x, -, rfl⟩
    exact hB x⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁'⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image H ⟨x₀, hF0⟩)
    (lt_add_of_pos_right (sInf (H '' F)) one_pos)
  have hmin : ∀ x, (∀ i, i ∉ S → x i = x₀ i) → H x₁ ≤ H x + 1 := fun x hx ↦ by
    have h4 : sInf (H '' F) ≤ H x := csInf_le hbdd ⟨x, by
      rw [hF]
      exact hx, rfl⟩
    linarith
  have hx₁0 : ∀ i, i ∉ S → x₁ i = x₀ i := by
    rw [hF] at hx₁
    exact hx₁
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
        obtain ⟨x', hx', h5⟩ := h3 _ hz (updateFinset_off x₀ S z)
        have h6 := hmin x' fun i hi ↦ (hx' i hi).trans (updateFinset_off x₀ S z i hi)
        refine ENNReal.ofReal_le_ofReal ((h1 x₁ _ (hoff z)).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (hω x₁).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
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
        have h5 : H (updateFinset x₀ S z) ≤ H x₁ + 1 := h2 x₁ _ (hoff z) fun i hi ↦ by
          have h6 := hz ⟨i, hQ hi⟩ hi
          have h7 : updateFinset x₀ S z i = z ⟨i, hQ hi⟩ := updateFinset_on x₀ S z ⟨i, hQ hi⟩
          rw [h7]
          exact h6
        refine (h1 (updateFinset x₀ S z) x₁ fun i hi ↦ (hoff z i hi).symm).trans ?_
        have h6 : K * Real.exp (H (updateFinset x₀ S z) - H x₁) ≤ K * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
        have h7 := mul_le_mul_of_nonneg_right h6 (hω (updateFinset x₀ S z)).le
        linarith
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

theorem lmarginal_const {S : Finset I} {c : ℝ≥0∞} (hc : c ≠ ∞) (f : (I → SU2Group) → ℝ≥0∞) :
    (∫⋯∫⁻_S, (fun x ↦ c * f x) ∂fun _ ↦ probHaar SU2Group) =
      fun x ↦ c * (∫⋯∫⁻_S, f ∂fun _ ↦ probHaar SU2Group) x := by
  funext x
  unfold lmarginal
  exact lintegral_const_mul' c _ hc

/-- **(1) `chance_of_saving_on`.** THE SAME WITH MORE FREE COORDINATES. The points save by moves of
    the coordinates of `S`; the chance is taken over any larger set `T` of free coordinates, the
    others being held at any `x₀`. -/
theorem chance_of_saving_on {S T Q : Finset I} (hQ : Q ⊆ S) (hST : S ⊆ T)
    {ω H : (I → SU2Group) → ℝ} (hωm : Measurable ω) (hω : ∀ x, 0 < ω x) {K D ε : ℝ} (hK : 0 < K)
    (hε : 0 < ε) {B : ℝ} (hB : ∀ x, B ≤ H x)
    (h1 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      ω x' ≤ K * Real.exp (H x - H x') * ω x)
    (h2 : ∀ x x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) →
      (∀ i ∈ Q, x' i ∈ nearSet ε (x i)) → H x' ≤ H x + 1)
    {E : Set (I → SU2Group)} (hE : MeasurableSet E) (h3 : ∀ x ∈ E,
      ∃ x' : I → SU2Group, (∀ i, i ∉ S → x' i = x i) ∧ H x' + D ≤ H x) (x₀ : I → SU2Group) :
    (∫⋯∫⁻_T, E.indicator (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card) *
        (∫⋯∫⁻_T, (fun x ↦ ENNReal.ofReal (ω x)) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  have hωm' : Measurable fun x ↦ ENNReal.ofReal (ω x) := hωm.ennreal_ofReal
  have h4 := lmarginal_le_of_subset (μ := fun _ : I ↦ probHaar SU2Group) hST
    (hωm'.indicator hE)
    (hωm'.const_mul (ENNReal.ofReal (K ^ 2 * Real.exp (2 - D) / smallBall ε ^ Q.card))) (by
      rw [lmarginal_const ENNReal.ofReal_ne_top]
      exact fun x ↦ chance_of_saving hQ x hω hK hε hB h1 h2 fun y hy _ ↦ h3 y hy)
  rw [lmarginal_const ENNReal.ofReal_ne_top] at h4
  exact h4 x₀

end Saving

/-! ## Section 2. The cells of a window: the links and the frames of its inner coarse places -/

section Cells

variable {Nf Nc : Fin 4 → ℕ}

/-- **(2) `StepCell`.** The variables of a step over a held coarse field: a fine link, or the frame
    of a coarse site at a fine site. -/
abbrev StepCell (Nf Nc : Fin 4 → ℕ) : Type := Link4D Nf ⊕ (Site4D Nc × Site4D Nf)

/-- The fine field of a point of the product over all variables. -/
def fieldOf (x : StepCell Nf Nc → SU2Group) : Link4D Nf → SU2Group := fun e ↦ x (Sum.inl e)

/-- The frames of a point of the product over all variables. -/
def framesOf (x : StepCell Nf Nc → SU2Group) : Site4D Nc × Site4D Nf → SU2Group :=
  fun p ↦ x (Sum.inr p)

/-- **(2) `InnerCell`.** The links that start in the blocks of the coarse places from `2` to `m - 1`
    and the frames of these coarse places. -/
def InnerCell (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) : StepCell Nf Nc → Prop :=
  Sum.elim (fun e ↦ ∃ c ∈ Win 2 (m - 1), (coarseOf L e.1 : Site4D Nc) = pt y₀ c)
    fun p ↦ ∃ c ∈ Win 2 (m - 1), p.1 = pt y₀ c

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

open scoped Classical in
/-- **(2) `innerCells`.** The inner variables of a window. -/
def innerCells (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) :
    Finset (StepCell Nf Nc) := Finset.univ.filter (InnerCell L y₀ m)

theorem mem_innerCells {L : ℕ} {y₀ : Site4D Nc} {m : ℕ} {i : StepCell Nf Nc} :
    i ∈ innerCells Nf L y₀ m ↔ InnerCell L y₀ m i := by
  classical
  unfold innerCells
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

open scoped Classical in
/-- **(2) `readCells`.** The inner variables that the energies of a window read. -/
def readCells (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) :
    Finset (StepCell Nf Nc) := (innerCells Nf L y₀ m).filter
      (Sum.elim (fun _ ↦ True) fun p ↦ NearBlock L p.1 p.2)

theorem mem_readCells_link {L : ℕ} {y₀ : Site4D Nc} {m : ℕ} {e : Link4D Nf} :
    (Sum.inl e : StepCell Nf Nc) ∈ readCells Nf L y₀ m ↔
      InnerCell L y₀ m (Sum.inl e : StepCell Nf Nc) := by
  classical
  unfold readCells
  rw [Finset.mem_filter, mem_innerCells]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

theorem mem_readCells_frame {L : ℕ} {y₀ : Site4D Nc} {m : ℕ} {p : Site4D Nc × Site4D Nf} :
    (Sum.inr p : StepCell Nf Nc) ∈ readCells Nf L y₀ m ↔
      InnerCell L y₀ m (Sum.inr p : StepCell Nf Nc) ∧ NearBlock L p.1 p.2 := by
  classical
  unfold readCells
  rw [Finset.mem_filter, mem_innerCells]
  rfl

theorem readCells_subset (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) :
    readCells Nf L y₀ m ⊆ innerCells Nf L y₀ m := by
  classical
  unfold readCells
  exact Finset.filter_subset _ _

open scoped Classical in
/-- **(2) `windowSites`.** The coarse sites of the window from `1` to `m`. -/
def windowSites (y₀ : Site4D Nc) (m : ℕ) : Finset (Site4D Nc) := (Win 1 m).image (pt y₀)

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_windowSites {y₀ : Site4D Nc} {m : ℕ} {y : Site4D Nc} :
    y ∈ windowSites y₀ m ↔ ∃ c ∈ Win 1 m, pt y₀ c = y := by
  classical
  unfold windowSites
  exact Finset.mem_image

omit [∀ μ, NeZero (Nc μ)] in
theorem sum_windowSites {y₀ : Site4D Nc} {m : ℕ} (hm : ∀ μ, m + 4 ≤ Nc μ) (f : Site4D Nc → ℝ) :
    ∑ y ∈ windowSites y₀ m, f y = ∑ c ∈ Win 1 m, f (pt y₀ c) := by
  classical
  unfold windowSites
  refine Finset.sum_image fun c hc c' hc' h ↦ ?_
  refine pt_inj (fun μ ↦ ?_) (fun μ ↦ ?_) h
  · have h1 := mem_win.mp (Finset.mem_coe.mp hc) μ
    have h2 := hm μ
    omega
  · have h1 := mem_win.mp (Finset.mem_coe.mp hc') μ
    have h2 := hm μ
    omega

omit [∀ μ, NeZero (Nc μ)] in
theorem card_windowSites_le (y₀ : Site4D Nc) (m : ℕ) : (windowSites y₀ m).card ≤ m ^ 4 := by
  classical
  unfold windowSites
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [card_win, Nat.add_sub_cancel]

/-- **(2) `stepAgree_of_off`.** Two points with the same variables off the inner ones agree at every
    coarse site off the window. -/
theorem stepAgree_of_off {L : ℕ} (y₀ : Site4D Nc) {m : ℕ} {x x' : StepCell Nf Nc → SU2Group}
    (h : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) :
    StepAgree L (windowSites y₀ m) (fieldOf x) (fieldOf x') (framesOf x) (framesOf x') where
  link y hy z μ hz := h _ fun hi ↦ hy (by
    obtain ⟨c, hc, h1⟩ := mem_innerCells.mp hi
    have h2 := mem_win.mp hc
    obtain ⟨c', h3, h4⟩ := exists_place_near y₀ (fun ν ↦ (Nat.le_succ 1).trans (h2 ν).1) hz h1
    refine mem_windowSites.mpr ⟨c', mem_win.mpr fun ν ↦ ?_, h3.symm⟩
    have h5 := h2 ν
    have h6 := h4 ν
    omega)
  frame y hy z := h _ fun hi ↦ hy (by
    obtain ⟨c, hc, h1⟩ := mem_innerCells.mp hi
    have h2 := mem_win.mp hc
    refine mem_windowSites.mpr ⟨c, mem_win.mpr fun ν ↦ ?_, h1.symm⟩
    have h5 := h2 ν
    omega)
  next y hy ν z := h _ fun hi ↦ hy (by
    obtain ⟨c, hc, h1⟩ := mem_innerCells.mp hi
    have h2 := mem_win.mp hc
    have h3 : shiftSite4D (pt y₀ (Function.update c ν (c ν - 1))) ν = pt y₀ c := by
      rw [shift_pt, Function.update_self, Function.update_idem]
      congr 1
      have h4 : c ν - 1 + 1 = c ν := by
        have h5 := h2 ν
        omega
      rw [h4, Function.update_eq_self]
    have h4 : pt y₀ (Function.update c ν (c ν - 1)) = y := by
      refine along_injective ν 1 ?_
      change along (pt y₀ (Function.update c ν (c ν - 1))) ν 1 = along y ν 1
      rw [along_one, along_one, h3]
      exact h1.symm
    refine mem_windowSites.mpr ⟨_, mem_win.mpr fun κ ↦ ?_, h4⟩
    have h5 := h2 κ
    by_cases hκ : κ = ν
    · subst hκ
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hκ]
      omega)

/-- The frames that the coarse sites of the window read. -/
theorem card_readFrames_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (m : ℕ) : (readFrames Nf L (windowSites y₀ m)).card ≤ 81 * (m ^ 4 * L ^ 4) := by
  classical
  have h1 : readFrames Nf L (windowSites y₀ m) ⊆ (Win 1 m).biUnion fun c ↦
      (boxN (cubeCorner L c) (3 * L)).image fun a ↦ (pt y₀ c, pt (blockBase L y₀) a) := by
    rintro ⟨y, z⟩ hp
    obtain ⟨h2, h3⟩ : y ∈ windowSites y₀ m ∧ NearBlock L y z := mem_readFrames.mp hp
    obtain ⟨c, hc, rfl⟩ := mem_windowSites.mp h2
    obtain ⟨a, ha, h4⟩ := exists_place_of_nearBlock hL hNf y₀
      (fun μ ↦ (mem_win.mp hc μ).1) h3
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨a, ha, by rw [h4]⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun c _ ↦ Finset.card_image_le.trans (le_of_eq
    (card_boxN _ _))).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_win, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- **(2) `card_readCells_le`.** The inner variables that the energies read are at most
    `85 (m L) ^ 4`. -/
theorem card_readCells_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (m : ℕ) :
    (readCells Nf L y₀ m).card ≤ 85 * (m ^ 4 * L ^ 4) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Link4D Nf), A =
      ((places L (Win 1 m)).image (pt (blockBase L y₀))) ×ˢ (Finset.univ : Finset (Fin 4)) :=
    ⟨_, rfl⟩
  have h1 : readCells Nf L y₀ m ⊆ (A.image Sum.inl) ∪
      (readFrames Nf L (windowSites y₀ m)).image Sum.inr := by
    rintro (e | p) hi
    · obtain ⟨c, hc, h2⟩ := mem_readCells_link.mp hi
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, ?_, rfl⟩)
      have h3 : e.1 ∈ Finset.univ.filter
          (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = pt y₀ c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [block_places hL hNf y₀ c] at h3
      obtain ⟨a, ha, h4⟩ := Finset.mem_image.mp h3
      rw [hA]
      refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, (mem_places hL).mpr ?_, h4⟩,
        Finset.mem_univ _⟩
      refine mem_win.mpr fun μ ↦ ?_
      have h5 := (mem_block hL).mp ha μ
      have h6 := mem_win.mp hc μ
      change 1 ≤ a μ / L ∧ a μ / L ≤ m
      omega
    · obtain ⟨⟨c, hc, h2⟩, h3⟩ := mem_readCells_frame.mp hi
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, mem_readFrames.mpr ⟨?_, h3⟩, rfl⟩)
      refine mem_windowSites.mpr ⟨c, mem_win.mpr fun μ ↦ ?_, h2.symm⟩
      have h6 := mem_win.mp hc μ
      omega
  have h2 : A.card ≤ 4 * (m ^ 4 * L ^ 4) := by
    rw [hA, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h3 : ((places L (Win 1 m)).image (pt (blockBase L y₀ : Site4D Nf))).card ≤
        m ^ 4 * L ^ 4 := by
      refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
      rw [Finset.sum_congr rfl fun c _ ↦ card_boxN (blockCorner L c) L, Finset.sum_const, card_win,
        Nat.add_sub_cancel, smul_eq_mul]
    omega
  have h3 := card_readFrames_le hL hNf y₀ m
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h4 := Finset.card_image_le (s := A) (f := (Sum.inl : Link4D Nf → StepCell Nf Nc))
  have h5 := Finset.card_image_le (s := readFrames Nf L (windowSites y₀ m))
    (f := (Sum.inr : Site4D Nc × Site4D Nf → StepCell Nf Nc))
  omega

end Cells

/-! ## Section 3. The energies are continuous -/

section Continuity

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nc μ)] in
/-- **(3) `continuous_leastCorner`.** The least energy of the frames of a coarse site is continuous
    in the fine field. -/
theorem continuous_leastCorner (L : ℕ) (y : Site4D Nc) :
    Continuous fun U : Link4D Nf → SU2Group ↦ leastCorner L U y := by
  rw [continuous_iff_continuousAt]
  intro U
  obtain ⟨η, hη⟩ : ∃ η : (Link4D Nf → SU2Group) → ℝ, ∀ U', η U' =
      ∑ e, ‖quat (U' e) - quat (U e)‖ := ⟨_, fun _ ↦ rfl⟩
  have hη0 : ∀ U', 0 ≤ η U' := fun U' ↦ by
    rw [hη]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hηe : ∀ U' e, ‖quat (U' e) - quat (U e)‖ ≤ η U' := fun U' e ↦ by
    rw [hη]
    exact Finset.single_le_sum (f := fun e ↦ ‖quat (U' e) - quat (U e)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e)
  have hηc : Continuous η := by
    have h1 : η = fun U' ↦ ∑ e, ‖quat (U' e) - quat (U e)‖ := funext hη
    rw [h1]
    exact continuous_finsetSum _ fun e _ ↦
      ((continuous_quat.comp (continuous_apply e)).sub continuous_const).norm
  have hηU : 4 * η U * ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) = 0 := by
    have h0 : ∑ e : Link4D Nf, ‖quat (U e) - quat (U e)‖ = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [sub_self, norm_zero]
    rw [hη, h0, mul_zero, zero_mul]
  have h1 : Continuous fun U' ↦ 4 * η U' * ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) :=
    (continuous_const.mul hηc).mul continuous_const
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun U' ↦ ?_) (h1.tendsto' U 0 hηU)
  have h2 := leastCorner_move_le (L := L) (U := U) (U' := U') (y := y) (hη0 U')
    fun z μ _ ↦ hηe U' (z, μ)
  have h3 := leastCorner_move_le (L := L) (U := U') (U' := U) (y := y) (hη0 U') fun z μ _ ↦ by
    rw [norm_sub_rev]
    exact hηe U' (z, μ)
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem continuous_fieldOf : Continuous (fieldOf : (StepCell Nf Nc → SU2Group) → _) :=
  continuous_pi fun e ↦ continuous_apply (Sum.inl e)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem continuous_framesOf : Continuous (framesOf : (StepCell Nf Nc → SU2Group) → _) :=
  continuous_pi fun p ↦ continuous_apply (Sum.inr p)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem continuous_pairOf :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ (fieldOf x, framesOf x) :=
  continuous_fieldOf.prodMk continuous_framesOf

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_blockPlaq (L : ℕ) (y : Site4D Nc) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ blockPlaq L (fieldOf x) y := by
  have hq : ∀ e : Link4D Nf, Continuous fun x : StepCell Nf Nc → SU2Group ↦
      quat (fieldOf x e) := fun e ↦ by
    have h1 := continuous_quat.comp ((continuous_apply e).comp (continuous_fieldOf (Nc := Nc)))
    exact h1
  unfold blockPlaq
  refine continuous_finsetSum _ fun z _ ↦ continuous_finsetSum _ fun κ _ ↦
    continuous_finsetSum _ fun i _ ↦ ?_
  have h2 : (fun x : StepCell Nf Nc → SU2Group ↦ cell quatHom (fieldOf x) z κ i ^ 2) =
      fun x ↦ ‖quat (fieldOf x (z, κ)) * quat (fieldOf x (shiftSite4D z κ, i)) -
        quat (fieldOf x (z, i)) * quat (fieldOf x (shiftSite4D z i, κ))‖ ^ 2 :=
    funext fun x ↦ by rw [cell_eq_norm_sub]
  rw [h2]
  exact ((((hq _).mul (hq _)).sub ((hq _).mul (hq _))).norm).pow 2

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_siteNoise (L : ℕ) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ siteNoise L (fieldOf x) (framesOf x) V y := by
  have h3 : ∀ ν, Continuous fun x : StepCell Nf Nc → SU2Group ↦
      stepMean L (blockWeight L) (fieldOf x) (framesOf x) (y, ν) := fun ν ↦ by
    have h1 := (continuous_stepMean L (blockWeight L) (y, ν)).comp
      (continuous_pairOf (Nf := Nf) (Nc := Nc))
    exact h1
  unfold siteNoise noise
  refine continuous_finsetSum _ fun ν _ ↦ ?_
  have h4 : Continuous fun x : StepCell Nf Nc → SU2Group ↦
      inner ℝ (stepMean L (blockWeight L) (fieldOf x) (framesOf x) (y, ν)) (quat (V (y, ν))) :=
    Continuous.inner (𝕜 := ℝ) (h3 ν) continuous_const
  exact (h3 ν).norm.sub h4

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_frameExcess (L : ℕ) (y : Site4D Nc) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦ frameExcess L (fieldOf x) (framesOf x) y := by
  have h1 := (continuous_cornerEnergy (cubeLinks L) y).comp
    (continuous_pairOf (Nf := Nf) (Nc := Nc))
  have h2 := (continuous_leastCorner (Nf := Nf) L y).comp (continuous_fieldOf (Nc := Nc))
  have h3 := h1.sub h2
  unfold frameExcess
  exact h3

omit [∀ μ, NeZero (Nc μ)] in
/-- **(3) `continuous_siteEnergy`.** The energy of a coarse site is continuous in the fine field and
    the frames. -/
theorem continuous_siteEnergy (α₁ α₂ : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦
      siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y := by
  have h1 := continuous_blockPlaq (Nf := Nf) L y
  have h2 := continuous_const (y := α₁) |>.mul (continuous_siteNoise (Nf := Nf) L V y)
  have h3 := continuous_const (y := α₂) |>.mul
    ((continuous_frameExcess (Nf := Nf) L y).div_const ((L : ℝ) ^ 2))
  have h4 := (h1.add h2).add h3
  unfold siteEnergy
  exact h4

/-- **(3) `continuous_stepWeight`.** The weight of the fine field and the frames of a step is
    continuous. -/
theorem continuous_stepWeight (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) :
    Continuous fun x : StepCell Nf Nc → SU2Group ↦
      stepWeight α₁ α₂ β L V (fieldOf x) (framesOf x) := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have h1 := (continuous_wilsonBoltzmann4D SU2Group hχ β).comp
    (continuous_fieldOf (Nf := Nf) (Nc := Nc))
  have h0 : Continuous fun x : StepCell Nf Nc → SU2Group ↦ ((fieldOf x, V), framesOf x) :=
    (continuous_fieldOf.prodMk continuous_const).prodMk continuous_framesOf
  have h2 := (continuous_frameDensity_joint (cubeLinks L) (α₂ * β / (2 * (L : ℝ) ^ 2))
    (α₁ * β / 4) L (blockWeight L)).comp h0
  have h3 := h1.mul h2
  unfold stepWeight
  exact h3

end Continuity

/-! ## Section 4. The chance of a large energy inside a window, at every outside -/

section Chance

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(4) `depthEnergy`.** The energy of the coarse places of a window that lie at least `p` places
    inside its wall. -/
def depthEnergy (α₁ α₂ : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (m p : ℕ)
    (x : StepCell Nf Nc → SU2Group) : ℝ :=
  ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V (pt y₀ c)

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_depthEnergy (α₁ α₂ : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (m p : ℕ) : Continuous (depthEnergy (Nf := Nf) α₁ α₂ L V y₀ m p) := by
  unfold depthEnergy
  exact continuous_finsetSum _ fun c _ ↦ continuous_siteEnergy α₁ α₂ L V (pt y₀ c)

/-- The energy of the window when the inner variables that it reads move to near elements. -/
theorem windowEnergy_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {α₁ α₂ ε : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (m : ℕ)
    {x x' : StepCell Nf Nc → SU2Group} (h : ∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i)
    (hn : ∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) :
    ∑ y ∈ windowSites y₀ m, siteEnergy α₁ α₂ L (fieldOf x') (framesOf x') V y ≤
      ∑ y ∈ windowSites y₀ m, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y +
        (windowSites y₀ m).card * ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √ε) := by
  classical
  have h3 : ∀ e : Link4D Nf, ‖quat (fieldOf x' e) - quat (fieldOf x e)‖ ≤ √ε := by
    intro e
    by_cases he : (Sum.inl e : StepCell Nf Nc) ∈ innerCells Nf L y₀ m
    · exact norm_sub_le_of_near (hn _ (mem_readCells_link.mpr (mem_innerCells.mp he)))
    · have h4 : fieldOf x' e = fieldOf x e := h _ he
      rw [h4, sub_self, norm_zero]
      exact Real.sqrt_nonneg _
  have h4 : ∀ p : Site4D Nc × Site4D Nf, NearBlock L p.1 p.2 →
      ‖quat (framesOf x' p) - quat (framesOf x p)‖ ≤ √ε := by
    intro p hp
    by_cases he : (Sum.inr p : StepCell Nf Nc) ∈ innerCells Nf L y₀ m
    · exact norm_sub_le_of_near (hn _ (mem_readCells_frame.mpr ⟨mem_innerCells.mp he, hp⟩))
    · have h5 : framesOf x' p = framesOf x p := h _ he
      rw [h5, sub_self, norm_zero]
      exact Real.sqrt_nonneg _
  refine (Finset.sum_le_sum fun y _ ↦ siteEnergy_move_le hL hNf hNc h₁ h₂ (Real.sqrt_nonneg ε) V
    (fun z μ _ ↦ h3 (z, μ)) (fun z hz ↦ h4 (y, z) hz)
    fun ν z hz ↦ h4 (shiftSite4D y ν, z) hz).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- **(4) `exists_saving`.** A pair that can save in a window, as a point of the product: another
    point with the same variables off the inner ones and an energy of the window lower by `δ`. -/
theorem exists_saving {α₁ α₂ δ : ℝ} {y₀ : Site4D Nc} {m : ℕ} (hm : ∀ μ, m + 4 ≤ Nc μ)
    {V : Link4D Nc → SU2Group} {x : StepCell Nf Nc → SU2Group}
    (h : ¬ CannotSave α₁ α₂ L y₀ m δ (fieldOf x) (framesOf x) V) :
    ∃ x' : StepCell Nf Nc → SU2Group, (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) ∧
      ∑ y ∈ windowSites y₀ m, siteEnergy α₁ α₂ L (fieldOf x') (framesOf x') V y + δ ≤
        ∑ y ∈ windowSites y₀ m, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y := by
  by_contra hno
  refine h fun U' r' h1 h2 ↦ ?_
  by_contra h3
  refine hno ⟨Sum.elim U' r', ?_, ?_⟩
  · rintro (⟨z, μ⟩ | ⟨y, z⟩) hi
    · exact h1 z μ fun c hc h4 ↦ hi (mem_innerCells.mpr ⟨c, hc, h4⟩)
    · exact h2 y (fun c hc h4 ↦ hi (mem_innerCells.mpr ⟨c, hc, h4⟩)) z
  · rw [sum_windowSites hm, sum_windowSites hm]
    exact (not_le.mp h3).le

/-- **(4) `cellWeight`.** The weight of a step as a function of all its variables. -/
def cellWeight (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (x : StepCell Nf Nc → SU2Group) : ℝ := stepWeight α₁ α₂ β L V (fieldOf x) (framesOf x)

/-- **(4) `chance_of_can_save`.** An event whose pairs can all save `δ` in the window is rare, at
    every outside, for a small `ε`. -/
theorem chance_of_can_save {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {m : ℕ} (hm : ∀ μ, m + 4 ≤ Nc μ)
    {β δ ε b : ℝ} (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε₁ : α₁ * β / 4 * ε ≤ 1)
    (hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (hε₃ : β / 2 * ((windowSites y₀ m).card *
      ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (V : Link4D Nc → SU2Group) {h : (StepCell Nf Nc → SU2Group) → ℝ} (hhm : Measurable h)
    (h0 : ∀ x, 0 < h x) (hb : ∀ x x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x)
    {S : Finset (StepCell Nf Nc)} (hS : innerCells Nf L y₀ m ⊆ S)
    {E : Set (StepCell Nf Nc → SU2Group)} (hEm : MeasurableSet E)
    (hE : ∀ x ∈ E, ¬ CannotSave α₁ α₂ L y₀ m δ (fieldOf x) (framesOf x) V)
    (x₀ : StepCell Nf Nc → SU2Group) :
    (∫⋯∫⁻_S, E.indicator (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β L V x))
        ∂fun _ ↦ probHaar SU2Group) x₀ ≤
      ENNReal.ofReal ((Real.exp b * ((Real.exp 1 / smallBall ε) ^ (4 * (windowSites y₀ m).card) *
        (Real.exp 1 / smallBall ε ^ (readFrames Nf L (windowSites y₀ m)).card))) ^ 2 *
          Real.exp (2 - β / 2 * δ) / smallBall ε ^ (readCells Nf L y₀ m).card) *
        (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β L V x))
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
  obtain ⟨H, hH⟩ : ∃ H : (StepCell Nf Nc → SU2Group) → ℝ, ∀ x, H x = β / 2 *
      ∑ y ∈ windowSites y₀ m, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y :=
    ⟨_, fun _ ↦ rfl⟩
  have hωm : Measurable fun x : StepCell Nf Nc → SU2Group ↦ h x * cellWeight α₁ α₂ β L V x :=
    hhm.mul (continuous_stepWeight α₁ α₂ β L V).measurable
  have hω : ∀ x : StepCell Nf Nc → SU2Group, 0 < h x * cellWeight α₁ α₂ β L V x := fun x ↦
    mul_pos (h0 x) (stepWeight_pos α₁ α₂ β L V (fieldOf x) (framesOf x))
  have hH0 : ∀ x, 0 ≤ H x := fun x ↦ by
    rw [hH]
    exact mul_nonneg hβ2 (Finset.sum_nonneg fun y _ ↦
      siteEnergy_nonneg h₁ h₂ L (fieldOf x) (framesOf x) V y)
  have h1 : ∀ x x' : StepCell Nf Nc → SU2Group, (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) →
      h x' * cellWeight α₁ α₂ β L V x' ≤
        Real.exp b * K * Real.exp (H x - H x') * (h x * cellWeight α₁ α₂ β L V x) := by
    intro x x' hx
    have h3 := stepWeight_compare hL hNf hNc h₁ h₂ hβ hε0 hε₁ hε₂ V (stepAgree_of_off y₀ hx)
    rw [← hK, mul_sub, ← hH, ← hH] at h3
    have h4 := mul_le_mul (hb x x' hx) h3 (stepWeight_pos α₁ α₂ β L V _ _).le
      (mul_pos (Real.exp_pos b) (h0 x)).le
    refine h4.trans (le_of_eq ?_)
    unfold cellWeight
    ring
  have h2 : ∀ x x' : StepCell Nf Nc → SU2Group, (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) →
      (∀ i ∈ readCells Nf L y₀ m, x' i ∈ nearSet ε (x i)) → H x' ≤ H x + 1 := by
    intro x x' hx hn
    have h4 := mul_le_mul_of_nonneg_left (windowEnergy_move_le hL hNf hNc h₁ h₂ V y₀ m hx hn) hβ2
    rw [mul_add, ← hH, ← hH] at h4
    linarith
  have h3 : ∀ x ∈ E, ∃ x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf L y₀ m → x' i = x i) ∧ H x' + β / 2 * δ ≤ H x := by
    intro x hx
    obtain ⟨x', h4, h5⟩ := exists_saving hm (hE x hx)
    refine ⟨x', h4, ?_⟩
    have h6 := mul_le_mul_of_nonneg_left h5 hβ2
    rw [mul_add, ← hH, ← hH] at h6
    exact h6
  rw [← hK]
  exact chance_of_saving_on (readCells_subset L y₀ m) hS hωm hω (mul_pos (Real.exp_pos b) hK0) hε0
    hH0 h1 h2 hEm h3 x₀

/-- The number in front of the chance, for a small ball of a mass of at least `M ^ (-8)`. -/
theorem front_le {s M b D : ℝ} {P R Q n l : ℕ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM0 : 0 < M)
    (hM : (M ^ 8)⁻¹ ≤ s) (hn : 1 ≤ n) (hl : 1 ≤ l) (hP : P ≤ n) (hR : R ≤ 81 * (n * l))
    (hQ : Q ≤ 85 * (n * l)) :
    (Real.exp b * ((Real.exp 1 / s) ^ (4 * P) * (Real.exp 1 / s ^ R))) ^ 2 * Real.exp (2 - D) /
      s ^ Q ≤ Real.exp (2 * b + 12 * n - D) * M ^ (2040 * (n * l)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = s⁻¹ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact (one_le_inv₀ hs0).mpr hs1
  have hqM : q ≤ M ^ 8 := by
    rw [hq]
    exact inv_le_of_inv_le₀ (pow_pos hM0 8) hM
  have e0 : Real.exp 1 ^ (4 * P) = Real.exp (4 * P) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e1 : (Real.exp 1 / s) ^ (4 * P) = Real.exp (4 * P) * q ^ (4 * P) := by
    rw [div_eq_mul_inv, ← hq, mul_pow, e0]
  have e2 : Real.exp 1 / s ^ R = Real.exp 1 * q ^ R := by
    rw [div_eq_mul_inv, ← inv_pow, ← hq]
  have e3 : Real.exp (2 * b + (8 * P + 4) - D) =
      Real.exp b ^ 2 * Real.exp (4 * P) ^ 2 * Real.exp 1 ^ 2 * Real.exp (2 - D) := by
    rw [pow_two, pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e4 : (Real.exp b * ((Real.exp 1 / s) ^ (4 * P) * (Real.exp 1 / s ^ R))) ^ 2 *
      Real.exp (2 - D) / s ^ Q =
      Real.exp (2 * b + (8 * P + 4) - D) * q ^ (8 * P + 2 * R + Q) := by
    rw [e1, e2, div_eq_mul_inv, ← inv_pow, ← hq, e3]
    ring
  rw [e4]
  obtain ⟨w, hw⟩ : ∃ w, w = n * l := ⟨_, rfl⟩
  have hnw : n ≤ w := by
    rw [hw]
    exact Nat.le_mul_of_pos_right n hl
  rw [← hw] at hR hQ ⊢
  have h1 : 8 * P + 2 * R + Q ≤ 255 * w := by omega
  have h2 : q ^ (8 * P + 2 * R + Q) ≤ M ^ (2040 * w) := by
    refine (pow_le_pow_right₀ hq1 h1).trans ?_
    refine (pow_le_pow_left₀ (zero_le_one.trans hq1) hqM _).trans (le_of_eq ?_)
    rw [← pow_mul]
    congr 1
    ring
  have h3 : (P : ℝ) ≤ n := by exact_mod_cast hP
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h2 (pow_nonneg (zero_le_one.trans hq1) _)
    (Real.exp_pos _).le

/-- **(4) `chance_of_window_energy`.** THE CHANCE OF A LARGE ENERGY INSIDE A WINDOW, AT EVERY
    OUTSIDE. The coarse field `V` is held, with plaquettes of at most `t` on the coarse places from
    `1` to `m`. The fine links and the frames that start in the coarse places from `2` to `m - 1`
    are free, and with them any others (the set `S`); all the rest is held at any `x₀`. The weight
    is Wilson's weight at the coupling `β`, times the density of the frames and of the coarse links
    of one block step of side `2 ^ J`, times a positive factor `h` of the other parts of a longer
    chain that changes by at most `exp b` when the inner variables move. Then the energy of the
    places that lie `12 k` coarse places inside the wall is at most
    `C (t ^ 2 m ^ 4 + δ) + C θ ^ k m ^ 4 2 ^ (4 J)`, except with a chance of at most
    `exp (2 b + 12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 2 ^ (4 J))`, for every natural number `M` above
    `4 β (128 + 12 α₁ + 2592 α₂) m ^ 4 2 ^ (4 J)`. The numbers `C` and `θ < 1` depend on `α₁` and
    `α₂` alone. -/
theorem chance_of_window_energy {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (y₀ : Site4D Nc) (m k M : ℕ) (t δ β b : ℝ) (V : Link4D Nc → SU2Group)
      (h : (StepCell Nf Nc → SU2Group) → ℝ) (S : Finset (StepCell Nf Nc))
      (x₀ : StepCell Nf Nc → SU2Group), 0 < J → 0 < m → (∀ μ, Nf μ = 2 ^ J * Nc μ) →
      (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ → 1 ≤ β →
      4 * (β * (128 + 12 * α₁ + 2592 * α₂) * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) < M →
      (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
      innerCells Nf (2 ^ J) y₀ m ⊆ S → Measurable h → (∀ x, 0 < h x) →
      (∀ x x' : StepCell Nf Nc → SU2Group,
        (∀ i, i ∉ innerCells Nf (2 ^ J) y₀ m → x' i = x i) → h x' ≤ Real.exp b * h x) →
      (∫⋯∫⁻_S, {x : StepCell Nf Nc → SU2Group | C * (t ^ 2 * (m : ℝ) ^ 4 + δ) +
            C * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) <
              depthEnergy α₁ α₂ (2 ^ J) V y₀ m (12 * k) x}.indicator
          (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
            ∂fun _ ↦ probHaar SU2Group) x₀ ≤
        ENNReal.ofReal (Real.exp (2 * b + 12 * (m : ℝ) ^ 4 - β / 2 * δ) *
          (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) *
          (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x))
            ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C, θ, hC0, hθ0, hθ1, hC⟩ := window_energy_le ha₁ ha₂
  refine ⟨C, θ, hC0, hθ0, hθ1, ?_⟩
  intro J Nf Nc _ _ y₀ m k M t δ β b V h S x₀ hJ hm0 hNf hm ht hδ hβ hM hV hS hhm h0 hb
  obtain ⟨L, hLd⟩ : ∃ L, L = 2 ^ J := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLd]
    positivity
  have hbad : ∀ x ∈ {x : StepCell Nf Nc → SU2Group | C * (t ^ 2 * (m : ℝ) ^ 4 + δ) +
      C * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) <
        depthEnergy α₁ α₂ (2 ^ J) V y₀ m (12 * k) x},
      ¬ CannotSave α₁ α₂ (2 ^ J) y₀ m δ (fieldOf x) (framesOf x) V := fun x hx h3 ↦
    absurd (hC J Nf Nc y₀ m k t δ (fieldOf x) (framesOf x) V hJ hNf hm ht hδ hV h3) (not_le.mpr hx)
  have hEm : MeasurableSet {x : StepCell Nf Nc → SU2Group | C * (t ^ 2 * (m : ℝ) ^ 4 + δ) +
      C * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) <
        depthEnergy α₁ α₂ (2 ^ J) V y₀ m (12 * k) x} :=
    measurableSet_lt measurable_const
      (continuous_depthEnergy α₁ α₂ (2 ^ J) V y₀ m (12 * k)).measurable
  rw [← hLd] at hbad hEm hNf hM hS hb ⊢
  -- the size of the moves
  obtain ⟨A, hA⟩ : ∃ A, A = 128 + 12 * α₁ + 2592 * α₂ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hm0)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have hβ0 : 0 < β := one_pos.trans_le hβ
  obtain ⟨X, hX⟩ : ∃ X, X = β * A * ((m : ℝ) ^ 4 * (L : ℝ) ^ 4) := ⟨_, rfl⟩
  have hw1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 * (L : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hm1 hL4
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hβ hA1) hw1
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
  have hε₁ : α₁ * β / 4 * η ^ 2 ≤ 1 := by
    have h3 : α₁ * β / 4 ≤ X := by
      have h4 : α₁ / 4 ≤ A * ((m : ℝ) ^ 4 * (L : ℝ) ^ 4) := by
        refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hA1) hw1)
        rw [hA]
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hβ0.le
      rw [hX]
      linarith
    have h6 := mul_le_mul_of_nonneg_right h3 hη0.le
    rw [hXη] at h6
    have h7 := mul_le_mul h6 hη1 hη0.le zero_le_one
    linarith
  have hε₃ : β / 2 * ((windowSites y₀ m).card *
      ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    rw [hsq]
    have h3 : β / 2 * ((windowSites y₀ m).card * ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η)) =
        β * A * (L : ℝ) ^ 4 * η * (windowSites y₀ m).card := by
      rw [hA]
      ring
    have h4 : 0 ≤ β * A * (L : ℝ) ^ 4 * η := by positivity
    rw [h3]
    refine (mul_le_mul_of_nonneg_left hcard h4).trans (le_of_eq ?_)
    rw [← hXη, hX]
    ring
  have hε₂ : (windowSites y₀ m).card *
      (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √(η ^ 2))) ≤ 1 := by
    refine le_trans ?_ hε₃
    rw [hsq]
    have h3 : α₂ * β / (2 * (L : ℝ) ^ 2) ≤ α₂ * β / 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      linarith
    have h4 : α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * η) ≤
        α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : α₂ * β / 2 * (3888 * (L : ℝ) ^ 4 * η) ≤
        β / 2 * ((256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η) := by
      have h6 : 0 ≤ β / 2 * ((256 + 24 * α₁ + 1296 * α₂) * (L : ℝ) ^ 4 * η) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left (h4.trans h5) hc0).trans (le_of_eq ?_)
    ring
  -- the chance
  refine (chance_of_can_save ha₁.le ha₂.le hL hNf y₀ hm hβ0.le (pow_pos hη0 2) hε₁ hε₂ hε₃ V hhm h0
    hb hS hEm hbad x₀).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hMX : 4 * X < M := by
    rw [hX, hA]
    exact hM
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hMX
  have hMη : 16 < η ^ 2 * (M : ℝ) ^ 2 := by
    have h3 : 4 < η * M := by
      have h4 := mul_lt_mul_of_pos_left hMX hη0
      have h5 : η * (4 * X) = 4 := by
        rw [mul_comm η, mul_assoc, hXη, mul_one]
      rw [h5] at h4
      exact h4
    have h4 := mul_lt_mul'' h3 h3 (by norm_num) (by norm_num)
    linarith
  have h3 := front_le (b := b) (D := β / 2 * δ) (smallBall_pos (pow_pos hη0 2))
    (smallBall_le_one (η ^ 2)) hM0 (smallBall_ge (Nat.cast_pos.mp hM0) hMη)
    (Nat.one_le_pow 4 m hm0) (Nat.one_le_pow 4 L hL) (card_windowSites_le y₀ m)
    (card_readFrames_le hL hNf y₀ m) (card_readCells_le hL hNf y₀ m)
  rw [Nat.cast_pow] at h3
  exact h3

end Chance

end

end Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
