/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D
import Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D
/-!
# The cells of a block step with held frames are near one reference, except with a small chance

Namespace
`Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D`.

## What it binds

One block step of the side `L = 2 ^ J` in SU(2) with frames, over a held coarse field `V`, at the
coupling `β` of Wilson's weight. `cellWeight` is the weight of the fine links and the frames,
`held L b` the pull `exp (- b |s - 1| ^ 2)` on the frame `s` of every fine site in its own block.
`NearRef L y ε x p` says that the links of the cube of the coarse site `y` and the frames of the
coarse sites near it are within `ε` of those of the reference `p`. `CannotSave` says of a pair of a
fine field and frames that no change inside a window lowers its energy by more than `δ`, and
`innerSites` are the fine sites in the blocks of the inner coarse places of the window.

## What it proves

1. `cellWeight_turn`, `canSave_turn`: the weight and the event to be able to save do not change
   under the turns of the fine sites.
2. `exists_least_pair`: OVER EVERY COARSE FIELD THERE IS A LEAST PAIR, which cannot save anything in
   any window, and whose own frames are all the unit.
3. `nearRef_of_turn`: two pairs that are one up to a turn within `σ`, one with own frames within `ρ`
   of the unit and one with own frames at the unit, are within `3 (σ + ρ)` of each other.
4. `chance_off_reference`: AT EVERY OUTSIDE THE CELLS DEEP IN A WINDOW ARE NEAR THE REFERENCE. The
   coarse field has plaquettes of at most `t` in a window of `m` coarse sites a side, the reference
   is any pair that cannot save `δ` there with own frames at the unit. For all values of the
   variables off a set that holds the inner cells and all that the turns of their sites touch, the
   chance that some cell at least `8 + 12 k + R` coarse places inside the wall is not within
   `3 (σ + ρ)` of the reference is at most `exp (12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4)` and the
   number of the inner sites times `exp (32 - b ρ ^ 2) M ^ 8`.

## The proof

The total energy has a least point by compactness, and a turn brings its own frames to the unit. A
pair that cannot save and the reference are one up to a turn, by the uniqueness of such pairs over a
coarse field of small plaquettes. The own frames of both near the unit put the turn near the unit.
The chance to be able to save is that of the law without the pulls, and the own frames are rarely
far from the unit.

## The row

This is the first of the two statements on one ball of cells by which two outsides are exchanged
across a clean layer: a cell that is not clean is rare, at every outside, once the coarse field is
clean. The reference is one for all outsides, all couplings and all windows.

## The constants at the values the hypotheses force

`C (J + 1) ^ 6 (t ^ 2 m ^ 4 + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4) ≤ 1` and
`σ ^ 2 ≥ C (J + 1) ^ 2 m ^ 4 (L ^ 6 δ + L ^ 4 exp (- R / (C (J + 1) ^ 2)))`. AGAINST THE QUANTITY
THEY STAND BESIDE: the coarse plaquettes may be a power of `1 / log L`; with `δ` a power of `1 / L`
and `β` above a higher power of `L` the chance is below every power of `1 / β`.

## The controls

The reference itself is within zero of itself. The forged claim leaves the condition on the own
frames out: the reference after a turn of the fine sites is one with it up to a turn.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`frameEnergy_turned`; `linkLaw_turned`; `frameMass_turned`; `cellWeight_turn`; `canSave_turn`;
`exists_least_pair`; `NearRef`; `nearBlock_own`; `nearRef_of_turn`; `exists_own_place`;
`innerSites`; `mem_innerSites`; `card_innerSites_le`; `held_eq_ofReal`; `chance_off_reference`.

## The domain of the statements

Every torus with `Nf = 2 ^ J Nc`, `J > 0`, a window of `m + 4` coarse sites at most the side of the
torus; every coarse field with small plaquettes in the window and any values beyond; every coupling
`β ≥ 1`; every outside.
-/

set_option autoImplicit false

namespace Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D



noncomputable section

open MeasureTheory Function
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (NearBlock
  cubeLinks coarseOf blockWeight frameEnergy frameEnergy_gauge linkLaw linkLaw_gauge frameHaar
  integral_reframe continuous_frameExp_right frameDensity)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy
  siteEnergy_congr)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (stepWeight norm_mul_sub_le norm_inv_sub_eq)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (turnedField
  turnedFrames cannotSave_turned turnedField_inv turnedFrames_inv)
open Aperanton.AtEveryOutsideTheFieldOfABlockStepIsOneFieldUpToATurnExceptWithASmallChance4D
  (OneUpToATurn two_pairs_one_of_plaquettes canSave isOpen_canSave chance_of_canSave)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-! ## 1. The weight of a step does not change under the turns of the fine sites -/

section Invariance

theorem frameEnergy_turned (L : ℕ) (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    frameEnergy χ (cubeLinks L) (turnedField g U) (turnedFrames g r) =
      frameEnergy χ (cubeLinks L) U r := by
  have h := frameEnergy_gauge (charPlaq_conj SU2Group su2FundRep) (cubeLinks L) g
    (1 : Site4D Nc → SU2Group) U r
  have e : (fun x : Site4D Nc × Site4D Nf ↦ g x.2 * r x * ((1 : Site4D Nc → SU2Group) x.1)⁻¹) =
      turnedFrames g r := funext fun p ↦ by
    change g p.2 * r p * (1 : SU2Group)⁻¹ = g p.2 * r p
    rw [inv_one, mul_one]
  rw [e] at h
  exact h

omit [∀ μ, NeZero (Nc μ)] in
theorem linkLaw_turned (a : ℝ) (L : ℕ) (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    linkLaw χ a L (blockWeight L) (turnedField g U) (turnedFrames g r) ℓ v =
      linkLaw χ a L (blockWeight L) U r ℓ v := by
  have h := linkLaw_gauge (charPlaq_conj SU2Group su2FundRep) a L (blockWeight L) g
    (1 : Site4D Nc → SU2Group) U r ℓ v
  have e : (fun x : Site4D Nc × Site4D Nf ↦ g x.2 * r x * ((1 : Site4D Nc → SU2Group) x.1)⁻¹) =
      turnedFrames g r := funext fun p ↦ by
    change g p.2 * r p * (1 : SU2Group)⁻¹ = g p.2 * r p
    rw [inv_one, mul_one]
  have e2 : (1 : Site4D Nc → SU2Group) ℓ.1 * v *
      ((1 : Site4D Nc → SU2Group) (shiftSite4D ℓ.1 ℓ.2))⁻¹ = v := by
    change (1 : SU2Group) * v * (1 : SU2Group)⁻¹ = v
    rw [one_mul, inv_one, mul_one]
  rw [e, e2] at h
  exact h

theorem frameMass_turned (m : ℝ) (L : ℕ) (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group) :
    ∫ r, Real.exp (-(m * frameEnergy χ (cubeLinks L : Site4D Nc → _) (turnedField g U) r))
        ∂frameHaar SU2Group Nf Nc =
      ∫ r, Real.exp (-(m * frameEnergy χ (cubeLinks L : Site4D Nc → _) U r))
        ∂frameHaar SU2Group Nf Nc := by
  have h := integral_reframe (continuous_frameExp_right (continuous_charPlaq SU2Group su2FundRep)
    (cubeLinks L : Site4D Nc → _) m (turnedField g U)) g (1 : Site4D Nc → SU2Group)
  rw [← h]
  refine congrArg (fun F : (Site4D Nc × Site4D Nf → SU2Group) → ℝ ↦
    ∫ r, F r ∂frameHaar SU2Group Nf Nc) (funext fun r ↦ ?_)
  have e : (fun x : Site4D Nc × Site4D Nf ↦ g x.2 * r x * ((1 : Site4D Nc → SU2Group) x.1)⁻¹) =
      turnedFrames g r := funext fun p ↦ by
    change g p.2 * r p * (1 : SU2Group)⁻¹ = g p.2 * r p
    rw [inv_one, mul_one]
  rw [e, frameEnergy_turned]

/-- **THE WEIGHT OF A STEP DOES NOT CHANGE UNDER THE TURNS OF THE FINE SITES.** -/
theorem cellWeight_turn (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (g : Site4D Nf → SU2Group)
    (x : StepCell Nf Nc → SU2Group) :
    cellWeight α₁ α₂ β L V (turnCells g x) = cellWeight α₁ α₂ β L V x := by
  have h1 : wilsonBoltzmann4D χ β (turnedField g (fieldOf x)) = wilsonBoltzmann4D χ β (fieldOf x) :=
    wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj SU2Group su2FundRep) β g (fieldOf x)
  unfold cellWeight stepWeight frameDensity
  rw [fieldOf_turnCells, framesOf_turnCells, h1, frameEnergy_turned, frameMass_turned]
  simp only [linkLaw_turned]

omit [∀ μ, NeZero (Nc μ)] in
theorem canSave_turn (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ)
    (V : Link4D Nc → SU2Group) (g : Site4D Nf → SU2Group) (x : StepCell Nf Nc → SU2Group) :
    turnCells g x ∈ canSave Nf α₁ α₂ L y₀ m δ V ↔ x ∈ canSave Nf α₁ α₂ L y₀ m δ V := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := cannotSave_turned h fun z ↦ (g z)⁻¹
    rw [fieldOf_turnCells, framesOf_turnCells, turnedField_inv, turnedFrames_inv] at h1
    exact h1
  · exact cannotSave_turned h g

end Invariance

/-! ## 2. The least pair of a step, with its own frames at the unit -/

section Least

/-- **THE LEAST PAIR OVER A COARSE FIELD.** Over every coarse field there is a pair of a fine field
and frames that cannot save anything in any window, and all own frames of it are the unit. -/
theorem exists_least_pair (α₁ α₂ : ℝ) {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (V : Link4D Nc → SU2Group) : ∃ p : StepCell Nf Nc → SU2Group,
      (∀ (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ), (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ δ →
        CannotSave α₁ α₂ L y₀ m δ (fieldOf p) (framesOf p) V) ∧ ∀ z, ownFrame L p z = 1 := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : (StepCell Nf Nc → SU2Group) → ℝ, ∀ x, W x =
      ∑ y, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y := ⟨_, fun _ ↦ rfl⟩
  have hWc : Continuous W := by
    rw [funext hW]
    exact continuous_finsetSum _ fun y _ ↦ continuous_siteEnergy α₁ α₂ L V y
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hWc.continuousOn
  have hp' : ∀ x, W p ≤ W x := fun x ↦ isMinOn_iff.mp hp x (Set.mem_univ x)
  have low : ∀ (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ), (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ δ →
      CannotSave α₁ α₂ L y₀ m δ (fieldOf p) (framesOf p) V := by
    intro y₀ m δ hm d0 U' r' hU hr
    obtain ⟨x, hx⟩ : ∃ x : StepCell Nf Nc → SU2Group, x = Sum.elim U' r' := ⟨_, rfl⟩
    have hoff : ∀ i, i ∉ innerCells Nf L y₀ m → x i = p i := by
      rintro (⟨z, μ⟩ | ⟨y, z⟩) hi
      · rw [hx]
        exact hU z μ fun c hc h4 ↦ hi (mem_innerCells.mpr ⟨c, hc, h4⟩)
      · rw [hx]
        exact hr y (fun c hc h4 ↦ hi (mem_innerCells.mpr ⟨c, hc, h4⟩)) z
    have h1 := stepAgree_of_off y₀ hoff
    have h2 : ∑ y ∈ (windowSites y₀ m)ᶜ, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V y =
        ∑ y ∈ (windowSites y₀ m)ᶜ, siteEnergy α₁ α₂ L (fieldOf p) (framesOf p) V y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' := Finset.mem_compl.mp hy
      exact siteEnergy_congr hL hNf α₁ α₂ V (h1.link y hy') (h1.frame y hy') (h1.next y hy')
    have h3 := hp' x
    rw [hW, hW, ← Finset.sum_add_sum_compl (windowSites y₀ m),
      ← Finset.sum_add_sum_compl (windowSites y₀ m), h2, sum_windowSites hm, sum_windowSites hm]
      at h3
    have h4 : ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L (fieldOf x) (framesOf x) V (pt y₀ c) =
        ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U' r' V (pt y₀ c) := by
      rw [hx]
      rfl
    rw [h4] at h3
    linarith only [h3, d0]
  obtain ⟨g, hg⟩ : ∃ g : Site4D Nf → SU2Group, g = fun z ↦ (ownFrame L p z)⁻¹ := ⟨_, rfl⟩
  refine ⟨turnCells g p, fun y₀ m δ hm d0 ↦ cannotSave_turned (low y₀ m δ hm d0) g, fun z ↦ ?_⟩
  change g z * ownFrame L p z = 1
  rw [hg]
  exact inv_mul_cancel _

end Least

/-! ## 3. One up to a turn, with the own frames near the unit, is one -/

section Near

variable {L : ℕ}

/-- **`NearRef`.** The links of the cube of a coarse site and the frames of the coarse sites near it
are within `ε` of those of the reference `p`. -/
def NearRef (L : ℕ) (y : Site4D Nc) (ε : ℝ) (x p : StepCell Nf Nc → SU2Group) : Prop :=
  (∀ l ∈ cubeLinks L y, ‖quat (fieldOf x l) - quat (fieldOf p l)‖ ≤ ε) ∧
    ∀ y' z, NearBlock L y z → NearBlock L y' z →
      ‖quat (framesOf x (y', z)) - quat (framesOf p (y', z))‖ ≤ ε

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- A fine site is near its own block. -/
theorem nearBlock_own (L : ℕ) (z : Site4D Nf) : NearBlock L (coarseOf L z : Site4D Nc) z :=
  ⟨fun _ ↦ 1, fun μ ↦ by
    change (coarseOf L z : Site4D Nc) μ + 1 = (coarseOf L z : Site4D Nc) μ +
      ((1 : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_one]⟩

/-- **ONE UP TO A TURN, WITH OWN FRAMES NEAR THE UNIT, IS ONE.** Two pairs that are one up to a turn
within `σ`, the first with own frames within `ρ` of the unit and the second with own frames at the
unit, are within `3 (σ + ρ)` of each other. -/
theorem nearRef_of_turn {C : ℝ} {J m q R : ℕ} {y₀ : Site4D Nc} {δ σ ρ : ℝ}
    {x p : StepCell Nf Nc → SU2Group}
    (h : OneUpToATurn C J m q y₀ δ (fieldOf x) (fieldOf p) (framesOf x) (framesOf p))
    (σ0 : 0 ≤ σ) (ρ0 : 0 ≤ ρ)
    (hσ : C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * (((2 ^ J : ℕ) : ℝ) ^ 6 * δ +
      ((2 ^ J : ℕ) : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ≤ σ ^ 2)
    {c₀ : Pt} (hc : c₀ ∈ Win (q + R) (m - q - R)) (hp : ∀ z, ownFrame (2 ^ J) p z = 1)
    (hx : ∀ z, NearBlock (2 ^ J) (pt y₀ c₀) z → ‖quat (ownFrame (2 ^ J) x z) - 1‖ ≤ ρ) :
    NearRef (2 ^ J) (pt y₀ c₀) (3 * (σ + ρ)) x p := by
  classical
  obtain ⟨g, hg⟩ := h
  obtain ⟨s, s0, s1, s2, s3⟩ := hg R c₀ hc
  have hs : s ≤ σ := le_of_sq_le_sq (s1.trans hσ) σ0
  have near : ∀ z, NearBlock (2 ^ J) (pt y₀ c₀) z → ‖quat (g z) - 1‖ ≤ s + ρ := fun z hz ↦ by
    have h1 := s2 (coarseOf (2 ^ J) z) z hz (nearBlock_own (2 ^ J) z)
    have h2 : turnedFrames g (framesOf p) ((coarseOf (2 ^ J) z : Site4D Nc), z) = g z := by
      change g z * ownFrame (2 ^ J) p z = g z
      rw [hp, mul_one]
    rw [h2] at h1
    have h3 := hx z hz
    have h4 : ‖quat (ownFrame (2 ^ J) x z) - quat (g z)‖ ≤ s := h1
    have h5 := norm_sub_le_norm_sub_add_norm_sub (quat (g z)) (quat (ownFrame (2 ^ J) x z)) 1
    rw [norm_sub_rev (quat (g z)) (quat (ownFrame (2 ^ J) x z))] at h5
    linarith only [h3, h4, h5]
  refine ⟨fun l hl ↦ ?_, fun y' z hz hy ↦ ?_⟩
  · have h1 : ‖quat (fieldOf x l) - quat (turnedField g (fieldOf p) l)‖ ≤ s := by
      have h2 := (Finset.single_le_sum
        (f := fun l ↦ ‖quat (fieldOf x l) - quat (turnedField g (fieldOf p) l)‖ ^ 4)
          (fun l _ ↦ pow_nonneg (norm_nonneg _) 4) hl).trans s3
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) s0 (by norm_num)).mp h2
    have hl' : NearBlock (2 ^ J) (pt y₀ c₀) l.1 ∧
        NearBlock (2 ^ J) (pt y₀ c₀) (shiftSite4D l.1 l.2) := (Finset.mem_filter.mp hl).2
    have h3 : ‖quat (turnedField g (fieldOf p) l) - quat (fieldOf p l)‖ ≤ 2 * (s + ρ) := by
      have h4 := norm_mul_sub_le (g l.1 * fieldOf p l) (g (shiftSite4D l.1 l.2))⁻¹
        (1 * fieldOf p l) (1 : SU2Group)⁻¹
      have h5 := norm_mul_sub_le (g l.1) (fieldOf p l) 1 (fieldOf p l)
      have h6 : (1 : SU2Group) * fieldOf p l * (1 : SU2Group)⁻¹ = fieldOf p l := by
        rw [one_mul, inv_one, mul_one]
      rw [h6, norm_inv_sub_eq, quat_one] at h4
      rw [quat_one, sub_self, norm_zero, add_zero] at h5
      have h7 := near l.1 hl'.1
      have h8 := near (shiftSite4D l.1 l.2) hl'.2
      change ‖quat (g l.1 * fieldOf p l * (g (shiftSite4D l.1 l.2))⁻¹) - quat (fieldOf p l)‖ ≤ _
      linarith only [h4, h5, h7, h8]
    have h7 := norm_sub_le_norm_sub_add_norm_sub (quat (fieldOf x l))
      (quat (turnedField g (fieldOf p) l)) (quat (fieldOf p l))
    linarith only [h1, h3, h7, hs, ρ0]
  · have h1 := s2 y' z hz hy
    have h3 : ‖quat (turnedFrames g (framesOf p) (y', z)) - quat (framesOf p (y', z))‖ ≤ s + ρ := by
      have h5 := norm_mul_sub_le (g z) (framesOf p (y', z)) 1 (framesOf p (y', z))
      rw [quat_one, sub_self, norm_zero, add_zero, one_mul] at h5
      change ‖quat (g z * framesOf p (y', z)) - quat (framesOf p (y', z))‖ ≤ _
      exact h5.trans (near z hz)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (quat (framesOf x (y', z)))
      (quat (turnedFrames g (framesOf p) (y', z))) (quat (framesOf p (y', z)))
    linarith only [h1, h3, h7, hs, ρ0, σ0]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The own coarse place of a fine site near the coarse place `c` is next to `c`. -/
theorem exists_own_place (y₀ : Site4D Nc) {z : Site4D Nf} {c : Pt} (hc : ∀ μ, 1 ≤ c μ)
    (h : NearBlock L (pt y₀ c) z) : ∃ c' : Pt, (coarseOf L z : Site4D Nc) = pt y₀ c' ∧
      ∀ μ, c μ ≤ c' μ + 1 ∧ c' μ ≤ c μ + 1 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨fun μ ↦ c μ + (t μ : ℕ) - 1, funext fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 : c μ + (t μ : ℕ) - 1 + 1 = c μ + (t μ : ℕ) := by
      have h2 := hc μ
      omega
    have h2 : (coarseOf L z : Site4D Nc) μ + 1 =
        y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) + ((t μ : ℕ) : ZMod (Nc μ)) := ht μ
    have h3 : y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) + ((t μ : ℕ) : ZMod (Nc μ)) =
        y₀ μ + ((c μ + (t μ : ℕ) - 1 : ℕ) : ZMod (Nc μ)) + 1 := by
      have h4 : ((c μ + (t μ : ℕ) : ℕ) : ZMod (Nc μ)) =
          ((c μ + (t μ : ℕ) - 1 : ℕ) : ZMod (Nc μ)) + 1 :=
        (congrArg (Nat.cast (R := ZMod (Nc μ))) h1.symm).trans (Nat.cast_add_one _)
      rw [add_assoc, ← Nat.cast_add, h4, ← add_assoc]
    exact add_right_cancel (h2.trans h3)
  · have h2 := hc μ
    have h3 := (t μ).2
    change c μ ≤ c μ + (t μ : ℕ) - 1 + 1 ∧ c μ + (t μ : ℕ) - 1 ≤ c μ + 1
    omega

end Near

/-! ## 4. The chance at every outside -/

section Chance

/-- **`innerSites`.** The fine sites in the blocks of the inner coarse places of a window. -/
def innerSites (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) :
    Finset (Site4D Nf) :=
  @Finset.filter (Site4D Nf) (fun z ↦ ∃ c ∈ Win 2 (m - 1), (coarseOf L z : Site4D Nc) = pt y₀ c)
    (Classical.decPred _) Finset.univ

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_innerSites {L : ℕ} {y₀ : Site4D Nc} {m : ℕ} {z : Site4D Nf} :
    z ∈ innerSites Nf L y₀ m ↔ ∃ c ∈ Win 2 (m - 1), (coarseOf L z : Site4D Nc) = pt y₀ c := by
  unfold innerSites
  exact (@Finset.mem_filter (Site4D Nf) _ (Classical.decPred _) Finset.univ z).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem card_innerSites_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (m : ℕ) : (innerSites Nf L y₀ m).card ≤ 85 * (m ^ 4 * L ^ 4) := by
  classical
  refine (Finset.card_le_card_of_injOn (fun z ↦ (Sum.inl (z, 0) : StepCell Nf Nc))
    (fun z hz ↦ ?_) fun z _ z' _ h ↦ ?_).trans (card_readCells_le hL hNf y₀ m)
  · exact mem_readCells_link.mpr (mem_innerSites.mp hz)
  · exact congrArg Prod.fst (Sum.inl_injective h)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The pulls as one positive number. -/
theorem held_eq_ofReal (L : ℕ) (b : ℝ) (K : Finset (Site4D Nf)) (x : StepCell Nf Nc → SU2Group) :
    held L b K x =
      ENNReal.ofReal (∏ z ∈ K, Real.exp (-(b * ‖quat (ownFrame L x z) - 1‖ ^ 2))) := by
  unfold held pull
  exact (ENNReal.ofReal_prod_of_nonneg fun z _ ↦ (Real.exp_pos _).le).symm

/-- **THE CELLS OF A BLOCK STEP WITH HELD OWN FRAMES ARE NEAR ONE REFERENCE AT EVERY OUTSIDE, EXCEPT
WITH A SMALL CHANCE.** The coarse field `V` is held, with plaquettes of at most `t` in a window of
`m` coarse sites a side, and `C (J + 1) ^ 6 (t ^ 2 m ^ 4 + δ L ^ 2 + θ ^ k m ^ 4 L ^ 4) ≤ 1` for the
side `L = 2 ^ J` of the blocks. The reference `p` is any pair that cannot save `δ` in the window and
whose own frames are the unit. The law has Wilson's weight at the coupling `β`, the density of the
frames and the coarse links, and a pull of the sharpness `b` on every own frame. Then at every
outside `x₀` of a set `S` that holds the inner cells and all that the turns of their fine sites
touch, all links and frames at the coarse places at least `8 + 12 k + R` inside the wall are within
`3 (σ + ρ)` of the reference, except with a chance of at most
`exp (12 m ^ 4 - β δ / 2) M ^ (2040 m ^ 4 L ^ 4) + |I| exp (32 - b ρ ^ 2) M ^ 8`, where `|I|` is the
number of the inner fine sites. The numbers `C` and `θ < 1` depend on `α₁` and `α₂` alone. -/
theorem chance_off_reference {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ (J m k : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t δ : ℝ) (p : StepCell Nf Nc → SU2Group),
        0 < J → 0 < m → (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
          (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
            C * (((J : ℝ) + 1) ^ 6 * (t ^ 2 * (m : ℝ) ^ 4 + δ * ((2 ^ J : ℕ) : ℝ) ^ 2 +
              θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4))) ≤ 1 →
      CannotSave α₁ α₂ (2 ^ J) y₀ m δ (fieldOf p) (framesOf p) V →
      (∀ z, ownFrame (2 ^ J) p z = 1) →
      ∀ (M R : ℕ) (β b σ ρ : ℝ) (S : Finset (StepCell Nf Nc)) (x₀ : StepCell Nf Nc → SU2Group),
        1 ≤ β → 4 * (β * (128 + 12 * α₁ + 2592 * α₂) *
          ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) < M → 0 ≤ b → b ≤ (M : ℝ) ^ 2 → 0 ≤ σ → 0 ≤ ρ →
        C * (((J : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 4 * (((2 ^ J : ℕ) : ℝ) ^ 6 * δ +
          ((2 ^ J : ℕ) : ℝ) ^ 4 * Real.exp (-((R : ℝ) / (C * ((J : ℝ) + 1) ^ 2)))))) ≤ σ ^ 2 →
        innerCells Nf (2 ^ J) y₀ m ⊆ S →
        (∀ z ∈ innerSites Nf (2 ^ J) y₀ m, ∀ i : StepCell Nf Nc, TouchedBy z i → i ∈ S) →
        (∫⋯∫⁻_S, {x | ¬ ∀ c₀ ∈ Win (8 + 12 * k + R) (m - (8 + 12 * k) - R),
            NearRef (2 ^ J) (pt y₀ c₀) (3 * (σ + ρ)) x p}.indicator
              (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ β (2 ^ J) V x) *
                held (2 ^ J) b Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ ≤
          (ENNReal.ofReal (Real.exp (12 * (m : ℝ) ^ 4 - β / 2 * δ) *
              (M : ℝ) ^ (2040 * (m ^ 4 * (2 ^ J) ^ 4))) +
            (innerSites Nf (2 ^ J) y₀ m).card *
              ENNReal.ofReal (Real.exp (32 - b * ρ ^ 2) * (M : ℝ) ^ 8)) *
            (∫⋯∫⁻_S, (fun x ↦ ENNReal.ofReal (cellWeight α₁ α₂ β (2 ^ J) V x) *
              held (2 ^ J) b Finset.univ x) ∂fun _ ↦ probHaar SU2Group) x₀ := by
  obtain ⟨C, θ, C0, θ0, θ1, hC⟩ := two_pairs_one_of_plaquettes a₁ a₂
  refine ⟨C, θ, C0, θ0, θ1, ?_⟩
  intro J m k Nf Nc _ _ V y₀ t δ p hJ hm0 hNf hm t0 d0 hV hX hp hp1 M R β b σ ρ S x₀ hβ hM b0 hbM
    σ0 ρ0 hσ hS hT
  classical
  obtain ⟨I, hI⟩ : ∃ I, I = innerSites Nf (2 ^ J) y₀ m := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = canSave Nf α₁ α₂ (2 ^ J) y₀ m δ V := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (StepCell Nf Nc → SU2Group) → ℝ≥0∞, B = fun x ↦
      ENNReal.ofReal (cellWeight α₁ α₂ β (2 ^ J) V x) := ⟨_, rfl⟩
  have M0 : 0 < M := by
    have h1 : (0 : ℝ) ≤ 4 * (β * (128 + 12 * α₁ + 2592 * α₂) *
        ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4)) := by
      have h2 : 0 ≤ β := zero_le_one.trans hβ
      positivity
    exact Nat.cast_pos.mp (h1.trans_lt hM)
  have Bm : Measurable B := by
    rw [hB]
    exact (continuous_stepWeight α₁ α₂ β (2 ^ J) V).measurable.ennreal_ofReal
  have Bt : ∀ g x, B (turnCells g x) = B x := fun g x ↦ by
    rw [hB]
    change ENNReal.ofReal _ = ENNReal.ofReal _
    rw [cellWeight_turn]
  have Em : MeasurableSet E := by
    rw [hE]
    exact (isOpen_canSave α₁ α₂ (2 ^ J) y₀ m δ V).measurableSet
  have Et : ∀ g x, turnCells g x ∈ E ↔ x ∈ E := fun g x ↦ by
    rw [hE]
    exact canSave_turn α₁ α₂ (2 ^ J) y₀ m δ V g x
  -- the chance to save, with the pulls of the sites off the inner ones
  obtain ⟨h, hh⟩ : ∃ h : (StepCell Nf Nc → SU2Group) → ℝ, h = fun x ↦
      ∏ z ∈ Iᶜ, Real.exp (-(b * ‖quat (ownFrame (2 ^ J) x z) - 1‖ ^ 2)) := ⟨_, rfl⟩
  have hhm : Measurable h := by
    rw [hh]
    exact Finset.measurable_prod _ fun z _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_quat.sub continuous_const).norm.pow 2)).neg).measurable.comp
        (measurable_ownFrame z)
  have h0 : ∀ x, 0 < h x := fun x ↦ by
    rw [hh]
    exact Finset.prod_pos fun z _ ↦ Real.exp_pos _
  have hmove : ∀ x x' : StepCell Nf Nc → SU2Group,
      (∀ i, i ∉ innerCells Nf (2 ^ J) y₀ m → x' i = x i) → h x' ≤ Real.exp 0 * h x := by
    intro x x' hx
    rw [Real.exp_zero, one_mul, hh]
    refine le_of_eq (Finset.prod_congr rfl fun z hz ↦ ?_)
    have h1 : ownFrame (2 ^ J) x' z = ownFrame (2 ^ J) x z := by
      refine hx _ fun hi ↦ Finset.mem_compl.mp hz ?_
      rw [hI]
      exact mem_innerSites.mpr (mem_innerCells.mp hi)
    change Real.exp (-(b * ‖quat (ownFrame (2 ^ J) x' z) - 1‖ ^ 2)) =
      Real.exp (-(b * ‖quat (ownFrame (2 ^ J) x z) - 1‖ ^ 2))
    rw [h1]
  have e1 : (fun x ↦ ENNReal.ofReal (h x * cellWeight α₁ α₂ β (2 ^ J) V x)) = fun x ↦
      B x * held (2 ^ J) b Iᶜ x := funext fun x ↦ by
    rw [held_eq_ofReal, ENNReal.ofReal_mul (h0 x).le, hB, hh, mul_comm]
  have h1 := chance_of_canSave a₁ a₂ (δ := δ) y₀ V x₀ hm0 hNf hm hβ hM hS hhm h0 hmove
  rw [e1, ← hE, mul_zero, zero_add] at h1
  -- both events
  have hdis : Disjoint I Iᶜ := disjoint_compl_right
  have h2 := chance_bad_le (L := 2 ^ J) (b := b) (I := I) (fun z hz ↦ hT z (hI ▸ hz)) Bm Bt hdis
    Em Et h1 b0 ρ0 M0 hbM
  rw [Finset.union_compl, hB, hI] at h2
  refine le_trans ?_ h2
  refine lmarginal_mono (fun x ↦ ?_) x₀
  refine Set.indicator_le_indicator_of_subset (fun x hx ↦ ?_) (fun _ ↦ zero_le) x
  by_contra hno
  refine hx fun c₀ hc₀ ↦ ?_
  have hx1 : x ∉ E := fun h3 ↦ hno (Or.inl h3)
  have hx2 : ∀ z ∈ innerSites Nf (2 ^ J) y₀ m, ‖quat (ownFrame (2 ^ J) x z) - 1‖ ≤ ρ :=
    fun z hz ↦ not_lt.mp fun h3 ↦ hno (Or.inr ⟨z, hz, h3⟩)
  rw [hE] at hx1
  have hw := mem_win.mp hc₀
  refine nearRef_of_turn (hC J m k Nf Nc (fieldOf x) (fieldOf p) (framesOf x) (framesOf p) V y₀ t δ
    hJ hNf hm t0 d0 hV hX (not_not.mp hx1) hp) σ0 ρ0 hσ hc₀ hp1 fun z hz ↦ hx2 z ?_
  obtain ⟨c', h3, h4⟩ := exists_own_place y₀ (fun μ ↦ by
    have h5 := (hw μ).1
    omega) hz
  refine mem_innerSites.mpr ⟨c', mem_win.mpr fun μ ↦ ?_, h3⟩
  have h5 := hw μ
  have h6 := h4 μ
  omega

end Chance

end

end Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
