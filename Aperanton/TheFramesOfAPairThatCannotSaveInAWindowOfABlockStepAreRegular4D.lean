/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D
/-!
# The frames of a pair that cannot save energy in a window of a block step are regular

Namespace `Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a coarse field `V`, on a torus of four
dimensions with at least four coarse sites along every axis. `siteEnergy α₁ α₂ L U r V y` is the
energy of a coarse site (root 2997), `siteCost α₁ α₂ L U r V y` the part of the energy of all sites
that reads the frame of `y`: `α₂ / L ^ 2` times the energy of this frame on the links of its cube,
and `α₁` times the noises of the four coarse links from `y` and the four to `y`. `CannotSave` says
that no change of the pair inside a window lowers the energy there by more than `δ` (root 2999).
`Within n y y'` says that `y'` lies at most `n` steps from `y` along every axis, and `size` is the
sum over the four directions of the root of the sum of `‖v - 1‖ ^ 4` over the links of the cube.

## What it proves

1. `wordMean_out`, `wordMean_in`, `siteCost_eq`: the eight coarse links at `y` read the frame of `y`
   on the places of its own block, and the cost of this frame is `frameCost` of the cube, times
   `α₂ / L ^ 2`.
2. `siteCost_le_of_cannotSave`: for a pair that cannot save `δ` in a window no other frame of a
   coarse site inside lowers its cost by more than `δ`.
3. `corner_le_of_near`: the energy of a frame is at most `(87480 + 1 / α₂) e L ^ 2` if the energies
   near its site are at most `e`.
4. `exists_regular_const`: THE FRAMES ARE REGULAR. There is a number `C`, for given `α₁` and `α₂`,
   such that for every side `L`, every torus and every coarse field a frame whose cost cannot be
   lowered by more than `δ`, near which the energies are at most `e` with `C e ≤ 1`, has a size of
   at most `C (e + δ L ^ 2)`.

## The proof

The framed lines of the links from `y` start in the block of `y`, and those of the links to `y` end
there, so all eight words are functions of the places of one block. The window sums differ in the
energies of `y` and of the four sites before it alone when the frame of `y` is changed. Then
`regular_frame` of `AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D` is applied, with
its small numbers read from the energies near `y`.

## The row

Root 2999 bounds the energy of a pair that cannot save. The size in the fourth powers is what the
comparison of two pairs needs, and it does not follow from the energy alone.

## The constants at the values the hypotheses force

`C e ≤ 1`. AGAINST THE QUANTITY IT STANDS BESIDE: over a coarse field with plaquettes at most `t`
the energies deep in a window are of the order `t ^ 2` by root 2999, times the size of the window;
`δ` enters with `L ^ 2`, since the energy of a frame has the factor `1 / L ^ 2`.

## The controls

All links, frames and coarse links one: the size is zero. The forged claim leaves `δ L ^ 2` out: a
frame moved at one fine place refutes it for large `L`.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`behind`; `ahead_behind`; `behind_ahead`; `oneBack`; `prev`; `shift_prev`; `one_ne_zero_zmod`;
`prev_ne`; `shift_ne`; `norm_boxLine`; `pullWords`; `pullLinks`; `norm_pullWords`; `norm_pullLinks`;
`pullWords_congr`; `framedLine_at`; `pullWord_out`; `pullWord_in`; `sum_behind`; `oneBack_le`;
`wordMean_out`; `wordMean_in`; `noise_star`; `frameCost_congr`; `linkNoise`; `siteCost`;
`cornerEnergy_congr`; `linkNoise_congr`; `siteCost_eq`; `prev_pt`; `sum_window_one`;
`sum_window_two`; `siteCost_le_of_cannotSave`; `card_sites_cubeBox`; `midBlock_subset`;
`frameCost_le_of_low`; `inner_star_star`; `regular_site`; `one_sub_inner_le`; `cornerEnergy_le`;
`Within`; `within_self`; `within_add`; `within_shift`; `within_prev`; `within_near`; `parts_le`;
`energy_le_of_near`; `corner_le_of_near`; `exists_regular_const`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every coarse
field; `α₁ > 0`, `α₂ > 0`.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt along_pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN mem_boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (blockCorner
  pt_inj stepMean_eq card_boxN su2_line_spread_le)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up dn mem_sites mem_links up_mem_sites up_self
  up_of_ne up_dn dn_up dn_self dn_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn energy size LeastFrame)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame_spec)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D

/-! ## Section 1. The words that the frame of a coarse site turns -/

section Words

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The place `n` steps behind along an axis. -/
def behind (a : Pt) (ν : Fin 4) (n : ℕ) : Pt := Function.update a ν (a ν - n)

theorem ahead_behind {a : Pt} {ν : Fin 4} {n : ℕ} (h : n ≤ a ν) :
    ahead (behind a ν n) ν n = a := by
  unfold ahead behind
  rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel h, Function.update_eq_self]

theorem behind_ahead (a : Pt) (ν : Fin 4) (n : ℕ) : behind (ahead a ν n) ν n = a := by
  unfold ahead behind
  rw [Function.update_self, Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]

/-- The coarse place one step behind the middle one. -/
def oneBack (ν : Fin 4) : Pt := Function.update (fun _ ↦ 1) ν 0

/-- **(1) `prev`.** The coarse site one step before `y` along the axis `ν`. -/
def prev (y : Site4D Nc) (ν : Fin 4) : Site4D Nc := pt (before y) (oneBack ν)

theorem shift_prev (y : Site4D Nc) (ν : Fin 4) : shiftSite4D (prev y ν) ν = y := by
  have h1 : oneBack ν ν = 0 := Function.update_self _ _ _
  have h : up (oneBack ν) ν = fun _ ↦ 1 := funext fun i ↦ by
    by_cases hi : i = ν
    · subst hi
      exact (up_self _ _).trans (congrArg (fun x ↦ x + 1) h1)
    · exact (up_of_ne _ hi).trans (Function.update_of_ne hi _ _)
  exact (shift_pt _ _ _).trans ((congrArg (pt (before y)) h).trans (pt_before y))

theorem one_ne_zero_zmod (h4 : ∀ μ, 4 ≤ Nc μ) (ν : Fin 4) : (1 : ZMod (Nc ν)) ≠ 0 := fun h ↦ by
  have h3 : ((1 : ℕ) : ZMod (Nc ν)) = ((0 : ℕ) : ZMod (Nc ν)) := by
    rw [Nat.cast_one, Nat.cast_zero, h]
  have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  have h6 := h4 ν
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h5
  exact one_ne_zero h5

theorem prev_ne (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc) (ν : Fin 4) : prev y ν ≠ y := fun h ↦ by
  have h1 := congrFun h ν
  have h2 : oneBack ν ν = 0 := Function.update_self _ _ _
  change y ν - 1 + ((oneBack ν ν : ℕ) : ZMod (Nc ν)) = y ν at h1
  rw [h2, Nat.cast_zero, add_zero] at h1
  refine one_ne_zero_zmod h4 ν ?_
  linear_combination -h1

theorem shift_ne (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc) (ν : Fin 4) : shiftSite4D y ν ≠ y :=
  fun h ↦ by
  have h1 := congrFun h ν
  unfold shiftSite4D at h1
  rw [Function.update_self] at h1
  refine one_ne_zero_zmod h4 ν ?_
  linear_combination h1

theorem norm_boxLine {u : LinkField} (hu : UnitLinks u) (ν : Fin 4) (a : Pt) (n : ℕ) :
    ‖boxLine u ν a n‖ = 1 := by
  induction n with
  | zero => exact norm_one
  | succ n ih =>
    change ‖boxLine u ν a n * u ν (ahead a ν n)‖ = 1
    rw [norm_mul, ih, hu, one_mul]

/-- **(1) `pullWords`.** The words that the frame of `y` turns, at the places of its block: those of
    the coarse links from `y`, and the stars of those of the coarse links to `y`. -/
def pullWords (L : ℕ) (y : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : Fin 4 ⊕ Fin 4 → Pt → ℍ
  | Sum.inl ν => fun a ↦
    boxLine (boxField L y U) ν a L * boxFrame L y r (shiftSite4D y ν) (ahead a ν L)
  | Sum.inr ν => fun a ↦
    star (boxLine (boxField L y U) ν (behind a ν L) L) * boxFrame L y r (prev y ν) (behind a ν L)

/-- **(1) `pullLinks`.** The coarse links at `y`, those to `y` with the star. -/
def pullLinks (y : Site4D Nc) (V : Link4D Nc → SU2Group) : Fin 4 ⊕ Fin 4 → ℍ
  | Sum.inl ν => quat (V (y, ν))
  | Sum.inr ν => star (quat (V (prev y ν, ν)))

theorem norm_pullWords (L : ℕ) (y : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (j : Fin 4 ⊕ Fin 4) (a : Pt) :
    ‖pullWords L y U r j a‖ = 1 := by
  have hu := unitLinks_boxField (Nf := Nf) L y U
  rcases j with ν | ν
  · change ‖boxLine (boxField L y U) ν a L * boxFrame L y r (shiftSite4D y ν) (ahead a ν L)‖ = 1
    rw [norm_mul, norm_boxLine hu, unitFrame_boxFrame L y r, one_mul]
  · change ‖star (boxLine (boxField L y U) ν (behind a ν L) L) *
      boxFrame L y r (prev y ν) (behind a ν L)‖ = 1
    rw [norm_mul, norm_star, norm_boxLine hu, unitFrame_boxFrame L y r, one_mul]

theorem norm_pullLinks (y : Site4D Nc) (V : Link4D Nc → SU2Group) (j : Fin 4 ⊕ Fin 4) :
    ‖pullLinks y V j‖ = 1 := by
  rcases j with ν | ν
  · exact norm_quat _
  · exact (norm_star _).trans (norm_quat _)

/-- The words of a site do not read its own frame. -/
theorem pullWords_congr (h4 : ∀ μ, 4 ≤ Nc μ) {y : Site4D Nc}
    {r r' : Site4D Nc × Site4D Nf → SU2Group}
    (h : ∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) (U : Link4D Nf → SU2Group) :
    pullWords L y U r' = pullWords L y U r := by
  funext j a
  rcases j with ν | ν
  · exact congrArg (fun x : ℍ ↦ boxLine (boxField L y U) ν a L * x)
      (congrArg quat (h _ (shift_ne h4 y ν) _))
  · exact congrArg (fun x : ℍ ↦ star (boxLine (boxField L y U) ν (behind a ν L) L) * x)
      (congrArg quat (h _ (prev_ne h4 y ν) _))

/-- The framed line of a coarse link from a coarse site near `y`, in the letters of the box. -/
theorem framedLine_at (y y' : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ν : Fin 4) (a : Pt) :
    quat (framedLine L U r (y', ν) (pt (cubeBase L y) a)) =
      star (boxFrame L y r y' a) * boxLine (boxField L y U) ν a L *
        boxFrame L y r (shiftSite4D y' ν) (ahead a ν L) := by
  change quat ((r (y', pt (cubeBase L y) a))⁻¹ * axisHol U (pt (cubeBase L y) a) ν L *
    r (shiftSite4D y' ν, along (pt (cubeBase L y) a) ν L)) = _
  rw [quat_mul, quat_mul, quat_inv_star, line_place, along_pt]
  rfl

/-- The framed word of a coarse link from `y`. -/
theorem pullWord_out (y : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ν : Fin 4) (b : Pt) :
    star (boxFrame L y r y b) * pullWords L y U r (Sum.inl ν) b =
      quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) :=
  (mul_assoc _ _ _).symm.trans (framedLine_at y y U r ν b).symm

/-- The framed word of a coarse link to `y` is the star of a framed line. -/
theorem pullWord_in (y : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ν : Fin 4) {b : Pt} (hb : b ∈ midBlock L) :
    star (boxFrame L y r y b) * pullWords L y U r (Sum.inr ν) b =
      star (quat (framedLine L U r (prev y ν, ν) (pt (cubeBase L y) (behind b ν L)))) := by
  rw [framedLine_at, shift_prev, ahead_behind (mem_midBlock.mp hb ν).1, star_mul, star_mul,
    star_star]
  rfl

/-- The middle block moved back by its side along an axis. -/
theorem sum_behind {E : Type*} [AddCommMonoid E] (L : ℕ) (ν : Fin 4) (F : Pt → E) :
    ∑ b ∈ midBlock L, F (behind b ν L) = ∑ a ∈ boxN (blockCorner L (oneBack ν)) L, F a := by
  have mem_back : ∀ a : Pt, a ∈ boxN (blockCorner L (oneBack ν)) L ↔
      ∀ μ, L * oneBack ν μ ≤ a μ ∧ a μ < L * oneBack ν μ + L := fun a ↦ mem_boxN
  have bν : oneBack ν ν = 0 := Function.update_self _ _ _
  have bo : ∀ μ, μ ≠ ν → oneBack ν μ = 1 := fun μ hμ ↦ Function.update_of_ne hμ _ _
  have k1 : ∀ a ∈ boxN (blockCorner L (oneBack ν)) L, ahead a ν L ∈ midBlock L := by
    intro a ha
    have h1 := (mem_back a).mp ha
    refine mem_midBlock.mpr fun μ ↦ ?_
    have h2 := h1 μ
    by_cases hμ : μ = ν
    · rw [hμ] at h2 ⊢
      rw [bν] at h2
      have e : ahead a ν L ν = a ν + L := Function.update_self _ _ _
      rw [e]
      omega
    · rw [bo μ hμ] at h2
      have e : ahead a ν L μ = a μ := Function.update_of_ne hμ _ _
      rw [e]
      omega
  have k2 : ∀ b ∈ midBlock L, behind b ν L ∈ boxN (blockCorner L (oneBack ν)) L := by
    intro b hb
    have h1 := mem_midBlock.mp hb
    refine (mem_back _).mpr fun μ ↦ ?_
    have h2 := h1 μ
    by_cases hμ : μ = ν
    · rw [hμ] at h2 ⊢
      have e : behind b ν L ν = b ν - L := Function.update_self _ _ _
      rw [bν, e]
      omega
    · have e : behind b ν L μ = b μ := Function.update_of_ne hμ _ _
      rw [bo μ hμ, e]
      omega
  exact sum_nbij' (fun b ↦ behind b ν L) (fun a ↦ ahead a ν L) k2 k1
    (fun b hb ↦ ahead_behind (mem_midBlock.mp hb ν).1) (fun a _ ↦ behind_ahead a ν L)
    fun _ _ ↦ rfl

theorem oneBack_le (ν μ : Fin 4) : oneBack ν μ ≤ 1 := by
  by_cases hi : μ = ν
  · rw [hi]
    exact (Function.update_self ν 0 _).le.trans (Nat.zero_le 1)
  · exact (Function.update_of_ne hi _ _).le

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(1) `wordMean_out`.** The mean of a coarse link from `y`. -/
theorem wordMean_out (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (ν : Fin 4) : wordMean (midBlock L) (pullWords L y U r (Sum.inl ν)) (boxFrame L y r y) =
      stepMean L (blockWeight L) U r (y, ν) := by
  rw [stepMean_box hL hNf h4]
  unfold wordMean baseMean boxMean
  rw [card_midBlock]
  refine congrArg (fun s : ℍ ↦ ((L : ℝ) ^ 4)⁻¹ • s) (sum_congr rfl fun a _ ↦ ?_)
  exact (mul_assoc _ _ _).symm

/-- **(1) `wordMean_in`.** The mean of a coarse link to `y`, with the star. -/
theorem wordMean_in (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (ν : Fin 4) : wordMean (midBlock L) (pullWords L y U r (Sum.inr ν)) (boxFrame L y r y) =
      star (stepMean L (blockWeight L) U r (prev y ν, ν)) := by
  have h := stepMean_eq (Nf := Nf) hL hNf (before y) (c := oneBack ν)
    (fun μ ↦ by have h1 := oneBack_le ν μ; have h2 := h4 μ; omega) ν U r
  have h' : stepMean L (blockWeight L) U r (prev y ν, ν) =
      ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ boxN (blockCorner L (oneBack ν)) L,
        quat (framedLine L U r (prev y ν, ν) (pt (cubeBase L y) a)) := by
    rw [card_boxN, Nat.cast_pow] at h
    exact h
  rw [h', Quaternion.star_smul, star_sum, ← sum_behind L ν fun a ↦
    star (quat (framedLine L U r (prev y ν, ν) (pt (cubeBase L y) a)))]
  unfold wordMean baseMean
  rw [card_midBlock]
  exact congrArg (fun s : ℍ ↦ ((L : ℝ) ^ 4)⁻¹ • s) (sum_congr rfl fun b hb ↦
    pullWord_in y U r ν hb)

end Words

/-! ## Section 2. The energy that one frame moves -/

section Cost

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L : ℕ}

theorem noise_star (M q : ℍ) : noise (star M) (star q) = noise M q := by
  have h : inner ℝ (star M) (star q) = inner ℝ M q := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  unfold noise
  rw [norm_star, h]

theorem frameCost_congr {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {a : ℝ}
    {W : ι → Pt → ℍ} {V : ι → ℍ} {u : LinkField} {χ χ' : Pt → ℍ} (hA : A ⊆ sites k)
    (h : ∀ z ∈ sites k, χ z = χ' z) : frameCost k A a W V u χ = frameCost k A a W V u χ' := by
  unfold frameCost
  rw [boxSum_congr_frame h]
  refine congrArg (fun s : ℝ ↦ boxSum k (turn χ' u) + a * s) (sum_congr rfl fun j _ ↦
    congrArg (fun m : ℍ ↦ noise m (V j)) ?_)
  exact congrArg (fun s : ℍ ↦ (#A : ℝ)⁻¹ • s) (sum_congr rfl fun b hb ↦
    congrArg (fun x : ℍ ↦ star x * W j b) (h b (hA hb)))

/-- The noise of one coarse link, by its first site and its axis. -/
def linkNoise (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν)))

/-- **(2) `siteCost`.** THE PART OF THE ENERGY THAT READS THE FRAME OF `y`: its links in the cube,
    and the noises of the eight coarse links at `y`. -/
def siteCost (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) : ℝ :=
  α₂ * (cornerEnergy (cubeLinks L) U r y / (L : ℝ) ^ 2) +
    α₁ * ∑ ν, (linkNoise L U r V y ν + linkNoise L U r V (prev y ν) ν)

/-- The energy of the frames of a site reads these frames only. -/
theorem cornerEnergy_congr {y : Site4D Nc} {r r' : Site4D Nc × Site4D Nf → SU2Group}
    (h : ∀ z, r' (y, z) = r (y, z)) (U : Link4D Nf → SU2Group) :
    cornerEnergy (cubeLinks L) U r' y = cornerEnergy (cubeLinks L) U r y := by
  unfold cornerEnergy
  refine sum_congr rfl fun e _ ↦ ?_
  rw [h, h]

/-- The noise of a coarse link reads the frames of its two ends only. -/
theorem linkNoise_congr {y : Site4D Nc} {ν : Fin 4} {r r' : Site4D Nc × Site4D Nf → SU2Group}
    (h : ∀ z, r' (y, z) = r (y, z)) (h' : ∀ z, r' (shiftSite4D y ν, z) = r (shiftSite4D y ν, z))
    (U : Link4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    linkNoise L U r' V y ν = linkNoise L U r V y ν := by
  refine congrArg (fun m : ℍ ↦ noise m (quat (V (y, ν)))) ?_
  refine sum_congr rfl fun z _ ↦ congrArg (fun g : SU2Group ↦ blockWeight L (y, ν) z • quat g) ?_
  change (r' (y, z))⁻¹ * axisHol U z ν L * r' (shiftSite4D y ν, along z ν L) =
    (r (y, z))⁻¹ * axisHol U z ν L * r (shiftSite4D y ν, along z ν L)
  rw [h, h']

variable [∀ μ, NeZero (Nc μ)]

/-- **(2) `siteCost_eq`.** This part of the energy is the cost of the frame in the box, times
    `α₂ / L ^ 2`. -/
theorem siteCost_eq {α₁ α₂ : ℝ} (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    siteCost α₁ α₂ L U r V y = α₂ / (L : ℝ) ^ 2 * frameCost (cubeBox L) (midBlock L)
      (α₁ / α₂ * (L : ℝ) ^ 2) (pullWords L y U r) (pullLinks y V) (boxField L y U)
        (boxFrame L y r y) := by
  have e1 : ∑ ν, noise (wordMean (midBlock L) (pullWords L y U r (Sum.inl ν))
      (boxFrame L y r y)) (pullLinks y V (Sum.inl ν)) = ∑ ν, linkNoise L U r V y ν :=
    sum_congr rfl fun ν _ ↦ by
      rw [wordMean_out hL hNf h4]
      rfl
  have e2 : ∑ ν, noise (wordMean (midBlock L) (pullWords L y U r (Sum.inr ν))
      (boxFrame L y r y)) (pullLinks y V (Sum.inr ν)) = ∑ ν, linkNoise L U r V (prev y ν) ν :=
    sum_congr rfl fun ν _ ↦ by
      rw [wordMean_in hL hNf h4]
      exact noise_star _ _
  unfold siteCost frameCost
  rw [cornerEnergy_box hL hNf h4, Fintype.sum_sum_type, e1, e2, sum_add_distrib]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h : α₂ / (L : ℝ) ^ 2 * (α₁ / α₂ * (L : ℝ) ^ 2) = α₁ := by
    have p1 : (L : ℝ) ^ 2 ≠ 0 := (pow_pos hL' 2).ne'
    have p2 : α₂ / (L : ℝ) ^ 2 * (α₁ / α₂ * (L : ℝ) ^ 2) =
        α₂ / α₂ * ((L : ℝ) ^ 2 / (L : ℝ) ^ 2) * α₁ := by ring
    rw [p2, div_self h₂.ne', div_self p1, one_mul, one_mul]
  linear_combination (-(∑ ν, linkNoise L U r V y ν +
    ∑ ν, linkNoise L U r V (prev y ν) ν)) * h

end Cost

/-! ## Section 3. A pair that cannot save in a window has no frame that can be lowered -/

section Window

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {α₁ α₂ δ : ℝ}
  {y₀ : Site4D Nc} {m : ℕ} {U : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {c : Pt}

omit [∀ μ, NeZero (Nc μ)] in
/-- The coarse site one step before a place of a window. -/
theorem prev_pt (y₀ : Site4D Nc) (hc : ∀ μ, 1 ≤ c μ) (ν : Fin 4) :
    prev (pt y₀ c) ν = pt y₀ (dn c ν) := funext fun μ ↦ by
  change y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) - 1 + ((oneBack ν μ : ℕ) : ZMod (Nc μ)) =
    y₀ μ + ((dn c ν μ : ℕ) : ZMod (Nc μ))
  have h1 := hc μ
  by_cases hμ : μ = ν
  · have e1 : oneBack ν μ = 0 := by
      rw [hμ]
      exact Function.update_self _ _ _
    have e2 : dn c ν μ = c μ - 1 := by
      rw [hμ]
      exact dn_self c ν
    rw [e1, e2, Nat.cast_sub h1, Nat.cast_zero, Nat.cast_one]
    ring
  · have e1 : oneBack ν μ = 1 := Function.update_of_ne hμ _ _
    rw [e1, dn_of_ne _ hμ, Nat.cast_one]
    ring

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- A sum over a window of a function that lives at one place. -/
theorem sum_window_one (hm : ∀ μ, m + 1 < Nc μ) (hc : c ∈ Win 1 m) {f : Site4D Nc → ℝ}
    (hf : ∀ y, y ≠ pt y₀ c → f y = 0) : ∑ b ∈ Win 1 m, f (pt y₀ b) = f (pt y₀ c) := by
  refine sum_eq_single_of_mem c hc fun b hb hbc ↦ hf _ fun h ↦ hbc ?_
  exact pt_inj (fun μ ↦ by have h1 := (mem_win.mp hb μ).2; have h2 := hm μ; omega)
    (fun μ ↦ by have h1 := (mem_win.mp hc μ).2; have h2 := hm μ; omega) h

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- A sum over a window of a function that lives at one place and at the place before it. -/
theorem sum_window_two (hm : ∀ μ, m + 1 < Nc μ) (hc : c ∈ Win 2 (m - 1)) (ν : Fin 4)
    {f : Site4D Nc → ℝ} (hf : ∀ y, y ≠ pt y₀ c → shiftSite4D y ν ≠ pt y₀ c → f y = 0) :
    ∑ b ∈ Win 1 m, f (pt y₀ b) = f (pt y₀ c) + f (prev (pt y₀ c) ν) := by
  have hc1 := mem_win.mp hc
  have hc2 : c ∈ Win 1 m := mem_win.mpr fun μ ↦ by
    have h1 := hc1 μ
    omega
  have hd : dn c ν ∈ Win 1 m := mem_win.mpr fun μ ↦ by
    have h1 := hc1 μ
    by_cases hμ : μ = ν
    · rw [hμ, dn_self]
      rw [hμ] at h1
      omega
    · rw [dn_of_ne _ hμ]
      omega
  have hne : c ≠ dn c ν := fun h ↦ by
    have h1 := congrFun h ν
    have h2 := hc1 ν
    rw [dn_self] at h1
    omega
  rw [prev_pt y₀ (fun μ ↦ by have h1 := hc1 μ; omega)]
  refine sum_eq_add_of_mem c (dn c ν) hc2 hd hne fun b hb hbc ↦ hf _ (fun h ↦ hbc.1 ?_)
    fun h ↦ hbc.2 ?_
  · exact pt_inj (fun μ ↦ by have h1 := (mem_win.mp hb μ).2; have h2 := hm μ; omega)
      (fun μ ↦ by have h1 := hc1 μ; have h2 := hm μ; omega) h
  · have h3 : (pt y₀ (up b ν) : Site4D Nc) = pt y₀ c := (shift_pt y₀ b ν).symm.trans h
    have h4 : up b ν = c := pt_inj (fun μ ↦ by
      have h1 := (mem_win.mp hb μ).2
      have h2 := hm μ
      by_cases hμ : μ = ν
      · rw [hμ, up_self]
        rw [hμ] at h1 h2
        omega
      · rw [up_of_ne _ hμ]
        omega) (fun μ ↦ by have h1 := hc1 μ; have h2 := hm μ; omega) h3
    rw [← h4, dn_up]

omit [∀ μ, NeZero (Nc μ)] in
/-- **(3) `siteCost_le_of_cannotSave`.** If no change inside the window saves more than `δ`, then no
    change of the frame of one coarse site in it lowers the cost of this frame by more than `δ`. -/
theorem siteCost_le_of_cannotSave (hm : ∀ μ, m + 1 < Nc μ)
    (h : CannotSave α₁ α₂ L y₀ m δ U r V) (hc : c ∈ Win 2 (m - 1))
    (hr : ∀ y', y' ≠ pt y₀ c → ∀ z, r' (y', z) = r (y', z)) :
    siteCost α₁ α₂ L U r V (pt y₀ c) ≤ siteCost α₁ α₂ L U r' V (pt y₀ c) + δ := by
  have h1 := h U r' (fun _ _ _ ↦ rfl) fun y' hy' z ↦ hr y' (hy' c hc) z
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
  have e3 : ∑ b ∈ Win 1 m, siteEnergy α₁ α₂ L U r' V (pt y₀ b) -
      ∑ b ∈ Win 1 m, siteEnergy α₁ α₂ L U r V (pt y₀ b) =
        siteCost α₁ α₂ L U r' V (pt y₀ c) - siteCost α₁ α₂ L U r V (pt y₀ c) := by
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
  linarith

end Window

/-! ## Section 4. The frame of a coarse site that cannot be lowered is regular -/

section Site

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {α₁ α₂ δ b τ e : ℝ}
  {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}
  {y : Site4D Nc}

theorem card_sites_cubeBox (L : ℕ) : (#(sites (cubeBox L)) : ℝ) = 81 * (L : ℝ) ^ 4 := by
  have h : #(sites (cubeBox L)) = (3 * L) ^ 4 := by
    unfold sites cubeBox
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  rw [h]
  push_cast
  ring

theorem midBlock_subset (L : ℕ) : midBlock L ⊆ sites (cubeBox L) := fun a ha ↦
  mem_sites.mpr fun μ ↦ by
    have h := (mem_midBlock.mp ha μ).2
    change a μ < 3 * L
    omega

/-- **(4) `frameCost_le_of_low`.** If no other frame of `y` lowers its part of the energy by more
    than `δ`, then no frame of the box costs less than that of `y` by more than `δ L ^ 2 / α₂`. -/
theorem frameCost_le_of_low (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ)
    (hlow : ∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
      siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) {ζ : Pt → ℍ} (hζ : UnitFrame ζ) :
    frameCost (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (pullWords L y U r) (pullLinks y V)
        (boxField L y U) (boxFrame L y r y) ≤
      frameCost (cubeBox L) (midBlock L) (α₁ / α₂ * (L : ℝ) ^ 2) (pullWords L y U r)
        (pullLinks y V) (boxField L y U) ζ + δ * ((L : ℝ) ^ 2 / α₂) := by
  classical
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have l2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hL' 2
  obtain ⟨r₀, hr₀⟩ := exists_family (Nf := Nf) hL hNf h4 y hζ
  obtain ⟨r', hr'⟩ : ∃ r' : Site4D Nc × Site4D Nf → SU2Group,
      ∀ p, r' p = if p.1 = y then r₀ p else r p := ⟨_, fun _ ↦ rfl⟩
  have off : ∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z) := fun y' hy' z ↦
    (hr' (y', z)).trans (ite_eq_right hy')
  have on : ∀ a, boxFrame L y r' y a = boxFrame L y r₀ y a := fun a ↦
    congrArg quat ((hr' (y, _)).trans (ite_eq_left rfl))
  have h1 := hlow r' off
  rw [siteCost_eq h₂ hL hNf h4, siteCost_eq h₂ hL hNf h4, pullWords_congr h4 off] at h1
  have h2 := frameCost_congr (a := α₁ / α₂ * (L : ℝ) ^ 2) (W := pullWords L y U r)
    (V := pullLinks y V) (u := boxField L y U) (midBlock_subset L) fun a ha ↦
      (on a).trans (hr₀ a ha)
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (div_pos l2 h₂).le
  have h5 : (L : ℝ) ^ 2 / α₂ * (α₂ / (L : ℝ) ^ 2) = 1 := by
    rw [div_mul_div_comm, mul_comm, div_self (mul_pos h₂ l2).ne']
  rw [mul_add, ← mul_assoc, ← mul_assoc, h5, one_mul, one_mul, mul_comm ((L : ℝ) ^ 2 / α₂) δ]
    at h3
  exact h3

theorem inner_star_star (a b : ℍ) : inner ℝ (star a) (star b) = inner ℝ a b := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- **(4) `regular_site`.** Proposition C at one coarse site: if the field has a small energy in the
    cube, the frame of the site a small sum of its links, the eight means are near their coarse
    links, and no other frame of the site costs less by more than `δ`, then the field has a small
    size in this frame. -/
theorem regular_site (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (hE : energy (cubeBox L) (boxField L y U) ≤ 1 / 200000000)
    (hQ : cornerEnergy (cubeLinks L) U r y ≤ b * (L : ℝ) ^ 2)
    (hτ : ∀ ν, 1 - inner ℝ (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) ≤ τ ∧
      1 - inner ℝ (stepMean L (blockWeight L) U r (prev y ν, ν)) (quat (V (prev y ν, ν))) ≤ τ)
    (hs : 256 * (1600000 * (1 + α₁ / α₂)) ^ 2 * (1664 * b + 2 * τ) ≤ 1)
    (hlow : ∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
      siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) :
    size (cubeBox L) (turn (boxFrame L y r y) (boxField L y U)) ≤
      960 * energy (cubeBox L) (boxField L y U) +
        61440 * (α₁ / α₂) ^ 2 * (1664 * b + 2 * τ) + 6 * (δ * ((L : ℝ) ^ 2 / α₂)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have l2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hL' 2
  rw [cornerEnergy_box hL hNf h4] at hQ
  refine regular_frame (W := pullWords L y U r) (V := pullLinks y V) (fun _ ↦ by
    change 0 < 3 * L
    omega) (fun _ _ ↦ Nat.le_succ _) hL' (card_midBlock L) (card_sites_cubeBox L).le
    (midBlock_subset L) (div_pos h₁ h₂) (norm_pullWords L y U r) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      norm_num) (Sum.inl 0) (norm_pullLinks y V) (unitLinks_boxField L y U) hE
    (unitFrame_boxFrame L y r y) hQ (fun j ↦ ?_) hs fun ζ hζ ↦ ?_
  · rcases j with ν | ν
    · rw [wordMean_out hL hNf h4]
      exact (hτ ν).1
    · rw [wordMean_in hL hNf h4]
      have h : inner ℝ (star (stepMean L (blockWeight L) U r (prev y ν, ν)))
          (pullLinks y V (Sum.inr ν)) =
            inner ℝ (stepMean L (blockWeight L) U r (prev y ν, ν)) (quat (V (prev y ν, ν))) :=
        inner_star_star _ _
      rw [h]
      exact (hτ ν).2
  · exact frameCost_le_of_low h₂ hL hNf h4 hlow hζ

/-- **(4) `one_sub_inner_le`.** The mean of a coarse link is near its value, by its noise and the
    energies of the frames of its two ends. -/
theorem one_sub_inner_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (ν : Fin 4) :
    1 - inner ℝ (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) ≤
      linkNoise L U r V y ν + 66 / (L : ℝ) ^ 2 * (cornerEnergy (cubeLinks L) U r y +
        cornerEnergy (cubeLinks L) U r (shiftSite4D y ν)) := by
  have h1 := su2_line_spread_le (Nf := Nf) hL hNf (before y) (c := fun _ ↦ 1) (fun _ ↦ le_rfl)
    (fun μ ↦ h4 μ) ν U r (norm_quat (V (y, ν)))
  have h2 := stepMean_eq (Nf := Nf) hL hNf (before y) (c := fun _ ↦ 1)
    (fun μ ↦ lt_of_lt_of_le (by norm_num) (h4 μ)) ν U r
  rw [pt_before] at h1 h2
  have hA : (boxN (blockCorner L fun _ ↦ 1) L).Nonempty := card_pos.mp (by
    rw [card_boxN]
    positivity)
  have h3 := two_mul_one_sub_inner (A := boxN (blockCorner L fun _ ↦ 1) L)
    (X := fun a ↦ quat (framedLine L U r (y, ν) (pt (blockBase L (before y)) a))) hA
    (fun _ ↦ norm_quat _) (norm_quat (V (y, ν)))
  have h5 : baseMean (boxN (blockCorner L fun _ ↦ 1) L)
      (fun a ↦ quat (framedLine L U r (y, ν) (pt (blockBase L (before y)) a))) =
        stepMean L (blockWeight L) U r (y, ν) := h2.symm
  rw [h5] at h3
  have h6 := h3.trans_le h1
  have h7 : 132 / (L : ℝ) ^ 2 = 2 * (66 / (L : ℝ) ^ 2) := by ring
  rw [h7, mul_assoc] at h6
  have h8 : linkNoise L U r V y ν =
      noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) := rfl
  rw [h8]
  linarith

/-- **(4) `cornerEnergy_le`.** The energy of the frames of a coarse site, by the plaquettes of its
    cube and the excess of these frames. -/
theorem cornerEnergy_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hE : energy (cubeBox L) (boxField L y U) ≤ 1 / 200000000) :
    cornerEnergy (cubeLinks L) U r y ≤ frameExcess L U r y +
      1080 * (L : ℝ) ^ 2 * energy (cubeBox L) (boxField L y U) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨χ, h1, _, h3, _, _⟩ := exists_leastFrame_spec (unitLinks_boxField (Nf := Nf) L y U)
    (k := cubeBox L) (fun _ ↦ by
      change 0 < 3 * L
      omega) (fun _ _ ↦ Nat.le_succ _) (by linarith)
  have h5 := (leastCorner_le_box hL hNf h4 y U h1).trans
    (boxSum_le_size hL' (card_sites_cubeBox L).le _)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 9 * (L : ℝ) ^ 2)
  unfold frameExcess
  linarith

end Site

/-! ## Section 5. The small numbers from the energies near the site -/

section Near

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- **(5) `Within`.** The coarse site `y'` lies at most `n` steps from `y` along every axis. -/
def Within (n : ℕ) (y y' : Site4D Nc) : Prop :=
  ∃ t : Pt, (∀ μ, t μ ≤ 2 * n) ∧ ∀ μ, y' μ + (n : ZMod (Nc μ)) = y μ + ((t μ : ℕ) : ZMod (Nc μ))

theorem within_self (n : ℕ) (y : Site4D Nc) : Within n y y :=
  ⟨fun _ ↦ n, fun _ ↦ Nat.le_mul_of_pos_left n two_pos, fun _ ↦ rfl⟩

theorem within_add {n n' : ℕ} {y y' y'' : Site4D Nc} (h : Within n y y')
    (h' : Within n' y' y'') : Within (n + n') y y'' := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨t', ht', e'⟩ := h'
  refine ⟨fun μ ↦ t μ + t' μ, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 := ht μ
    have h2 := ht' μ
    change t μ + t' μ ≤ 2 * (n + n')
    omega
  · have h1 := e μ
    have h2 := e' μ
    push_cast
    linear_combination h1 + h2

theorem within_shift (y : Site4D Nc) (ν : Fin 4) : Within 1 y (shiftSite4D y ν) := by
  have h1 : ∀ μ, up (fun _ ↦ 1) ν μ ≤ 2 := fun μ ↦ by
    by_cases hμ : μ = ν
    · rw [hμ]
      exact (up_self _ _).le
    · exact (up_of_ne _ hμ).le.trans one_le_two
  refine ⟨up (fun _ ↦ 1) ν, h1, fun μ ↦ ?_⟩
  by_cases hμ : μ = ν
  · subst hμ
    have e1 : up (fun _ ↦ 1) μ μ = 1 + 1 := up_self _ _
    have e2 : shiftSite4D y μ μ = y μ + 1 := Function.update_self _ _ _
    rw [e1, e2]
    push_cast
    ring
  · have e1 : up (fun _ ↦ 1) ν μ = 1 := up_of_ne _ hμ
    have e2 : shiftSite4D y ν μ = y μ := Function.update_of_ne hμ _ _
    rw [e1, e2]

theorem within_prev (y : Site4D Nc) (ν : Fin 4) : Within 1 y (prev y ν) := by
  have h1 : ∀ μ, oneBack ν μ ≤ 2 := fun μ ↦ by
    by_cases hμ : μ = ν
    · rw [hμ]
      exact (Function.update_self ν 0 _).le.trans (Nat.zero_le 2)
    · exact (Function.update_of_ne hμ _ _).le.trans one_le_two
  refine ⟨oneBack ν, h1, fun μ ↦ ?_⟩
  change y μ - 1 + ((oneBack ν μ : ℕ) : ZMod (Nc μ)) + ((1 : ℕ) : ZMod (Nc μ)) =
    y μ + ((oneBack ν μ : ℕ) : ZMod (Nc μ))
  push_cast
  ring

theorem within_near (y : Site4D Nc) {c : Pt} (hc : c ∈ nearSites) :
    Within 1 y (pt (before y) c) := by
  refine ⟨c, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h := mem_range.mp (Fintype.mem_piFinset.mp hc μ)
    omega
  · change y μ - 1 + ((c μ : ℕ) : ZMod (Nc μ)) + ((1 : ℕ) : ZMod (Nc μ)) =
      y μ + ((c μ : ℕ) : ZMod (Nc μ))
    push_cast
    ring

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ e : ℝ} {U : Link4D Nf → SU2Group}
  {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group} {y : Site4D Nc}

omit [∀ μ, NeZero (Nc μ)] in
/-- **(5) `parts_le`.** The three parts of a small energy of a coarse site. -/
theorem parts_le (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L)
    (h : siteEnergy α₁ α₂ L U r V y ≤ e) : blockPlaq L U y ≤ e ∧
      (∀ ν, linkNoise L U r V y ν ≤ e / α₁) ∧ frameExcess L U r y ≤ e / α₂ * (L : ℝ) ^ 2 := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast hL) 2
  have p1 := blockPlaq_nonneg L U y
  have p2 := siteNoise_nonneg L U r V y
  have p3 := frameExcess_nonneg L U r y
  have p4 := mul_nonneg h₁.le p2
  have p5 := mul_nonneg h₂.le (div_nonneg p3 hL'.le)
  unfold siteEnergy at h
  refine ⟨by linarith, fun ν ↦ ?_, ?_⟩
  · have h3 : linkNoise L U r V y ν ≤ siteNoise L U r V y :=
      single_le_sum (f := fun ν ↦ noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))))
        (fun _ _ ↦ noise_nonneg (norm_quat _)) (mem_univ ν)
    rw [le_div_iff₀ h₁, mul_comm]
    exact (mul_le_mul_of_nonneg_left h3 h₁.le).trans (by linarith)
  · have h3 : α₂ * (frameExcess L U r y / (L : ℝ) ^ 2) ≤ e := by linarith
    have h5 : frameExcess L U r y = α₂ * (frameExcess L U r y / (L : ℝ) ^ 2) *
        ((L : ℝ) ^ 2 / α₂) := by
      have h6 : α₂ * (frameExcess L U r y / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 / α₂) =
          frameExcess L U r y * (α₂ / α₂) * ((L : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
      rw [h6, div_self h₂.ne', div_self hL'.ne', mul_one, mul_one]
    rw [h5]
    refine (mul_le_mul_of_nonneg_right h3 (div_pos hL' h₂).le).trans (le_of_eq ?_)
    ring

/-- The energy of the field in a cube, by the energies of its coarse sites. -/
theorem energy_le_of_near (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : ∀ y', Within 1 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) :
    energy (cubeBox L) (boxField L y U) ≤ 81 * e := by
  refine (energy_box_le hL hNf h4 y U).trans ?_
  refine (sum_le_sum fun c hc ↦ (parts_le h₁ h₂ hL (h _ (within_near y hc))).1).trans
    (le_of_eq ?_)
  rw [sum_const, card_nearSites, nsmul_eq_mul]
  norm_num

/-- **(5) `corner_le_of_near`.** The energy of the frames of a site, by the energies near it. -/
theorem corner_le_of_near (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (he : 81 * e ≤ 1 / 200000000)
    (h : ∀ y', Within 1 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) :
    cornerEnergy (cubeLinks L) U r y ≤ (87480 + 1 / α₂) * e * (L : ℝ) ^ 2 := by
  have hE := energy_le_of_near h₁ h₂ hL hNf h4 h
  have h3 := cornerEnergy_le (r := r) hL hNf h4 (hE.trans he)
  have h5 := (parts_le h₁ h₂ hL (h y (within_self 1 y))).2.2
  have h6 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1080 * (L : ℝ) ^ 2)
  have h7 : (87480 + 1 / α₂) * e * (L : ℝ) ^ 2 =
      e / α₂ * (L : ℝ) ^ 2 + 1080 * (L : ℝ) ^ 2 * (81 * e) := by ring
  rw [h7]
  linarith

/-- **(5) `exists_regular_const`.** THE FRAMES OF A PAIR THAT CANNOT SAVE ARE REGULAR. There is a
    number for `α₁` and `α₂` alone such that for every side of the blocks, every torus, every pair
    and every coarse field: if the energies of the coarse sites within two steps of `y` are at most
    a small `e`, and no other frame of `y` lowers the energy by more than `δ`, then the size of the
    field in the frame of `y` is at most the number times `e + δ L ^ 2`. -/
theorem exists_regular_const (h₁ : 0 < α₁) (h₂ : 0 < α₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
      (y : Site4D Nc) (e δ : ℝ), 0 < L → (∀ μ, Nf μ = L * Nc μ) → (∀ μ, 4 ≤ Nc μ) → 0 ≤ e →
        0 ≤ δ → C * e ≤ 1 →
          (∀ y', Within 2 y y' → siteEnergy α₁ α₂ L U r V y' ≤ e) →
            (∀ r', (∀ y', y' ≠ y → ∀ z, r' (y', z) = r (y', z)) →
              siteCost α₁ α₂ L U r V y ≤ siteCost α₁ α₂ L U r' V y + δ) →
                size (cubeBox L) (turn (boxFrame L y r y) (boxField L y U)) ≤
                  C * (e + δ * (L : ℝ) ^ 2) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1928 * (87480 + 1 / α₂) + 2 / α₁ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 256 * (1600000 * (1 + α₁ / α₂)) ^ 2 := ⟨_, rfl⟩
  have a1 : 0 < α₁ / α₂ := div_pos h₁ h₂
  have a2 : 0 < 1 / α₂ := one_div_pos.mpr h₂
  have a3 : 0 < 2 / α₁ := div_pos two_pos h₁
  have K0 : 0 < K := by
    rw [hK]
    positivity
  have M0 : 0 < M := by
    rw [hM]
    positivity
  have a4 : 0 < (α₁ / α₂) ^ 2 := pow_pos a1 2
  refine ⟨16200000000 + M * K + (77760 + 61440 * (α₁ / α₂) ^ 2 * K) + 6 / α₂, by positivity, ?_⟩
  intro L Nf Nc _ _ U r V y e δ hL hNf h4 e0 d0 hC hnear hlow
  have q1 : 0 ≤ M * K * e := by positivity
  have q2 : 0 ≤ (77760 + 61440 * (α₁ / α₂) ^ 2 * K) * e := by positivity
  have q3 : 0 ≤ 6 / α₂ * e := by positivity
  have hC' : 16200000000 * e + M * K * e + (77760 + 61440 * (α₁ / α₂) ^ 2 * K) * e +
      6 / α₂ * e ≤ 1 := by
    refine le_trans (le_of_eq ?_) hC
    ring
  have c1 : 81 * e ≤ 1 / 200000000 := by linarith
  have c2 : M * K * e ≤ 1 := by linarith
  -- the sites one step from `y` see small energies too
  have near1 : ∀ y₁, Within 1 y y₁ → ∀ y', Within 1 y₁ y' → siteEnergy α₁ α₂ L U r V y' ≤ e :=
    fun y₁ h y' h' ↦ hnear y' (within_add h h')
  have hE := energy_le_of_near h₁ h₂ hL hNf h4 (near1 y (within_self 1 y))
  have hQ : ∀ y₁, Within 1 y y₁ →
      cornerEnergy (cubeLinks L) U r y₁ ≤ (87480 + 1 / α₂) * e * (L : ℝ) ^ 2 := fun y₁ h ↦
    corner_le_of_near h₁ h₂ hL hNf h4 c1 (near1 y₁ h)
  have l2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast hL) 2
  have hT : ∀ y₁ ν, Within 1 y y₁ → Within 1 y (shiftSite4D y₁ ν) →
      1 - inner ℝ (stepMean L (blockWeight L) U r (y₁, ν)) (quat (V (y₁, ν))) ≤
        e / α₁ + 132 * ((87480 + 1 / α₂) * e) := fun y₁ ν h h' ↦ by
    have h3 := one_sub_inner_le (U := U) (r := r) (V := V) hL hNf h4 y₁ ν
    have h5 := (parts_le h₁ h₂ hL (near1 y₁ h y₁ (within_self 1 y₁))).2.1 ν
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (hQ y₁ h) (hQ _ h'))
      (by positivity : 0 ≤ 66 / (L : ℝ) ^ 2)
    have h7 : 66 / (L : ℝ) ^ 2 * ((87480 + 1 / α₂) * e * (L : ℝ) ^ 2 +
        (87480 + 1 / α₂) * e * (L : ℝ) ^ 2) =
          132 * ((87480 + 1 / α₂) * e) * ((L : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
    rw [h7, div_self l2.ne', mul_one] at h6
    linarith
  have e1 : 1664 * ((87480 + 1 / α₂) * e) + 2 * (e / α₁ + 132 * ((87480 + 1 / α₂) * e)) =
      K * e := by
    rw [hK]
    ring
  have h8 := regular_site (b := (87480 + 1 / α₂) * e)
    (τ := e / α₁ + 132 * ((87480 + 1 / α₂) * e)) h₁ h₂ hL hNf h4 (hE.trans c1)
    (hQ y (within_self 1 y)) (fun ν ↦ ⟨hT y ν (within_self 1 y) (within_shift y ν),
      hT (prev y ν) ν (within_prev y ν) (by
        rw [shift_prev]
        exact within_self 1 y)⟩) (by
      rw [e1, ← hM, ← mul_assoc]
      exact c2) hlow
  rw [e1] at h8
  have h9 : 0 ≤ (16200000000 + M * K + (77760 + 61440 * (α₁ / α₂) ^ 2 * K)) *
      (δ * (L : ℝ) ^ 2) := by positivity
  have h10 : 960 * energy (cubeBox L) (boxField L y U) ≤ 77760 * e := by linarith
  have q4 : 0 ≤ 16200000000 * e := by linarith
  have h11 : (16200000000 + M * K + (77760 + 61440 * (α₁ / α₂) ^ 2 * K) + 6 / α₂) *
      (e + δ * (L : ℝ) ^ 2) = 16200000000 * e + M * K * e + 6 / α₂ * e +
        (77760 * e + 61440 * (α₁ / α₂) ^ 2 * (K * e)) + 6 * (δ * ((L : ℝ) ^ 2 / α₂)) +
          (16200000000 + M * K + (77760 + 61440 * (α₁ / α₂) ^ 2 * K)) * (δ * (L : ℝ) ^ 2) := by
    ring
  rw [h11]
  linarith

end Near

end

end Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
