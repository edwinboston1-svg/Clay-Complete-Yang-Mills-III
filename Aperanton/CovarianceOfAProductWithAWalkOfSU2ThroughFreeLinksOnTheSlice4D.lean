/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovarianceOfAProductWithASquareOfSU2PeeledOnTheSlice4D
import Aperanton.SecondMomentOfAWalkOfSU2ThatMayRepeatTheLinksOffItsFreeSet4D

/-!
# The covariance of a product with a walk of SU(2) through free links on the slice

## What it binds
`abs_cov_peel` of root 2018; `su2_abs_integral_spinChar_walk_le_rep` of root 2020; `walkVal`,
`continuous_walkVal`, `level_one_four_le`, `level_two_four_le`, `charPlaq_sq_eq`,
`trace_slotRho_prod_re` of root 2016; `spinChar_one` of root 1989; `spinLevel_one_nonneg` of
root 1999; `MutuallyFree` of root 1972; `slotRho` of root 1998; `spatW` of
`Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides, a mutually
free set `T` of links and a walk `g` whose links in `T` are different and that holds every link
of `T`, with `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f` against
it:

* the mean of the character of the walk against a continuous `Φ` free of `T` is at most
  `2 (0.5251) ^ card T ⟨|Φ|⟩` in size;
* for continuous `F`, `H` free of `T`:
  `|q ⟨χ_g F H⟩ − ⟨χ_g F⟩ ⟨H⟩| ≤ 2 (0.5251) ^ card T ⟨|F (q H − ⟨H⟩)|⟩`;
* for a continuous `Φ ≥ 0` free of `T` the second moment of the character of the walk is at
  least `(1 − 3 (0.2035) ^ card T) ⟨Φ⟩`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its form with the bar `1/50` (root 1994): in the sum of squares of root 2015 the entry
`q G_ij − g_i g_j` of two members of the index set of which one is a walk with free links off
the other, and the diagonal of the remainder, where the second moments of the members of the
index set are subtracted and enter at their lower ends.

## What it proves
* `abs_level_one_four_le`: the level of the spin one half is at most `0.5251` in size on
  `0 ≤ κ ≤ 1.31828`.
* `su2_abs_integral_walk_le_window`, `su2_abs_integral_trace_le_window`: the mean of a walk.
* `su2_abs_cov_walk_le`, `su2_abs_cov_trace_le`: the covariance of a product with a walk.
* `su2_integral_walk_sq_ge_rep`, `su2_integral_walk_sq_ge_window_rep`,
  `su2_integral_trace_sq_ge_window_rep`: the lower end of the second moment of a walk.

## From which hypotheses
The sides of the slice are even; `32956/100000 ≤ β ≤ 32957/100000` (`β ≥ 0` in the statement
with a bound `u` of the level); the links of the walk in `T` are different, `T` is mutually
free and the walk holds every link of `T`; the functions are continuous and free of the links
of `T`.

## The domain of the theorems
SU(2) at Wilson's weight on a slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.CovarianceWithAWalk4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_nonneg)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksThatRepeatLinks4D (su2_abs_integral_spinChar_walk_le_rep)
open Aperanton.CovarianceWithASquarePeeled4D (abs_cov_peel)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (slotRho)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The level of the spin one half is at most `0.5251` in size on `0 ≤ κ ≤ 1.31828`. -/
theorem abs_level_one_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 131828 / 100000) :
    |spinLevel 1 κ| ≤ 5251 / 10000 := by
  rw [abs_of_nonneg (spinLevel_one_nonneg h0)]
  exact level_one_four_le h0 h

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. The mean of a walk through free links -/

/-- **The mean of the character of a walk through free links.** For SU(2) at Wilson's weight
with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides: for a walk whose links in the mutually
free set `T` are different and that holds every link of `T`, and a continuous `Φ` free of the
links of `T`, the integral of the character at the member along the walk times `Φ` against the
weight of the slice is at most `2 (0.5251) ^ card T` times the integral of `|Φ|`. -/
theorem su2_abs_integral_walk_le_window (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, χ (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      2 * (5251 / 10000) ^ T.card *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have h := su2_abs_integral_spinChar_walk_le_rep hM hβ 1 hT hnd hTg hΦc hΦ
    (u := 5251 / 10000) fun κ h0 h4 ↦ abs_level_one_four_le h0 (by linarith)
  simp only [spinChar_one] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The same mean in the form of roots 1998 and 2010**: the real part of the trace of the
product of the matrices of the links of the walk. -/
theorem su2_abs_integral_trace_le_window (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * (5251 / 10000) ^ T.card *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  simp only [trace_slotRho_prod_re]
  exact su2_abs_integral_walk_le_window hM hβ1 hβ2 hT hnd hTg hΦc hΦ

/-! ## Section 2. The covariance of a product with a walk -/

/-- **The covariance of a product with a walk through free links.** For SU(2) at Wilson's
weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides: for a walk `g` whose links in the
mutually free set `T` are different and that holds every link of `T`, and continuous `F`, `H`
free of the links of `T`, with `q` the integral of the weight of the slice:
`|q ⟨χ_g F H⟩ − ⟨χ_g F⟩ ⟨H⟩| ≤ 2 (0.5251) ^ card T ⟨|F (q H − ⟨H⟩)|⟩`. -/
theorem su2_abs_cov_walk_le (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e x) = F V)
    (hH : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal g V) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal g V) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * (5251 / 10000) ^ T.card *
        ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
            ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal g V) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have hb := su2_abs_integral_walk_le_window hM hβ1 hβ2 hT hnd hTg hΨc fun e he V x ↦ by
    simp only [hF e he V x, hH e he V x]
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 0) (ω := 2 * (5251 / 10000) ^ T.card)
    (by simpa only [sub_zero] using hb)
  rw [abs_zero, zero_mul, add_zero] at h
  exact h

/-- **The same covariance in the form of roots 1998 and 2010.** -/
theorem su2_abs_cov_trace_le (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e x) = F V)
    (hH : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re * F V * H V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re * F V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * (5251 / 10000) ^ T.card *
        ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
            ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  simp only [trace_slotRho_prod_re]
  exact su2_abs_cov_walk_le hM hβ1 hβ2 hT hnd hTg hFc hHc hF hH

/-! ## Section 3. The lower end of the second moment of a walk -/

/-- **The lower end of the second moment of a walk.** For a walk whose links in the mutually
free set `T` are different and that holds every link of `T`, and a continuous `Φ ≥ 0` free of
the links of `T`: the integral of the square of the character at the member along the walk
times `Φ` against the weight of the slice is at least `1 − 3 u ^ card T` times the integral of
`Φ`, with `u` a bound of the level of the spin one on `[0, 4 β]`. -/
theorem su2_integral_walk_sq_ge_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel 2 κ| ≤ u) :
    (1 - 3 * u ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spinChar 2 (walkVal g V) :=
    (continuous_spinChar 2).comp (continuous_walkVal g)
  have h := su2_abs_integral_spinChar_walk_le_rep hM hβ 2 hT hnd hTg hΦc hΦ hu
  have habs : (fun V : Link3D M → SU2Group ↦ |Φ V| * spatW SU2Group (wilsonP χ β) V) =
      fun V ↦ Φ V * spatW SU2Group (wilsonP χ β) V := by
    funext V
    rw [abs_of_nonneg (hΦ0 V)]
  rw [habs] at h
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦
      Φ V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (hΦc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    ((hS.mul hΦc).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V =
      Φ V * spatW SU2Group (wilsonP χ β) V +
        spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
    rw [charPlaq_sq_eq]
    ring
  have h' : |∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      u ^ T.card * 3 *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    refine h.trans (le_of_eq ?_)
    norm_num
  rw [hsplit]
  linarith [(abs_le.mp h').1]

/-- **The lower end of the second moment on the window of the first rung**: at least
`1 − 3 (0.2035) ^ card T` times the integral of `Φ`. -/
theorem su2_integral_walk_sq_ge_window_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    (1 - 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) :=
  su2_integral_walk_sq_ge_rep hM (by linarith) hT hnd hTg hΦc hΦ hΦ0
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)

/-- **The same lower end in the form of roots 1998 and 2010**: the square of the real part of
the trace of the product of the matrices of the links of the walk. -/
theorem su2_integral_trace_sq_ge_window_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    (1 - 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re ^ 2 * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  simp only [trace_slotRho_prod_re]
  exact su2_integral_walk_sq_ge_window_rep hM hβ1 hβ2 hT hnd hTg hΦc hΦ hΦ0

end

end Aperanton.CovarianceWithAWalk4D
