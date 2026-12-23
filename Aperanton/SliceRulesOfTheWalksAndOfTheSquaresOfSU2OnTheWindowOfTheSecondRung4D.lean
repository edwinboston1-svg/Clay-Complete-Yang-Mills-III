/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D
import Aperanton.CovarianceOfAProductWithAWalkOfSU2ThroughFreeLinksOnTheSlice4D

/-!
# The slice rules of the walks and of the squares of SU(2) on the window of the second rung

Namespace `Aperanton.SliceRulesAtTheSecondWindow4D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides, the rules
that roots 2017, 2018, 2020 and 2024 hold on the window of the first rung:

* `level_four_second_le`: on `0 ≤ κ ≤ 1.95568`, four times the right end of the window, the
  level of the spin one half is at most `0.6526` and of the spin one at most `0.3345`.
* `su2_abs_integral_walk_le_second`: the mean of the character of a walk through a mutually
  free set `T` of its links against a function free of `T` is at most `2 (0.6526) ^ card T` times
  the mean of the absolute value of the function.
* `su2_abs_cov_walk_le_second`: the covariance of a product with a walk through free links.
* `su2_integral_walk_sq_le_second`, `su2_integral_walk_sq_ge_second`: the second moment of a
  walk lies between `1 − 3 (0.3345) ^ card T` and `1 + 3 (0.3345) ^ card T`.
* `su2_abs_cov_square_le_second`: the covariance of a product with a square, the square
  peeled, with the centre `0.45345` and the half width `0.18185` (sides at least three).
* `su2_square_variance_le_second`: with `q` the integral of the weight of the slice and `⟨f⟩`
  the integral of `f` against it, `q ⟨χ_p²⟩ − ⟨χ_p⟩² ≤ 1.1274 q²` for every square `p`.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even (and at least three for a
square).

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: sums over pairs of the squares of covariances
of characters of walks under the weight of the slice at the couplings of this window.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.SliceRulesAtTheSecondWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksThatRepeatLinks4D (su2_abs_integral_spinChar_walk_le_rep
  su2_integral_walk_sq_le_rep)
open Aperanton.CovarianceWithAWalk4D (su2_integral_walk_sq_ge_rep)
open Aperanton.CovarianceWithASquarePeeled4D (abs_cov_peel)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The levels on the tilts up to four times the coupling -/

set_option maxHeartbeats 800000 in
-- two sums of fourteen terms in exact rationals
/-- **The levels of the spins one half and one on `0 ≤ κ ≤ 1.95568`**, four times the right
end of the window. -/
theorem level_four_second_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 195568 / 100000) :
    |spinLevel 1 κ| ≤ 6526 / 10000 ∧ |spinLevel 2 κ| ≤ 3345 / 10000 := by
  have hK : 2 * (195568 / 100000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  exact ⟨level_le_at 1 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]),
    level_le_at 2 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])⟩

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 2. The walks -/

/-- **The mean of the character of a walk through free links on the window of the second
rung.** -/
theorem su2_abs_integral_walk_le_second (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, χ (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      2 * (6526 / 10000) ^ T.card *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have h := su2_abs_integral_spinChar_walk_le_rep hM hβ 1 hT hnd hTg hΦc hΦ
    (u := 6526 / 10000) fun κ h0 h4 ↦ (level_four_second_le h0 (by linarith)).1
  simp only [spinChar_one] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The covariance of a product with a walk through free links on the window of the second
rung**: `|q ⟨χ_g F H⟩ − ⟨χ_g F⟩ ⟨H⟩| ≤ 2 (0.6526) ^ card T ⟨|F (q H − ⟨H⟩)|⟩`. -/
theorem su2_abs_cov_walk_le_second (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {T : Finset (Link3D M)}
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
      2 * (6526 / 10000) ^ T.card *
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
  have hb := su2_abs_integral_walk_le_second hM hβ1 hβ2 hT hnd hTg hΨc fun e he V x ↦ by
    simp only [hF e he V x, hH e he V x]
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 0) (ω := 2 * (6526 / 10000) ^ T.card)
    (by simpa only [sub_zero] using hb)
  rw [abs_zero, zero_mul, add_zero] at h
  exact h

/-- **The upper end of the second moment of a walk on the window of the second rung.** -/
theorem su2_integral_walk_sq_le_second (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (3345 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  su2_integral_walk_sq_le_rep hM (by linarith) hT hnd hTg hΦc hΦ hΦ0
    fun κ h0 h4 ↦ (level_four_second_le h0 (by linarith)).2

/-- **The lower end of the second moment of a walk on the window of the second rung.** -/
theorem su2_integral_walk_sq_ge_second (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    (1 - 3 * (3345 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) :=
  su2_integral_walk_sq_ge_rep hM (by linarith) hT hnd hTg hΦc hΦ hΦ0
    fun κ h0 h4 ↦ (level_four_second_le h0 (by linarith)).2

/-! ## Section 3. The squares -/

/-- **The covariance of a product with a square, the square peeled, on the window of the
second rung**: for `F`, `H` free of the four links of `p`,
`|q ⟨χ_p F H⟩ − ⟨χ_p F⟩ ⟨H⟩| ≤ 0.18185 ⟨|F (q H − ⟨H⟩)|⟩ + 0.45345 |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem su2_abs_cov_square_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e x) = F V)
    (hH : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      18185 / 100000 *
          ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        45345 / 100000 *
          |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, F V * H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
            (∫ V, F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 45345 / 100000) (ω := 18185 / 100000)
    (su2_integral_square_sub_le_second hM hM3 hβ1 hβ2 p hΨc fun e he V x ↦ by
      simp only [hF e he V x, hH e he V x])
  have hc : |(45345 / 100000 : ℝ)| = 45345 / 100000 := abs_of_pos (by norm_num)
  rw [hc] at h
  exact h

/-- **The variance of the character of a square under the weight of the slice on the window of
the second rung.** With `q` the integral of the weight and `⟨f⟩` the integral of `f` against
it: `q ⟨χ_p²⟩ − ⟨χ_p⟩² ≤ 1.1274 q²`. -/
theorem su2_square_variance_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      11274 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ by
      unfold spatW
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hmom := su2_integral_square_moments_le_second hM hM3 hβ1 hβ2 p
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  simp only [mul_one, one_mul] at hmom
  obtain ⟨h1, _, _, h4⟩ := hmom
  nlinarith [mul_nonneg hq hq, mul_nonneg hq (mul_nonneg hq hq)]

end

end Aperanton.SliceRulesAtTheSecondWindow4D
