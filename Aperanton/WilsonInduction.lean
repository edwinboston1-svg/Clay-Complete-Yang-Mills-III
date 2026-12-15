/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonTilt
import Aperanton.CurrentStateToMillennium4D

/-!
# The comparison along a ladder as a sum of signed moment sums

Namespace `Aperanton.WilsonStepControl`.

## What it proves
With `D β N = swapDefect4D G (charPlaq G R) β N`, the signed sum
`signedSum … r βf βc k = 2 boxSum (half box) - boxSum (full box)` and
`cost … r βf βc = 2 radius (half box)³ + radius (full box)³`:
* `signed_error`: `|D βf (2^(r+1) L) - D βc (2^r L) - signedSum … r βf βc k| ≤ cost / (2 k²)`.
* `defect_induction`: for every sequence of couplings `β i` and meshes `k i > 0`,
  `|D (β n) (2^n L) - D (β 0) L - ∑ i < n, signedSum … i (β (i+1)) (β i) (k i)|` is at most
  the sum of the costs over `2 (k i)²`.
* `cold_iff_moments`: `D βf (2 L) ≤ 1/80` if and only if for every `k > 0`,
  `D βc L + signedSum … 0 βf βc k ≤ 1/80 + cost … 0 βf βc / (2 k²)`.
* `uv_iff_moments`: for a faithful carrier, `UVTwoLoopDyadicStep4D F βuv C` holds if and only
  if `0 ≤ C` and for every side `N > 0` and every `y ≥ βuv` with `D y N ≤ 1/80` there is a `z`
  with `|z - carrierTwoLoopStep F y| ≤ C / y²` such that for every `k > 0`,
  `D y N + signedSum … 0 z y k ≤ 1/80 + cost … 0 z y / (2 k²)`.
* `uniform_defect_induction`: for every sequence of couplings and every `ε > 0` there are
  meshes `k i > 0` with
  `|D (β n) (2^n L) - D (β 0) L - ∑ i < n, signedSum … i (β (i+1)) (β i) (k i)| ≤ ε` at every `n`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Actual dyadic Wilson defect estimates. All k are finite and the tilt mesh is
independent of the lattice mesh. The signed moment bound is not assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.Measure
namespace Aperanton.WilsonStepControl
noncomputable section

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
open Aperanton.CurrentStateToMillennium4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (R : ContUnitaryRep G d) (aSeq : ℕ → ℝ) (L : ℕ) [NeZero L]

/-- Half-box and full-box means, with their constants retained. -/
def signedSum (r : ℕ) (βf βc : ℝ) (k : ℕ) :=
  2 * boxSum R aSeq (max βf 0) (max βc 0) (boxHalf4D L) r k -
      boxSum R aSeq (max βf 0) (max βc 0) (boxFull4D L) r k

def cost (r : ℕ) (βf βc : ℝ) :=
  2 * (radius R aSeq (max βf 0) (max βc 0) (boxHalf4D L) r)^3 +
      (radius R aSeq (max βf 0) (max βc 0) (boxFull4D L) r)^3

theorem signed_error (r : ℕ) (βf βc : ℝ) (k : ℕ) (hk : 0 < k) :
    let D := swapDefect4D G (charPlaq G R)
    |D βf (2^(r+1)*L) - D βc (2^r*L) - signedSum R aSeq L r βf βc k| ≤
      cost R aSeq L r βf βc / (2 * (k:ℝ)^2) := by
  have hs := continuous_charPlaq G R
  have hclamp (β : ℝ) (n : ℕ) :
      swapDefect4D G (charPlaq G R) β n = swapDefect4D G (charPlaq G R) (max β 0) n := by
    simp only [swapDefect4D, max_assoc, max_self]
  dsimp only
  rw [hclamp βf (2^(r+1)*L), hclamp βc (2^r*L),
    swapDefect4D_oneStep_sub_eq_meanMatching hs aSeq (le_max_right βf 0) (le_max_right βc 0)]
  have h := boxSum_error R aSeq (max βf 0) (max βc 0) (boxHalf4D L) r k hk
  have f := boxSum_error R aSeq (max βf 0) (max βc 0) (boxFull4D L) r k hk
  dsimp only at h f
  unfold meanMatching signedSum cost
  rw [show ∀ a b c d : ℝ, 2*a-b-(2*c-d) = 2*(a-c)-(b-d) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) f

/-- The induction for an arbitrary sequence of bare couplings and mesh sizes. -/
theorem defect_induction (β : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ i, 0 < k i) (n : ℕ) :
    let D := fun i : ℕ ↦ swapDefect4D G (charPlaq G R) (β i) (2^i*L)
    let P := fun i ↦ signedSum R aSeq L i (β (i+1)) (β i) (k i)
    let E := fun i ↦ cost R aSeq L i (β (i+1)) (β i) / (2 * (k i : ℝ)^2)
    |D n - D 0 - ∑ i ∈ Finset.range n, P i| ≤ ∑ i ∈ Finset.range n, E i := by
  intro D P E
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h : |D (n+1) - D n - P n| ≤ E n :=
      signed_error R aSeq L n _ _ _ (hk n)
    refine le_trans ?_ (add_le_add ih h)
    refine le_trans ?_ (abs_add_le _ _)
    exact le_of_eq (congrArg abs (by ring))

/-- An upper test that works even on the boundary, where the slack is zero. -/
lemma all_meshes {A B t C : ℝ} {P : ℕ → ℝ}
    (h : ∀ k : ℕ, 0 < k → |A-B-P k| ≤ C / (2*(k:ℝ)^2)) :
    A ≤ t ↔ ∀ k : ℕ, 0 < k → B + P k ≤ t + C / (2*(k:ℝ)^2) := by
  constructor
  · intro ha k hk
    linarith [(abs_le.mp (h k hk)).1]
  intro ht
  by_contra! hn
  have hd : 0 < A - t := sub_pos.mpr hn
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (C / (A-t)))
  have h1 : 1 < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans h1
  have hn0 : 0 < k := by exact_mod_cast hk0
  have hc := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hk)
  have h2 : C < (k:ℝ)^2 * (A-t) :=
    hc.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)
  have he : C / (2*(k:ℝ)^2) < (A-t)/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*(k:ℝ)^2)]
    linarith
  linarith [ht k hn0, (abs_le.mp (h k hn0)).2]

theorem cold_iff_moments (βf βc : ℝ) :
    swapDefect4D G (charPlaq G R) βf (2*L) ≤ 1/80 ↔
      ∀ k : ℕ, 0 < k →
        swapDefect4D G (charPlaq G R) βc L + signedSum R aSeq L 0 βf βc k ≤
          1/80 + cost R aSeq L 0 βf βc / (2*(k:ℝ)^2) := by
  apply all_meshes
  intro k hk
  simpa only [Nat.zero_add, pow_zero, pow_one, one_mul] using signed_error R aSeq L 0 βf βc k hk

/-- The same coupling must pass every test. The k-dependent allowance is for the
tilt expansion alone and is independent of the two-loop coupling tolerance. -/
theorem uv_iff_moments (F : FaithfulGaugeCarrier G d) (βuv C : ℝ) :
    UVTwoLoopDyadicStep4D F βuv C ↔
    0 ≤ C ∧ ∀ (N : ℕ) (y : ℝ) (hN : 0 < N), βuv ≤ y →
      swapDefect4D G F.wilsonPlaq y N ≤ 1/80 →
      ∃ z, |z - carrierTwoLoopStep F y| ≤ C/y^2 ∧
        (letI : NeZero N := ⟨hN.ne'⟩
         ∀ k : ℕ, 0 < k →
           swapDefect4D G F.wilsonPlaq y N + signedSum F.rep aSeq N 0 z y k ≤
             1/80 + cost F.rep aSeq N 0 z y / (2*(k:ℝ)^2)) := by
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨hc, ?_⟩
    intro N y hN hy ha
    let : NeZero N := ⟨hN.ne'⟩
    obtain ⟨z,hz,hcold⟩ := hs N y hN hy ha
    exact ⟨z,hz,(cold_iff_moments F.rep aSeq N z y).mp hcold⟩
  · rintro ⟨hc,hs⟩
    refine ⟨hc, ?_⟩
    intro N y hN hy ha
    let : NeZero N := ⟨hN.ne'⟩
    obtain ⟨z,hz,hm⟩ := hs N y hN hy ha
    exact ⟨z,hz,(cold_iff_moments F.rep aSeq N z y).mpr hm⟩


private lemma mesh_exists (C δ : ℝ) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ C / (2*(k:ℝ)^2) ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (C / δ))
  have h1 : 1 < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans h1
  refine ⟨k, by exact_mod_cast hk0, ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(k:ℝ)^2), mul_comm δ]
  exact ((div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hk)).le.trans
    (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)

/-- Uniform accuracy for all finite prefixes, with one choice of tilt mesh per rung.
The moment sums can still grow with n. -/
theorem uniform_defect_induction (β : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ n : ℕ,
      |swapDefect4D G (charPlaq G R) (β n) (2^n*L) -
       swapDefect4D G (charPlaq G R) (β 0) L -
       ∑ i ∈ Finset.range n, signedSum R aSeq L i (β (i+1)) (β i) (k i)| ≤ ε := by
  let b (n : ℕ) := ε * (1/2:ℝ)^n
  have hb (i : ℕ) : 0 < b i - b (i+1) := by
    unfold b
    rw [pow_succ]
    have : 0 < ε * (1/2:ℝ)^i := by positivity
    linarith
  choose k hk hcost using fun i ↦ mesh_exists (cost R aSeq L i (β (i+1)) (β i)) _ (hb i)
  refine ⟨k, hk, fun n ↦ ?_⟩
  have h := defect_induction R aSeq L β k hk n
  simp only [pow_zero, one_mul] at h
  refine h.trans ((Finset.sum_le_sum fun i _ ↦ hcost i).trans ?_)
  have ht : (∑ i ∈ Finset.range n, (b i - b (i+1))) = b 0 - b n := by
    rw [← neg_sub (b n), ← Finset.sum_range_sub b, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  rw [ht]
  exact (sub_le_self _ (show 0 ≤ b n by unfold b; positivity)).trans (by simp [b])

end
end Aperanton.WilsonStepControl
