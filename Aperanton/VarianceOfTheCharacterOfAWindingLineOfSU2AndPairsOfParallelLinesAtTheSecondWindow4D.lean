/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFlipOfTheSliceAndTheCharactersOfTheWindingLinesAgainstTheSquares4D

/-!
# The variance of the character of a winding line of SU(2), and pairs of parallel lines, on the
# window of the second rung

Namespace `Aperanton.WindingLinesAtTheSecondWindow4D`.

## The statement it supplies
* `lineLinks`, `fst_mem_lineWalk`, `mutuallyFree_lineLinks`: the links of a straight walk have
  its direction and its coordinates across the direction; no square holds two of them (sides at
  least two).
* `nodup_lineWalk_side_four`: on the side four the four links of a straight walk of four steps
  are different.
* `wint_abs_le_of_sq`: for a weight `W ≥ 0` and `∫ X² W ≤ σ² ∫ W`: `∫ |X| W ≤ σ ∫ W`.
* `su2_integral_line_sq_le_second`: for `0.48890 ≤ β ≤ 0.48892` the second moment of the
  character of a straight walk of `n` different links is at most `(1 + 3 · 0.3345ⁿ) q`.
* `su2_line_variance_le_second`: THE VARIANCE OF A LINE THAT WINDS ONCE:
  `q ⟨χ_λ²⟩ − ⟨χ_λ⟩² ≤ (1 + 3 · 0.3345ⁿ) q²`.
* `su2_abs_integral_line_mul_line_le_second`, `su2_abs_cov_parallel_lines_second`: two straight
  walks with no common link: `|⟨χ_λ χ_λ'⟩| ≤ 2 · 0.6526ⁿ σ q` for every `σ > 0` with
  `1 + 3 · 0.3345^n' ≤ σ²`; if the first winds once, the covariance is within
  `2 · 0.6526ⁿ σ q²`.
* `su2_line_variance_side_four_second`, `su2_abs_cov_parallel_lines_side_four_second`: the side
  four: the variance of a line is at most `1.0376 q²`, and the covariance of two lines of one
  direction through different points across it is within `0.36955 q²`.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the part of the 48 lines in the sum over the
pairs of the 240 closed walks of four links of the squares of the covariances.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.WindingLinesAtTheSecondWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SliceRulesAtTheSecondWindow4D (su2_abs_integral_walk_le_second
  su2_integral_walk_sq_le_second)
open Aperanton.CentreFlipOfTheSlice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The links of a straight walk -/

section Algebra

variable {M : Fin 3 → ℕ}

/-- In the residues modulo a number at least two, one is not zero. -/
theorem one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have h2 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp h1)
  omega

/-- The links of a straight walk. -/
def lineLinks (s : Site3D M) (a : Fin 3) (n : ℕ) : Finset (Link3D M) :=
  ((lineWalk s a n).map Prod.fst).toFinset

/-- A link of a straight walk has its direction and its coordinates across the direction. -/
theorem fst_mem_lineWalk {a : Fin 3} {n : ℕ} {s : Site3D M} {e : Link3D M}
    (h : e ∈ (lineWalk s a n).map Prod.fst) : e.2 = a ∧ ∀ b, b ≠ a → e.1 b = s b := by
  induction n generalizing s with
  | zero => simp [lineWalk] at h
  | succ n ih =>
    have hl : (lineWalk s a (n + 1)).map Prod.fst =
        (s, a) :: (lineWalk (shiftSite3D s a) a n).map Prod.fst := rfl
    rw [hl, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact ⟨rfl, fun _ _ ↦ rfl⟩
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, fun b hb ↦ ?_⟩
      rw [h2 b hb]
      unfold shiftSite3D
      exact Function.update_of_ne hb _ _

theorem length_lineWalk (s : Site3D M) (a : Fin 3) (n : ℕ) : (lineWalk s a n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [lineWalk, ih]

/-- **No square holds two links of a straight walk** (sides at least two). -/
theorem mutuallyFree_lineLinks (hM : ∀ b, 2 ≤ M b) (s : Site3D M) (a : Fin 3) (n : ℕ) :
    MutuallyFree (lineLinks s a n) := by
  intro p i j hi hj
  have hi' := fst_mem_lineWalk (List.mem_toFinset.mp hi)
  have hj' := fst_mem_lineWalk (List.mem_toFinset.mp hj)
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have l0 : plaqLinks3D p 0 = (p.1, p.2.1.1) := by simp [plaqLinks3D]
  have l1 : plaqLinks3D p 1 = (shiftSite3D p.1 p.2.1.1, p.2.1.2) := by simp [plaqLinks3D]
  have l2 : plaqLinks3D p 2 = (shiftSite3D p.1 p.2.1.2, p.2.1.1) := by simp [plaqLinks3D]
  have l3 : plaqLinks3D p 3 = (p.1, p.2.1.2) := by simp [plaqLinks3D]
  have e1 : shiftSite3D p.1 p.2.1.2 p.2.1.2 = p.1 p.2.1.2 + 1 := by
    unfold shiftSite3D
    exact Function.update_self _ _ _
  have e2 : shiftSite3D p.1 p.2.1.1 p.2.1.1 = p.1 p.2.1.1 + 1 := by
    unfold shiftSite3D
    exact Function.update_self _ _ _
  have hP0 : ((plaqLinks3D p 0).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 0).1 b = s b) →
      p.2.1.1 = a ∧ ∀ b, b ≠ a → p.1 b = s b := fun h ↦ by
    rw [l0] at h
    exact h
  have hP1 : ((plaqLinks3D p 1).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 1).1 b = s b) →
      p.2.1.2 = a ∧ ∀ b, b ≠ a → shiftSite3D p.1 p.2.1.1 b = s b := fun h ↦ by
    rw [l1] at h
    exact h
  have hP2 : ((plaqLinks3D p 2).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 2).1 b = s b) →
      p.2.1.1 = a ∧ ∀ b, b ≠ a → shiftSite3D p.1 p.2.1.2 b = s b := fun h ↦ by
    rw [l2] at h
    exact h
  have hP3 : ((plaqLinks3D p 3).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 3).1 b = s b) →
      p.2.1.2 = a ∧ ∀ b, b ≠ a → p.1 b = s b := fun h ↦ by
    rw [l3] at h
    exact h
  have c01 : ((plaqLinks3D p 0).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 0).1 b = s b) →
      ((plaqLinks3D p 1).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 1).1 b = s b) → False :=
    fun h h' ↦ hne ((hP0 h).1.trans (hP1 h').1.symm)
  have c03 : ((plaqLinks3D p 0).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 0).1 b = s b) →
      ((plaqLinks3D p 3).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 3).1 b = s b) → False :=
    fun h h' ↦ hne ((hP0 h).1.trans (hP3 h').1.symm)
  have c21 : ((plaqLinks3D p 2).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 2).1 b = s b) →
      ((plaqLinks3D p 1).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 1).1 b = s b) → False :=
    fun h h' ↦ hne ((hP2 h).1.trans (hP1 h').1.symm)
  have c23 : ((plaqLinks3D p 2).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 2).1 b = s b) →
      ((plaqLinks3D p 3).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 3).1 b = s b) → False :=
    fun h h' ↦ hne ((hP2 h).1.trans (hP3 h').1.symm)
  have c02 : ((plaqLinks3D p 0).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 0).1 b = s b) →
      ((plaqLinks3D p 2).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 2).1 b = s b) → False := by
    intro h h'
    have hb : p.2.1.2 ≠ a := fun hh ↦ hne ((hP0 h).1.trans hh.symm)
    have k0 := (hP0 h).2 p.2.1.2 hb
    have k2 := (hP2 h').2 p.2.1.2 hb
    rw [e1] at k2
    have k : p.1 p.2.1.2 + 1 = p.1 p.2.1.2 := k2.trans k0.symm
    exact one_ne_zero_zmod (hM p.2.1.2) (by simpa using k)
  have c13 : ((plaqLinks3D p 1).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 1).1 b = s b) →
      ((plaqLinks3D p 3).2 = a ∧ ∀ b, b ≠ a → (plaqLinks3D p 3).1 b = s b) → False := by
    intro h h'
    have hb : p.2.1.1 ≠ a := fun hh ↦ hne (hh.trans (hP3 h').1.symm)
    have k3 := (hP3 h').2 p.2.1.1 hb
    have k1 := (hP1 h).2 p.2.1.1 hb
    rw [e2] at k1
    have k : p.1 p.2.1.1 + 1 = p.1 p.2.1.1 := k1.trans k3.symm
    exact one_ne_zero_zmod (hM p.2.1.1) (by simpa using k)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (c01 hi' hj').elim
    | exact (c01 hj' hi').elim
    | exact (c03 hi' hj').elim
    | exact (c03 hj' hi').elim
    | exact (c21 hi' hj').elim
    | exact (c21 hj' hi').elim
    | exact (c23 hi' hj').elim
    | exact (c23 hj' hi').elim
    | exact (c02 hi' hj').elim
    | exact (c02 hj' hi').elim
    | exact (c13 hi' hj').elim
    | exact (c13 hj' hi').elim

/-- Two straight walks of one direction through points with a different coordinate across the
direction have no common link. -/
theorem lineLinks_disjoint_of_ne {a b : Fin 3} (hb : b ≠ a) {s s' : Site3D M}
    (hs : s b ≠ s' b) (n n' : ℕ) :
    ∀ e ∈ lineLinks s a n, e ∉ (lineWalk s' a n').map Prod.fst := fun _ he he' ↦
  hs (((fst_mem_lineWalk (List.mem_toFinset.mp he)).2 b hb).symm.trans
    ((fst_mem_lineWalk he').2 b hb))

theorem nodup_four : ∀ x : ZMod (2 * 2), [x, x + 1, x + 1 + 1, x + 1 + 1 + 1].Nodup := by
  decide

/-- On the side four the four links of a straight walk of four steps are different. -/
theorem nodup_lineWalk_side_four (s : Site3D (fun _ : Fin 3 ↦ 2 * 2)) (a : Fin 3) :
    ((lineWalk s a 4).map Prod.fst).Nodup := by
  refine List.Nodup.of_map (fun e : Link3D (fun _ : Fin 3 ↦ 2 * 2) ↦ e.1 a) ?_
  have hs : ∀ t : Site3D (fun _ : Fin 3 ↦ 2 * 2), shiftSite3D t a a = t a + 1 := fun t ↦ by
    unfold shiftSite3D
    exact Function.update_self _ _ _
  have h : ((lineWalk s a 4).map Prod.fst).map
      (fun e : Link3D (fun _ : Fin 3 ↦ 2 * 2) ↦ e.1 a) =
      [s a, shiftSite3D s a a, shiftSite3D (shiftSite3D s a) a a,
        shiftSite3D (shiftSite3D (shiftSite3D s a) a) a a] := rfl
  rw [h]
  simp only [hs]
  exact nodup_four (s a)

end Algebra

/-! ## Section 2. The second moment and the variance of a line -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- For a weight `W ≥ 0` and `∫ X² W ≤ σ² ∫ W`: `∫ |X| W ≤ σ ∫ W`. -/
theorem wint_abs_le_of_sq {W X : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (hW0 : ∀ V, 0 ≤ W V) (hX : Continuous X) {σ : ℝ} (hσ : 0 < σ)
    (hsq : ∫ V, X V ^ 2 * W V ∂(sliceHaar3D SU2Group M) ≤
      σ ^ 2 * ∫ V, W V ∂(sliceHaar3D SU2Group M)) :
    ∫ V, |X V| * W V ∂(sliceHaar3D SU2Group M) ≤
      σ * ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦ 2 * σ * (|X V| * W V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hX.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦ X V ^ 2 * W V)
      (sliceHaar3D SU2Group M) :=
    ((hX.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i3 : Integrable (fun V : Link3D M → SU2Group ↦ σ ^ 2 * W V)
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link3D M → SU2Group,
      2 * σ * (|X V| * W V) ≤ X V ^ 2 * W V + σ ^ 2 * W V := fun V ↦ by
    have h := mul_nonneg (sq_nonneg (|X V| - σ)) (hW0 V)
    have hx : |X V| ^ 2 * W V = X V ^ 2 * W V := by rw [sq_abs]
    nlinarith [h, hx]
  have hint : 2 * σ * ∫ V, |X V| * W V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, X V ^ 2 * W V ∂(sliceHaar3D SU2Group M) +
        σ ^ 2 * ∫ V, W V ∂(sliceHaar3D SU2Group M) :=
    calc 2 * σ * ∫ V, |X V| * W V ∂(sliceHaar3D SU2Group M)
        = ∫ V, 2 * σ * (|X V| * W V) ∂(sliceHaar3D SU2Group M) := by
          rw [integral_const_mul]
      _ ≤ ∫ V, (X V ^ 2 * W V + σ ^ 2 * W V) ∂(sliceHaar3D SU2Group M) :=
          integral_mono i1 (i2.add i3) hpt
      _ = ∫ V, X V ^ 2 * W V ∂(sliceHaar3D SU2Group M) +
            σ ^ 2 * ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
          rw [integral_add i2 i3, integral_const_mul]
  have h5 : 2 * σ * ∫ V, |X V| * W V ∂(sliceHaar3D SU2Group M) ≤
      2 * σ * (σ * ∫ V, W V ∂(sliceHaar3D SU2Group M)) := by
    nlinarith [hint, hsq]
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- **The second moment of the character of a straight walk of `n` different links on the
window of the second rung**: at most `(1 + 3 · 0.3345ⁿ) q`. -/
theorem su2_integral_line_sq_le_second (hM : ∀ a, 2 ∣ M a) (hM2 : ∀ b, 2 ≤ M b) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (s : Site3D M) (a : Fin 3) (n : ℕ)
    (hnd : ((lineWalk s a n).map Prod.fst).Nodup) :
    ∫ V, χ (walkVal (lineWalk s a n) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (3345 / 10000) ^ n) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hT := mutuallyFree_lineLinks hM2 s a n
  have hfil : ((lineWalk s a n).map Prod.fst).filter (· ∈ lineLinks s a n) =
      (lineWalk s a n).map Prod.fst :=
    List.filter_eq_self.mpr fun e he ↦ by simpa [lineLinks] using he
  have hcard : (lineLinks s a n).card = n := by
    unfold lineLinks
    rw [List.toFinset_card_of_nodup hnd, List.length_map, length_lineWalk]
  have h := su2_integral_walk_sq_le_second hM hβ1 hβ2 hT (g := lineWalk s a n)
    (by rw [hfil]; exact hnd) (fun e he ↦ List.mem_toFinset.mp he)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  rw [hcard] at h
  simpa only [mul_one, one_mul] using h

/-- **The variance of the character of a line that winds once, on the window of the second
rung**: `q ⟨χ_λ²⟩ − ⟨χ_λ⟩² ≤ (1 + 3 · 0.3345ⁿ) q²`. -/
theorem su2_line_variance_le_second (hM : ∀ a, 2 ∣ M a) (hM2 : ∀ b, 2 ≤ M b) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (s : Site3D M) (a : Fin 3) (n : ℕ)
    (hnd : ((lineWalk s a n).map Prod.fst).Nodup) (c : ZMod (M a))
    (hone : cutCount c (s a) n = 1) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal (lineWalk s a n) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal (lineWalk s a n) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      (1 + 3 * (3345 / 10000) ^ n) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ by
      unfold spatW
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h2 := su2_integral_line_sq_le_second hM hM2 hβ1 hβ2 s a n hnd
  rw [integral_line_eq_zero a c n s hone β]
  nlinarith [mul_le_mul_of_nonneg_left h2 hq]

/-! ## Section 3. Two lines with no common link -/

/-- **Two straight walks with no common link, on the window of the second rung**:
`|⟨χ_λ χ_λ'⟩| ≤ 2 · 0.6526ⁿ σ q` for every `σ > 0` with `1 + 3 · 0.3345^n' ≤ σ²`. -/
theorem su2_abs_integral_line_mul_line_le_second (hM : ∀ a, 2 ∣ M a) (hM2 : ∀ b, 2 ≤ M b)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (s s' : Site3D M)
    (a a' : Fin 3) (n n' : ℕ) (hnd : ((lineWalk s a n).map Prod.fst).Nodup)
    (hnd' : ((lineWalk s' a' n').map Prod.fst).Nodup)
    (hdisj : ∀ e ∈ lineLinks s a n, e ∉ (lineWalk s' a' n').map Prod.fst)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : 1 + 3 * (3345 / 10000) ^ n' ≤ σ ^ 2) :
    |∫ V, χ (walkVal (lineWalk s a n) V) * χ (walkVal (lineWalk s' a' n') V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      2 * (6526 / 10000) ^ n *
        (σ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg hW0
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal (lineWalk s' a' n') V) :=
    hχc.comp (continuous_walkVal (lineWalk s' a' n'))
  have hT := mutuallyFree_lineLinks hM2 s a n
  have hfil : ((lineWalk s a n).map Prod.fst).filter (· ∈ lineLinks s a n) =
      (lineWalk s a n).map Prod.fst :=
    List.filter_eq_self.mpr fun e he ↦ by simpa [lineLinks] using he
  have hcard : (lineLinks s a n).card = n := by
    unfold lineLinks
    rw [List.toFinset_card_of_nodup hnd, List.length_map, length_lineWalk]
  have h1 := su2_abs_integral_walk_le_second hM hβ1 hβ2 hT (g := lineWalk s a n)
    (by rw [hfil]; exact hnd) (fun e he ↦ List.mem_toFinset.mp he)
    (Φ := fun V ↦ χ (walkVal (lineWalk s' a' n') V)) hX'
    (fun e he V x ↦ by rw [walkVal_update_of_not_mem (hdisj e he) V x])
  rw [hcard] at h1
  have h2 := su2_integral_line_sq_le_second hM hM2 hβ1 hβ2 s' a' n' hnd'
  have h3 : ∫ V, χ (walkVal (lineWalk s' a' n') V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      σ ^ 2 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    h2.trans (mul_le_mul_of_nonneg_right hσ2 hq)
  have h4 := wint_abs_le_of_sq hW hW0 hX' hσ h3
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

/-- **The covariance of the characters of a line that winds once and of a straight walk with no
common link with it, on the window of the second rung**: within `2 · 0.6526ⁿ σ q²`. -/
theorem su2_abs_cov_parallel_lines_second (hM : ∀ a, 2 ∣ M a) (hM2 : ∀ b, 2 ≤ M b)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (s s' : Site3D M)
    (a a' : Fin 3) (n n' : ℕ) (hnd : ((lineWalk s a n).map Prod.fst).Nodup)
    (hnd' : ((lineWalk s' a' n').map Prod.fst).Nodup)
    (hdisj : ∀ e ∈ lineLinks s a n, e ∉ (lineWalk s' a' n').map Prod.fst)
    (c : ZMod (M a)) (hone : cutCount c (s a) n = 1)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : 1 + 3 * (3345 / 10000) ^ n' ≤ σ ^ 2) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal (lineWalk s a n) V) * χ (walkVal (lineWalk s' a' n') V) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal (lineWalk s a n) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal (lineWalk s' a' n') V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      2 * (6526 / 10000) ^ n * σ *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ by
      unfold spatW
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h := su2_abs_integral_line_mul_line_le_second hM hM2 hβ1 hβ2 s s' a a' n n' hnd hnd'
    hdisj hσ hσ2
  rw [integral_line_eq_zero a c n s hone β, zero_mul, sub_zero, abs_mul, abs_of_nonneg hq]
  calc (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
        |∫ V, χ (walkVal (lineWalk s a n) V) * χ (walkVal (lineWalk s' a' n') V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)|
      ≤ (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          (2 * (6526 / 10000) ^ n *
            (σ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))) :=
        mul_le_mul_of_nonneg_left h hq
    _ = 2 * (6526 / 10000) ^ n * σ *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

/-! ## Section 4. The side four -/

/-- **The variance of the character of a line of the slice of side four, on the window of the
second rung**: at most `1.0376 q²`. -/
theorem su2_line_variance_side_four_second {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (s : Site3D (fun _ : Fin 3 ↦ 2 * 2)) (a : Fin 3) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
          ∫ V, χ (walkVal (lineWalk s a 4) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) -
        (∫ V, χ (walkVal (lineWalk s a 4) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 ≤
      10376 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
  have h := su2_line_variance_le_second (M := fun _ : Fin 3 ↦ 2 * 2)
    (fun _ ↦ dvd_mul_right 2 2) (fun _ ↦ by norm_num) hβ1 hβ2 s a 4
    (nodup_lineWalk_side_four s a) 0 (cutCount_side_four 0 (s a))
  refine h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- **The covariance of the characters of two lines of one direction of the slice of side four
through points with a different coordinate across the direction, on the window of the second
rung**: within `0.36955 q²`. -/
theorem su2_abs_cov_parallel_lines_side_four_second {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (s s' : Site3D (fun _ : Fin 3 ↦ 2 * 2)) {a b : Fin 3}
    (hb : b ≠ a) (hs : s b ≠ s' b) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
          ∫ V, χ (walkVal (lineWalk s a 4) V) * χ (walkVal (lineWalk s' a 4) V) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) -
        (∫ V, χ (walkVal (lineWalk s a 4) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) *
          ∫ V, χ (walkVal (lineWalk s' a 4) V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))| ≤
      36955 / 100000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 := by
  have h := su2_abs_cov_parallel_lines_second (M := fun _ : Fin 3 ↦ 2 * 2)
    (fun _ ↦ dvd_mul_right 2 2) (fun _ ↦ by norm_num) hβ1 hβ2 s s' a a 4 4
    (nodup_lineWalk_side_four s a) (nodup_lineWalk_side_four s' a)
    (lineLinks_disjoint_of_ne hb hs 4 4) 0 (cutCount_side_four 0 (s a))
    (σ := 10187 / 10000) (by norm_num) (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end

end Aperanton.WindingLinesAtTheSecondWindow4D
