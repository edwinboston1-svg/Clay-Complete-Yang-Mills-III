import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace Aperanton.WilsonMirrorAndScores4D

noncomputable def plusRow (b : ℝ) := 205632*b/(83603*b+411264)
noncomputable def minusRow (b : ℝ) := b*(15708*b+91392)/(4439*b^2+57535*b+182784)

/-- The two rational rows are supplied by the independent stencil calculation. -/
theorem reflected_gap (b : ℝ) (hb : 0 < b) :
    minusRow b - plusRow b =
      1428*b^2*(280417*b+1589456)/((83603*b+411264)*(4439*b^2+57535*b+182784)) ∧
    plusRow b < minusRow b := by
  have e : minusRow b - plusRow b =
      1428*b^2*(280417*b+1589456)/((83603*b+411264)*(4439*b^2+57535*b+182784)) := by
    unfold minusRow plusRow
    field_simp
    ring
  exact ⟨e, sub_pos.mp (by rw [e]; positivity)⟩

theorem cosine_at_one :
    11/1000 < (minusRow 1 - plusRow 1)/2 := by
  unfold minusRow plusRow
  norm_num

def fold (t : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 - z.2 ≤ t then z else (z.2+t,z.1-t)

/-- Connector from one diagonal fold to its successor. -/
theorem fold_move (t x y : ℤ) :
    fold (t+1) (x,y) =
      if x-y ≤ t then fold t (x,y)
      else ((fold t (x,y)).1+1,(fold t (x,y)).2-1) := by
  simp only [fold]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- On the crossing square the two intermediate vertices coincide. -/
theorem fold_seam (t x y : ℤ) (h : x-y=t) :
    fold t (x+1,y) = fold t (x,y+1) := by
  simp only [fold]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem folded_cost (F Y D err move : ℝ)
    (he : |D - 2*(F-Y)| ≤ err) (hm : |D| ≤ move) :
    |F-Y| ≤ (move+err)/2 := by
  rw [abs_le] at *
  constructor <;> linarith

/-- A likelihood correction is the signed projected jump and a difference
    of conditional Jensen gaps. Quantities are the actual endpoint means. -/
theorem signed_suffix (x₀ x₁ l₀ l₁ z₀ z₁ w : ℝ) (hw : 0 ≤ w)
    (hj : l₁ ≤ z₁) (hc : l₀ ≤ z₀) :
    w*((x₁-x₀)-(z₁-z₀)) =
      w*((x₁-l₁)-(x₀-l₀)) + w*((z₀-l₀)-(z₁-l₁)) ∧
    w*((x₁-x₀)-(z₁-z₀)) ≤ w*((x₁-l₁)-(x₀-l₀)) + w*(z₀-l₀) ∧
    w*((x₁-l₁)-(x₀-l₀)) - w*(z₁-l₁) ≤ w*((x₁-x₀)-(z₁-z₀)) := by
  refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

/-- Algebra of the threshold bracket in the one-link martingale proof. -/
theorem bracket_bound (v a b r : ℝ) (hr : 0 < r) (ha : a ≤ b)
    (h : v / (4*r^2) ≤ a) : v ≤ 4*r^2*b := by
  have g := (div_le_iff₀ (by positivity : 0 < 4*r^2)).mp (h.trans ha)
  linarith

/-- Weighted variance on the free part of the capped density. -/
theorem free_square {ι : Type*} (s : Finset ι) (p v : ι → ℝ) (a : ℝ)
    (h : (∑ i ∈ s, p i * v i) = (∑ i ∈ s, p i) * a) :
    (∑ i ∈ s, p i * (v i - a) * v i) =
      ∑ i ∈ s, p i * (v i - a)^2 := by
  have hz : (∑ i ∈ s, p i * (v i - a)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, sub_self]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = (∑ i ∈ s, p i * (v i - a)) * a := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hz, zero_mul]

/-- The two scale inequalities at the simultaneous endpoint 16c
    after division by c and dropping the first nonnegative slack. -/
theorem infeasible_endpoint (S L : ℝ) (hs : 0 < S)
    (hL : 4*S ≤ 2*L) (hS : 5*L ≤ 8*S) : False := by
  linarith

/-- Decrease the available distance by the buffer, one integer step
    and the extra newly revealed bad cluster. -/
theorem tail_distance (S L g : ℝ) (hs : 0 ≤ S)
    (hb : 32*(S+1) ≤ L) (hg : L/2 ≤ g) :
    g/2 ≤ g-S-1-6*S := by
  linarith

/-- Absorb the near and far exponential prefactors in Theorem B. -/
theorem shell_margins (S L D c f : ℝ)
    (hs : 0 ≤ S) (hb : 32*(S+1) ≤ L)
    (hd : D = S+L/2+1) (hc : 0 < c) (hf : 32*c ≤ f) :
    c*(3*L/2+4*D) ≤ 4*c*L ∧
    c*(L+4*D) - (f/2-c)*L/2 ≤ -f*L/8 ∧
    c*(L+2*D) ≤ 3*c*L := by
  have hL : 0 ≤ L := by linarith
  have a := mul_le_mul_of_nonneg_left hb hc.le
  have d := congrArg (fun t : ℝ => c*t) hd
  have h := mul_le_mul_of_nonneg_right hf hL
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- Constant reproduction after an assigned cell and buffer convention. -/
theorem close_tv (R B : ℝ) (h : R ≤ R/2+B) :
    R ≤ 2*B := by
  linarith

end Aperanton.WilsonMirrorAndScores4D

#print axioms Aperanton.WilsonMirrorAndScores4D.reflected_gap
#print axioms Aperanton.WilsonMirrorAndScores4D.cosine_at_one
#print axioms Aperanton.WilsonMirrorAndScores4D.fold_move
#print axioms Aperanton.WilsonMirrorAndScores4D.fold_seam
#print axioms Aperanton.WilsonMirrorAndScores4D.folded_cost
#print axioms Aperanton.WilsonMirrorAndScores4D.signed_suffix
#print axioms Aperanton.WilsonMirrorAndScores4D.bracket_bound
#print axioms Aperanton.WilsonMirrorAndScores4D.free_square
#print axioms Aperanton.WilsonMirrorAndScores4D.infeasible_endpoint
#print axioms Aperanton.WilsonMirrorAndScores4D.tail_distance
#print axioms Aperanton.WilsonMirrorAndScores4D.shell_margins
#print axioms Aperanton.WilsonMirrorAndScores4D.close_tv
