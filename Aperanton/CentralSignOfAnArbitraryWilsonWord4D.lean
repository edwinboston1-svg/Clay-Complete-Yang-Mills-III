import Aperanton.JoiningTheFacesOfAWilsonStripInOrder4D

/-!
# Central sign of an arbitrary Wilson word

Multiplying one link by the central unit quaternion with scalar part minus one
multiplies every trace by the parity of the total number of occurrences of that
link. Reverse occurrences count in the same way as forward occurrences.
The same measure-preserving map works for all words.
-/

set_option autoImplicit false

namespace WilsonStrip.Box
open MeasureTheory Link

noncomputable section

/-- The central unit quaternion `-1`. -/
def centralFlip : Link := ⟨-1, 0, 0, 0, by norm_num⟩

theorem centralFlip_comm (x : Link) : centralFlip * x = x * centralFlip := by
  apply Link.ext <;> simp only [centralFlip, mul_a, mul_b, mul_c, mul_d] <;> ring

theorem centralFlip_inv : centralFlip⁻¹ = centralFlip := by
  apply Link.ext <;> simp [inv_def, centralFlip]

theorem centralFlip_twice (x : Link) : centralFlip * (centralFlip * x) = x := by
  simpa only [centralFlip_inv] using inv_mul_cancel_left centralFlip x

theorem centralFlip_tr (x : Link) : tr (centralFlip * x) = -tr x := by
  simp only [centralFlip, tr, mul_a]
  ring

private theorem centralFlip_letter {n : Nat} {v v' : Nat → Link} (hv : v' n = centralFlip * v n)
    (ho : ∀ m, m ≠ n → v' m = v m) (a : Letter) :
    readLink v' a = if a.1 = n then centralFlip * readLink v a else readLink v a := by
  unfold readLink
  by_cases h : a.1 = n
  · rw [ite_eq_left h, h, hv]
    cases a.2
    · rfl
    · simp only [ite_true, mul_inv_rev, centralFlip_inv, centralFlip_comm]
  · rw [ite_eq_right h, ho _ h]

theorem centralFlip_walk {n : Nat} {v v' : Nat → Link} (hv : v' n = centralFlip * v n)
    (ho : ∀ m, m ≠ n → v' m = v m) (w : Word) :
    walk v' w =
      if w.countP (fun a ↦ a.1 == n) % 2 = 1 then centralFlip * walk v w else walk v w := by
  induction w with
  | nil => simp [walk]
  | cons a w ih =>
    rw [walk_cons, walk_cons, centralFlip_letter hv ho, ih, List.countP_cons]
    simp only [beq_iff_eq]
    by_cases h : a.1 = n
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases hp : w.countP (fun a ↦ a.1 == n) % 2 = 1
      · rw [ite_eq_left hp, ite_eq_right (by omega)]
        rw [mul_assoc, ← mul_assoc (readLink v a), ← centralFlip_comm (readLink v a),
            mul_assoc, centralFlip_twice]
      · rw [ite_eq_right hp, ite_eq_left (by omega), mul_assoc]
    · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]
      split
      · rw [← mul_assoc, ← centralFlip_comm (readLink v a), mul_assoc]
      · rfl

variable {Space : Type*} [MeasurableSpace Space] {law : Measure Space}
  {U : Space → Nat → Link}

/-- A single coordinate involution on the observed links gives the sign of every word. -/
theorem IndependentTranslations.word_parity (indep : IndependentTranslations law U) :
    ∀ n : Nat, n < 92 → ∃ T : Space → Space, MeasurePreserving T law law ∧
      ∀ w : Word, ∀ u, traceWord (U (T u)) w =
        (if (w.countP (fun a ↦ a.1 == n)) % 2 == 1 then (-1 : ℝ) else 1) * traceWord (U u) w := by
  intro n hn
  obtain ⟨T,hT,h⟩ := indep n hn false centralFlip
  refine ⟨T,hT,?_⟩
  intro w u
  have hv : U (T u) n = centralFlip * U u n := (h u).1
  unfold traceWord
  simp only [centralFlip_walk hv (h u).2, beq_iff_eq]
  split <;> simp [centralFlip_tr]

end
end WilsonStrip.Box
