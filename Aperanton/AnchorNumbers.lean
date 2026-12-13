/-
  APERANTON -- THE BOUNDLESS, THE ANCHOR'S NUMBERS (the road's plan R25.2, the plan of twenty-four's task 22; stake
  STDLIB/build/aperanton/plan24/step22_stake.txt, a94f66b6e): THE ARITHMETIC OF THEOREMS S, G, G' AND I OF THE CAMPAIGN
  PAGE'S 69.31, ABOVE THE BARE KERNEL.  No import.  Twelve facts of natural numbers:

    anchor_criterion, anchor_criterion'      Theorem S (ii).  With x = 3368/2800000 (the coupling 1/7000, times
        e^(1/20) <= 421/400, times 8): 21 x / (1 - 400 x) <= 1/20, as 20 * 21 * 3368 <= 2800000 - 400 * 3368 and as
        820 * 3368 <= 2800000.
    anchor_bar_at_seven, anchor_falls        Theorem S (iv).  192 L^4 (1/20) 8^(-L) <= 1/80 at L = 7; and
        (L + 1)^4 <= 8 L^4 from L = 2 on, so the bound holds at every L >= 7.
    three_doublings, two_doublings_short     Theorem G (i).  (68/80)^8 / 68 <= 1/160: three doublings of a cold side
        bring the defect to half the bar; two do not.
    four_doublings_base, three_doublings_base_short   Theorem I.  (68/80)^16 / 68 <= 1/300: four doublings reach the
        base 1/300; three do not.
    first_doubling, room_one, room_two       Theorem G'.  68/80^2 = 17/1600; 17/1600 + 3/1600 = 1/80;
        1/80 - 68 (17/1600)^2 = 3087/640000.
    rate_const_series                        Theorem G (iii).  The integer inequality by which the page's check reads
        ln(80/68) >= 13/80:  68 (S + 2 T_9) <= 80 M,  M = 80^9 9!,  T_j = 13^j 80^(9-j) 9!/j!,  S = T_0 + ... + T_8.

  WHAT THIS FILE IS NOT.  It is arithmetic.  It proves no theorem of the page: not Theorem S, G, G' or I, whose proofs
  are on the page; not the crossover; not the integrated comparison.  rate_const_series does not say that
  e^(13/80) <= 80/68: that needs, beside it, e^x <= (the sum of x^j/j! for j <= 8) + 2 x^9/9! on [0, 1/2], which is
  not in the kernel here (the real numbers are Mathlib's, and this file imports nothing).
  Proof terms: `decide` for the eleven closed statements; anchor_falls from 2 (L + 1) <= 3 L, the fourth powers and a
  cancellation.  No sorry, no axiom, no native_decide.  The continuum gap is not yet proved.
-/

namespace AnchorNumbers

/-- Theorem S (ii): 21 x / (1 - 400 x) <= 1/20 at x = 3368/2800000; 1452800 = 2800000 - 400 * 3368 -/
theorem anchor_criterion : 20 * (21 * 3368) ≤ 1452800 := by decide

/-- the same criterion as 820 x <= 1 -/
theorem anchor_criterion' : 820 * 3368 ≤ 2800000 := by decide

/-- Theorem S (iv) at the side seven: 192 * 7^4 * (1/20) * 8^(-7) <= 1/80 -/
theorem anchor_bar_at_seven : 192 * 7 ^ 4 * 80 ≤ 20 * 8 ^ 7 := by decide

/-- Theorem S (iv): L^4 8^(-L) does not rise from L = 2 on -/
theorem anchor_falls : ∀ L : Nat, 2 ≤ L → (L + 1) ^ 4 ≤ 8 * L ^ 4 := by
  intro L hL
  have h1 : 2 * (L + 1) ≤ 3 * L := by omega
  have h2 : (2 * (L + 1)) ^ 4 ≤ (3 * L) ^ 4 := Nat.pow_le_pow_left h1 4
  have e1 : (2 * (L + 1)) ^ 4 = 16 * (L + 1) ^ 4 := Nat.mul_pow 2 (L + 1) 4
  have e2 : (3 * L) ^ 4 = 81 * L ^ 4 := Nat.mul_pow 3 L 4
  have h3 : 16 * (L + 1) ^ 4 ≤ 81 * L ^ 4 := by
    rw [← e1, ← e2]
    exact h2
  have h4 : 81 * L ^ 4 ≤ 16 * (8 * L ^ 4) := by omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h3 h4) (by decide)

/-- Theorem G (i): three doublings bring a cold side to half the bar, (68/80)^8 / 68 <= 1/160 -/
theorem three_doublings : 160 * 68 ^ 7 ≤ 80 ^ 8 := by decide

/-- Theorem G (i): two doublings do not -/
theorem two_doublings_short : 80 ^ 4 < 160 * 68 ^ 3 := by decide

/-- Theorem I: four doublings reach the base 1/300, (68/80)^16 / 68 <= 1/300 -/
theorem four_doublings_base : 300 * 68 ^ 15 ≤ 80 ^ 16 := by decide

/-- Theorem I: three doublings do not -/
theorem three_doublings_base_short : 80 ^ 8 < 300 * 68 ^ 7 := by decide

/-- Theorem G': one doubling of a box at the bar, 68 / 80^2 = 17/1600 -/
theorem first_doubling : 68 * 1600 = 17 * 6400 := by decide

/-- Theorem G': the room after one doubling, 17/1600 + 3/1600 = 1/80 -/
theorem room_one : (17 + 3) * 80 = 1600 := by decide

/-- Theorem G': the room after two doublings, 1/80 - 68 (17/1600)^2 = 3087/640000, with 68 * 17^2 = 19652 -/
theorem room_two : (32000 - 19652) * 640000 = 3087 * 2560000 := by decide

/-- Theorem G (iii), the integer inequality of the rate: 68 (S + 2 T_9) <= 80 M at 13/80 -/
theorem rate_const_series :
    68 * (362880 * 80 ^ 9 + 362880 * 13 * 80 ^ 8 + 181440 * 13 ^ 2 * 80 ^ 7 + 60480 * 13 ^ 3 * 80 ^ 6
        + 15120 * 13 ^ 4 * 80 ^ 5 + 3024 * 13 ^ 5 * 80 ^ 4 + 504 * 13 ^ 6 * 80 ^ 3 + 72 * 13 ^ 7 * 80 ^ 2
        + 9 * 13 ^ 8 * 80 + 2 * 13 ^ 9)
      ≤ 80 * (362880 * 80 ^ 9) := by decide

#print axioms anchor_criterion
#print axioms anchor_criterion'
#print axioms anchor_bar_at_seven
#print axioms anchor_falls
#print axioms three_doublings
#print axioms two_doublings_short
#print axioms four_doublings_base
#print axioms three_doublings_base_short
#print axioms first_doubling
#print axioms room_one
#print axioms room_two
#print axioms rate_const_series

end AnchorNumbers
