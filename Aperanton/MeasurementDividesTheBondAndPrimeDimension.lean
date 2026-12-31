/-
  Aperanton.MeasurementDividesTheBondAndPrimeDimension
  The thickness of an entanglement bond over Z/d is a product of the factors d / gcd(d, t).
  Each factor is a divisor of d and every divisor occurs. At a prime d the factor is 1 or d, so
  a measurement either leaves a bond or cuts it; at a composite d it can thin a bond without
  cutting it.

  Source organs: STDLIB/iii/aether/tmesis.iii (the prime law, the composite failure, the partial
  cut) and STDLIB/iii/aether/meriston.iii (Theorem M and Corollary M2).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# A measurement divides the bond, and what a prime dimension forces

For local dimension `d` and an invariant factor `t` of the coupling across a cut, the bond
contributes the factor `thickness d t = d / gcd d t` to the order of the image over `Z/d`.

* `thickness_dvd`: the factor divides `d`.
* `thickness_attains`: every divisor `e` of `d` is the factor of some `t`, namely `t = d / e`.
* `thickness_prime`: at a prime `d` the factor is `1` or `d`.
* `card_divisors_prime`: a prime has exactly two divisors, so the factor is two-valued.
* `composite_same_rank_different_thickness`: at `d = 4` the factors of `t = 1` and `t = 2` are
  `4` and `2`, both different from `1`: equal rank, different thickness.
* `partial_cut`: at `d = 4` the coupling `[2 1]` has thickness `4`; deleting the measured site
  leaves `[2]` with thickness `2`. The bond is halved and is not cut.
* `card_divisors_four`: `4` has three divisors, so the factor has a middle value.
-/

namespace Aperanton.MeasurementDividesTheBondAndPrimeDimension

/-- The factor of one invariant factor `t` in the thickness of a bond at local dimension `d`. -/
def thickness (d t : ℕ) : ℕ := d / Nat.gcd d t

/-- The factor divides the local dimension. -/
theorem thickness_dvd (d t : ℕ) : thickness d t ∣ d :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d t)

/-- Every divisor of `d` occurs as a factor. -/
theorem thickness_attains {d e : ℕ} (hd : d ≠ 0) (he : e ∣ d) : thickness d (d / e) = e := by
  unfold thickness
  rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd he)]
  exact Nat.div_div_self he hd

/-- **The prime law.** At a prime dimension the factor is `1` or `p`. -/
theorem thickness_prime {p : ℕ} (hp : p.Prime) (t : ℕ) :
    thickness p t = 1 ∨ thickness p t = p := by
  unfold thickness
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p t) with h | h
  · right
    rw [h, Nat.div_one]
  · left
    rw [h, Nat.div_self hp.pos]

/-- A prime has exactly two divisors: the factor is two-valued. -/
theorem card_divisors_prime {p : ℕ} (hp : p.Prime) : (Nat.divisors p).card = 2 := by
  rw [hp.divisors]
  exact Finset.card_pair hp.one_lt.ne

/-- **The composite failure.** At `d = 4`, two couplings of rank one with different thickness. -/
theorem composite_same_rank_different_thickness :
    thickness 4 1 = 4 ∧ thickness 4 2 = 2 := by
  constructor <;> decide

/-- **The partial cut.** At `d = 4` the coupling with the entries `2` and `1` has the invariant
factor `gcd 2 1 = 1` and thickness `4`; with the second site measured the entry `2` alone
remains, with thickness `2`. -/
theorem partial_cut : thickness 4 (Nat.gcd 2 1) = 4 ∧ thickness 4 2 = 2 := by
  constructor <;> decide

/-- `4` has three divisors: the factor has a value strictly between `1` and `d`. -/
theorem card_divisors_four : (Nat.divisors 4).card = 3 := by decide

end Aperanton.MeasurementDividesTheBondAndPrimeDimension
