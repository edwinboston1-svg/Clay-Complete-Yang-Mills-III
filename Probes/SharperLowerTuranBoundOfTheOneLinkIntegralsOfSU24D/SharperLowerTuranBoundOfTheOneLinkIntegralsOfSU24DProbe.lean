/-
  Known answers of root 1537,
  SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D.
  KA1: the bound at `κ = 0`.
  KA2: the lower bound of the transverse variance at `κ = 0`.
  KA3: `sA κ ≥ 5/2`, and `wA κ ^ 2 = 3/2 + sA κ`.
  KA4: the factor of this module is at most the factor `2 + √(4 + κ²)` of root 482's
       `turan_lower`.
-/
import Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

namespace Aperanton.KantorovichRowProbe21

/-- KA1. -/
theorem ka1 : 3 * hbJ 2 0 ≤ (3 / 2 + sqrt (25 / 4 + (0 : ℝ) ^ 2)) * hbJ 4 0 :=
  turan_lower_sharp le_rfl

/-- KA2. -/
theorem ka2 : 1 ≤ ((0 : ℝ) ^ 2 + 4) * vq 0 ^ 2 + 3 * vq 0 :=
  vq_lower_sharp le_rfl

/-- KA3. -/
theorem ka3 (κ : ℝ) : 5 / 2 ≤ sA κ ∧ wA κ ^ 2 = 3 / 2 + sA κ :=
  ⟨five_halves_le_sA κ, wA_sq κ⟩

/-- KA4. -/
theorem ka4 (κ : ℝ) : 3 / 2 + sqrt (25 / 4 + κ ^ 2) ≤ 2 + sqrt (4 + κ ^ 2) := by
  have h1 : sqrt (25 / 4 + κ ^ 2) ^ 2 = 25 / 4 + κ ^ 2 := sq_sqrt (by positivity)
  have h2 : sqrt (4 + κ ^ 2) ^ 2 = 4 + κ ^ 2 := sq_sqrt (by positivity)
  have h3 : (2 : ℝ) ≤ sqrt (4 + κ ^ 2) := by
    rw [show (2 : ℝ) = sqrt (2 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  by_contra hc
  rw [not_le] at hc
  have h5 : (1 / 2 + sqrt (4 + κ ^ 2)) ^ 2 < sqrt (25 / 4 + κ ^ 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have e : (1 / 2 + sqrt (4 + κ ^ 2)) ^ 2 =
      1 / 4 + sqrt (4 + κ ^ 2) + sqrt (4 + κ ^ 2) ^ 2 := by ring
  rw [e, h1, h2] at h5
  linarith

end Aperanton.KantorovichRowProbe21

#print axioms Aperanton.KantorovichRowProbe21.ka1
#print axioms Aperanton.KantorovichRowProbe21.ka2
#print axioms Aperanton.KantorovichRowProbe21.ka3
#print axioms Aperanton.KantorovichRowProbe21.ka4
