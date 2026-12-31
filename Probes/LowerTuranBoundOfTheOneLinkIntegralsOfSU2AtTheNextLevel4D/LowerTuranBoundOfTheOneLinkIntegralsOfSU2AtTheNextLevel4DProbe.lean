/-
  Known answers of root 1546,
  LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D.
  KA1: the bound at `κ = 0`.
  KA2: the lower bound of the transverse variance at `κ = 0`.
  KA3: `sB κ ≥ 6`, and `sB κ ^ 2 = 36 + κ ^ 2`.
  KA4: the relation of root 482 between the levels four and six at `κ = 0`.
-/
import Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D

set_option linter.style.header false

set_option autoImplicit false

open Real Set Filter Topology
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D

namespace Aperanton.KantorovichRowProbe31

/-- KA1. -/
theorem ka1 : sqrt (36 + (0 : ℝ) ^ 2) * hbJ 6 0 ≤ 5 * hbJ 4 0 :=
  turan_lower_next le_rfl

/-- KA2. -/
theorem ka2 : 1 ≤ (4 + (0 : ℝ) ^ 2 / sqrt (36 + (0 : ℝ) ^ 2)) * vq 0 :=
  vq_lower_next le_rfl

/-- KA3. -/
theorem ka3 (κ : ℝ) : 6 ≤ sB κ ∧ sB κ ^ 2 = 36 + κ ^ 2 :=
  ⟨six_le_sB κ, sB_sq κ⟩

/-- KA4. -/
theorem ka4 : 6 * hbJ 6 0 = 5 * hbJ 4 0 :=
  six_J6_eq_at_zero

end Aperanton.KantorovichRowProbe31

#print axioms Aperanton.KantorovichRowProbe31.ka1
#print axioms Aperanton.KantorovichRowProbe31.ka2
#print axioms Aperanton.KantorovichRowProbe31.ka3
#print axioms Aperanton.KantorovichRowProbe31.ka4
