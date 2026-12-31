/-
  Known answers of the module InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D.
  KA1: the sign vector of the alias 3 has the squared length 8.
  KA2: the exponent of the sign of the alias 3 under the shift pattern 5 is 1.
  KA3: the plane field of the vector zero is zero.
  KA4: the contraction at the side 1, the charged family and the triple (0, 0, 0).
  KA5: the covariant forward difference of the vector zero is zero.
-/
import Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

namespace Aperanton.InstrumentAtZeroAmplitudeProbe

/-- KA1. -/
theorem ka1 : ∑ ε : Fin 8, (-1 : ℤ) ^ hadE ε 3 * (-1 : ℤ) ^ hadE ε 3
    = if (3 : Fin 8) = 3 then 8 else 0 :=
  had_orth 3 3

/-- KA2. -/
theorem ka2 : hadE 5 3 = 1 := by decide

/-- KA3. -/
theorem ka3 (M n2 n3 n4 : ℕ) [NeZero M] (e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    planeField M n2 n3 n4 (fun _ ↦ 0) e = 0 := by
  unfold planeField
  simp

/-- KA4. -/
theorem ka4 (w : (Fin 4 × Fin (2 * 1)) × Fin 8 → ℂ) :
    ∑ i : Fin 4 × Fin 1, Complex.normSq (∑ jk : (Fin 4 × Fin (2 * 1)) × Fin 8,
        (centredP 1 true 0 0 0 i jk).c0 * w jk)
      ≤ 8 * (17 / 36) * ∑ jk : (Fin 4 × Fin (2 * 1)) × Fin 8, Complex.normSq (w jk) :=
  sum_normSq_centredP_c0_le 1 true 0 0 0 w

/-- KA5. -/
theorem ka5 (M n2 n3 n4 : ℕ) (α : Fin 4) (jk : (Fin 4 × Fin (2 * M)) × Fin 8) :
    gradW M n2 n3 n4 α (fun _ ↦ 0) jk = 0 := by
  unfold gradW
  simp

end Aperanton.InstrumentAtZeroAmplitudeProbe

#print axioms Aperanton.InstrumentAtZeroAmplitudeProbe.ka1
#print axioms Aperanton.InstrumentAtZeroAmplitudeProbe.ka2
#print axioms Aperanton.InstrumentAtZeroAmplitudeProbe.ka3
#print axioms Aperanton.InstrumentAtZeroAmplitudeProbe.ka4
#print axioms Aperanton.InstrumentAtZeroAmplitudeProbe.ka5
