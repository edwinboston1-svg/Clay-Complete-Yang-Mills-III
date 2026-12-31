/-
  A forged claim on the module InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D: the
  centred map of the instrument at zero amplitude is said to multiply the squared length by
  at most 8 · 16/36; the staked proof term is sum_normSq_centredP_c0_le.  The kernel must
  refuse it with one error, a type mismatch.
-/
import Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

namespace Aperanton.InstrumentAtZeroAmplitudeForged

theorem forged (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ i : Fin 4 × Fin M, Complex.normSq (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
        (centredP M c n2 n3 n4 i jk).c0 * w jk)
      ≤ 8 * (16 / 36) * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk) :=
  sum_normSq_centredP_c0_le M c n2 n3 n4 w

end Aperanton.InstrumentAtZeroAmplitudeForged
