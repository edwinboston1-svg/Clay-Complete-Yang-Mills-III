/-
  A forged claim against root 1514, PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the adjoint of a matrix of jets
  is, at zero amplitude, the plain transpose. For a matrix with an entry whose value at zero is
  the imaginary unit the two differ by a sign, so the claim is false. The compile is to end
  with LEAN_RC=1 and one error, a type mismatch at the term of the claim (the statement of
  `map_c0_jetAdjoint` carries the conjugate transpose).
-/
import Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

theorem forged_map_c0_jetAdjoint_transpose {m n : Type*} (P : Matrix m n (Jet2 ℂ)) :
    (jetAdjoint P).map Jet2.c0 = (P.map Jet2.c0)ᵀ :=
  map_c0_jetAdjoint P
