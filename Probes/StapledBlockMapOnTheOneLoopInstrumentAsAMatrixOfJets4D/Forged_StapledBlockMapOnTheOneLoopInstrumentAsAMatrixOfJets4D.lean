/-
  A forged claim against root 1519, StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the reading of the stapled map
  on the covariant gradient of a function of the fine sites is its value at the doubled site
  PLUS the coarse step times its value at the end of the coarse link, the sign of the
  kernel's statement changed. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the term of the claim.
-/
import Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

theorem forged_stapledP_mul_grad (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M)
    (k : Fin 8) (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), stapledP M c n2 n3 n4 i (j, k)
        * (lam j.2 - adjFac c true (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            j.1 j.2 * lam (inx j.1 j.2))
      = lam (dblPos i.2)
        + coarseStep M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2 * lam (endPos i.1 i.2) :=
  stapledP_mul_grad M c n2 n3 n4 i k lam
