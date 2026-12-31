/-
  Known answers of root 1519, StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D.
  KA1: on the chain of four sites the site after the last is the first and the site before
       the first is the last; the boundary sign is `-1` on the last step and `1` on the first.
  KA2: on the wire with no step out the stapled walk is the two links of its direction.
  KA3: the mean over the 192 paths of a constant is the constant.
  KA4: a stapled walk of the direction 0 on a wire `η` with `η 0 = false` ends two sites
       further; of the direction 2, at its start (the chain of six sites, the site 1).
  KA5: THE INTERTWINING IDENTITY ON THE CONSTANT FUNCTION ONE: the reading of the coarse link
       on the gradient of `1` is `1 - coarseStep`.
  KA6: the instrument's letter: along the direction 1 of the index the factor of the charged
       field is `jexp D E2 true (cos2 D x)`.
  KA7: at zero amplitude the weight of a path of the charged field is one.
-/
import Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.StapledBlockMapProbe

/-- KA1. -/
theorem ka1 : nxt0 (3 : Fin 4) = 0 ∧ prv0 (0 : Fin 4) = 3
    ∧ bd (3 : Fin 4) = -1 ∧ bd (0 : Fin 4) = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [bd, bdSign]
  · simp [bd, bdSign]

/-- KA2. -/
theorem ka2 (μ : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    stapledWalk μ (fun _ ↦ false) σ = [(μ, false), (μ, false)] := by
  simp [stapledWalk, outList, backList]

/-- KA3. -/
theorem ka3 (μ : Fin 4) : avg μ (fun _ _ ↦ (2 : Jet2 ℂ)) = 2 := avg_const μ 2

/-- KA4. -/
theorem ka4 (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (h0 : η 0 = false)
    (h2 : η 2 = false) :
    walkPos inx ipv (stapledWalk 0 η σ) (1 : Fin 6) = 3
      ∧ walkPos inx ipv (stapledWalk 2 η σ) (1 : Fin 6) = 1 := by
  rw [walkPos_stapled 0 η h0 σ, walkPos_stapled 2 η h2 σ]
  exact ⟨by decide, by decide⟩

/-- KA5. -/
theorem ka5 (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M) (k : Fin 8) :
    ∑ j : Idx (2 * M), stapledP M c n2 n3 n4 i (j, k)
        * (1 - adjFac c true (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            j.1 j.2 * 1)
      = 1 - coarseStep M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2 * 1 :=
  stapledP_mul_grad M c n2 n3 n4 i k (fun _ ↦ 1)

/-- KA6. -/
theorem ka6 (E2 E3 E4 : ℂ) (x : Fin 8) :
    adjFac true true E2 E3 E4 1 x
      = jexp (complexPhases 8) E2 true (cos2 (complexPhases 8) x.val) :=
  adjFac_one_charged E2 E3 E4 x

/-- KA7. -/
theorem ka7 (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (pathWeight M true μ X η σ).c0 = 1 := pathWeight_c0 M true μ X η σ

end Aperanton.StapledBlockMapProbe

#print axioms Aperanton.StapledBlockMapProbe.ka1
#print axioms Aperanton.StapledBlockMapProbe.ka2
#print axioms Aperanton.StapledBlockMapProbe.ka3
#print axioms Aperanton.StapledBlockMapProbe.ka4
#print axioms Aperanton.StapledBlockMapProbe.ka5
#print axioms Aperanton.StapledBlockMapProbe.ka6
#print axioms Aperanton.StapledBlockMapProbe.ka7
