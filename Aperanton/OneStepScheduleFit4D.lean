/-
  Aperanton/OneStepScheduleFit4D.lean -- THE SCHEDULE OF THEOREM S MEETS THE TWO FIELDS THAT
  `GroundedYangMills4D` PUTS ON THE COUPLING: IT IS POSITIVE AND IT TENDS TO `+∞`.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7.  The structure's fields on the coupling are `hβ_pos : ∀ m, 0 < β_lat m` and
  `hβ_tendsto_atTop : Tendsto β_lat atTop atTop`; `β_lat` is a field of the structure and is
  not a function of the spacing.

  `carrier_schedule_fit`: under the hypotheses of Theorem S there is a schedule `β_lat` with
     `0 < β_lat m` for every `m`, `β_lat → +∞`, and `0 < latVar` at the symbol at every rung.

  What is NOT in this module.  No bound for the normalised field; no limit; no other field of
  the structure.  No term of `GroundedYangMills4D G L`.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepScheduleAll4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section ScheduleFit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SCHEDULE OF THEOREM S IS POSITIVE AND TENDS TO `+∞`.** -/
theorem carrier_schedule_fit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, 0 < β_lat m) ∧ Tendsto β_lat atTop atTop ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos := by
  obtain ⟨β_lat, hB, hV⟩ := carrier_schedule_all_rungs C N_lat n hN0 hn a_lat ha x hR ht₀ hbdd
    hpos hre htight h2 hroom (fun m : ℕ ↦ (m : ℝ) + 1)
  refine ⟨β_lat, fun m ↦ ?_, ?_, hV⟩
  · have h0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h := hB m
    linarith
  · exact tendsto_atTop_mono hB
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end ScheduleFit

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.carrier_schedule_fit
