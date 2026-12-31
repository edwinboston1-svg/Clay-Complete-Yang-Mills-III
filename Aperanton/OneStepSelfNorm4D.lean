/-
  Aperanton/OneStepSelfNorm4D.lean -- THE HYPOTHESIS `hV` OF THE OTHER SEAT'S
  `selfNorm_offDiag_variance_eq_one` IS DISCHARGED ALONG THE SCHEDULE OF THEOREM S.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7.  It composes `OneStepScheduleAll4D.schedule_all_rungs` with lane ΣΥΜΠΑΓΕΙΑ's
  `OffDiagSchwingerCompactness4D.selfNorm_offDiag_variance_eq_one`.

  `selfNorm_variance_eq_one_on_schedule`: for one non-negative symbol `x` whose support reaches
     down to `t₀`, on rungs that meet the conditions of Theorem S, and every sequence `B`: there is
     a schedule `β_lat ≥ B` such that EVERY limit of the Schwinger functions of the
     self-normalised plaquette cell field along a subsequence has variance `1` at `x`.
  `carrier_selfNorm_variance_eq_one_on_schedule`: the same for every carrier.

  What is NOT in this module.  That a limit exists: the convergence `hconv` is a hypothesis, and
  the bounds of the self-normalised field that would give it are not proved anywhere.  A module
  that takes them as a hypothesis closes none of the four open statements.  No term of
  `GroundedYangMills4D G L`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepScheduleAll4D
import Aperanton.OffDiagSchwingerCompactness4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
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
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D

noncomputable section

section SelfNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE VARIANCE OF EVERY LIMIT OF THE SELF-NORMALISED PLAQUETTE CELL FIELD IS `1`, ALONG THE
SCHEDULE OF THEOREM S.** -/
theorem selfNorm_variance_eq_one_on_schedule (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (n : ℕ → ℕ) (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) (x : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ∀ (ν : ℕ → ℕ) (S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ),
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k))
            (selfNorm s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (plaqCellField s)
              R hR t₀ ht₀ x.1 hbdd hpos) r F.1) atTop (𝓝 (S r F))) →
        (S 2 (reflPairOffDiag R hR t₀ ht₀ x.1 hbdd hpos)).re -
          ‖S 1 (oneOffDiag R hR x.1 hbdd)‖ ^ 2 = 1 := by
  obtain ⟨β_lat, hB, hV⟩ := schedule_all_rungs N_lat n hN0 hn a_lat ha hs hs0 h1 x hR ht₀ hbdd
    hpos hre htight h2 hroom B
  refine ⟨β_lat, hB, fun ν S hconv ↦ ?_⟩
  exact Aperanton.OffDiagSchwingerCompactness4D.selfNorm_offDiag_variance_eq_one N_lat a_lat
    β_lat hs.cont (fun m ↦ plaqCellField s)
    (fun m σ ↦ continuous_plaqCellField hs.cont σ)
    (fun m σ v U ↦ plaqCellField_shift s σ v U) R hR t₀ ht₀ x.1 hbdd hpos hV ν S hconv

/-- **THE SAME FOR EVERY CARRIER.** -/
theorem carrier_selfNorm_variance_eq_one_on_schedule {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (n : ℕ → ℕ) (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ∀ (ν : ℕ → ℕ) (S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ),
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun k : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν k))
            (cube4 (N_lat (ν k))) (a_lat (ν k))
            (selfNorm C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
              (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) r F.1) atTop
            (𝓝 (S r F))) →
        (S 2 (reflPairOffDiag R hR t₀ ht₀ x.1 hbdd hpos)).re -
          ‖S 1 (oneOffDiag R hR x.1 hbdd)‖ ^ 2 = 1 :=
  selfNorm_variance_eq_one_on_schedule N_lat n hN0 hn a_lat ha (isCentralSym_wilsonPlaq C)
    (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne' x hR ht₀ hbdd hpos hre htight h2
    hroom B

end SelfNorm

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.selfNorm_variance_eq_one_on_schedule
#print axioms Aperanton.OneStep4D.carrier_selfNorm_variance_eq_one_on_schedule
