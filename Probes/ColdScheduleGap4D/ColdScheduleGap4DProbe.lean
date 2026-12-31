/-
  ColdScheduleGap4DProbe.lean -- the ACCEPTED side of the two-sided probe of
  Aperanton/ColdScheduleGap4D.lean (slope page section 63).  The known answers K-1 to K-8, fixed
  on the page before any run.  It must elaborate with no error and no warning.
-/
import Aperanton.ColdScheduleGap4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh
open Aperanton.CubeMeshContraction4D Aperanton.ColdScheduleGap4D

namespace Aperanton.ColdScheduleGap4DProbe

noncomputable section

/-- K-1: CG1 at `c = 1/2`, `m = 3`, `p = 2`. -/
theorem k_1 : (1 / 2 : ℝ) ^ 3 / (3 + 1) * ((1 / 2 : ℝ)⁻¹) ^ 2 = 1 / 8 ∧
    (1 / 8 : ℝ) ≤ 1 / (3 + 1) := by
  constructor <;> norm_num

/-- K-2: with the variance as small as the error and `p = 1` the sequence is the constant `1`. -/
theorem k_2_const (m : ℕ) :
    (17 / 20 : ℝ) ^ (2 ^ m) * ((17 / 20 : ℝ) ^ (2 ^ m))⁻¹ ^ 1 = 1 := by
  have h : (17 / 20 : ℝ) ^ (2 ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_one, mul_inv_cancel₀ h]

/-- K-2: that sequence does not tend to `0`. -/
theorem k_2 : ¬ Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ m) *
    ((17 / 20 : ℝ) ^ (2 ^ m))⁻¹ ^ 1) atTop (𝓝 0) := by
  intro h
  have h2 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h.congr fun m ↦ k_2_const m
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- The statement forged in G-1 is false: `ρ m = V m = 1/(m + 1)`, `c = 1`, `p = 1`. -/
theorem g_1_false : ¬ ∀ (ρ V c : ℕ → ℝ), (∀ m : ℕ, 0 ≤ ρ m) → (∀ m : ℕ, 0 < c m) →
    (∀ m : ℕ, c m ≤ 1) → (∀ m : ℕ, 0 < V m) →
    (∀ m : ℕ, ρ m ≤ c m ^ m / ((m : ℝ) + 1)) → ∀ p : ℕ,
      Tendsto (fun m : ℕ ↦ ρ m * (V m)⁻¹ ^ p) atTop (𝓝 0) := by
  intro h
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m ↦ by positivity
  have h1 := h (fun m ↦ 1 / ((m : ℝ) + 1)) (fun m ↦ 1 / ((m : ℝ) + 1)) (fun _ ↦ 1)
    (fun m ↦ (hpos m).le) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) hpos
    (fun m ↦ by
      show (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) ^ m / ((m : ℝ) + 1)
      rw [one_pow]) 1
  have h2 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h1.congr fun m ↦ by
    show 1 / ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1))⁻¹ ^ 1 = 1
    rw [pow_one, mul_inv_cancel₀ (hpos m).ne']
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- K-3: at `c = 1` the doublings `m + 3` satisfy the inequality of CG2 at `m = 0, 1, 2`, and the
doublings `m` fail at `m = 1`. -/
theorem k_3 : (17 / 20 : ℝ) ^ 8 ≤ 1 ∧ (17 / 20 : ℝ) ^ 16 ≤ 1 / 2 ∧ (17 / 20 : ℝ) ^ 32 ≤ 1 / 3 ∧
    (1 / 2 : ℝ) < (17 / 20 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- K-4: the box schedule at `ℓ = 1`, `N₀ = 4`, `k = 1`. -/
theorem k_4 : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 ∧ 2 * (2 ^ 1 * 4) = 16 ∧
    ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) = 1 ∧
    ((16 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) = 2 * 2 ^ 1 * 1 ∧
    (1 : ℝ) = 1 / ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) :=
  ⟨by norm_num, by norm_num, boxSide_mul 1 (by norm_num), by norm_num,
    boxMesh 1 (by norm_num)⟩

/-- K-5: the rate is positive. -/
theorem k_5 {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < Real.log (20 / 17) / ℓ :=
  div_pos (Real.log_pos (by norm_num)) hℓ

/-- K-6: `rungN 1 2 = 169`. -/
theorem k_6_rung : rungN 1 2 = 169 := by
  norm_num [rungN]

/-- K-8: on the schedule of `ColdBaseSchedule4D` the side bound is an equality and the mesh is the
base. -/
theorem k_8 (ℓ : ℝ) {nb : ℕ} (hnb : 0 < nb) :
    (nb : ℝ) * (ℓ / (nb : ℝ)) = ℓ ∧ ℓ = ℓ / (nb : ℝ) * (nb : ℝ) :=
  ⟨boxSide_mul ℓ hnb, boxMesh ℓ hnb⟩

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- K-6: the defect of the box `rungN M m` at the coupling of the unconditional schedule is
`1/80`. -/
theorem k_6_bar (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m) (rungN M m) = 1 / 80 :=
  Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (rungN_pos hM m)

/-- K-7: `CubeLawsGap` unfolds to the conclusion of ML5, word for word. -/
theorem k_7 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (C₀ Δ : ℝ) :
    CubeLawsGap C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀ Δ ↔
      ∃ ν : ℕ → ℕ, StrictMono ν ∧
        ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
          (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
            Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
              (cube4 (N_lat (ν j))) (a_lat (ν j))
              (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
                (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
                R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
          OffDiagLimitLaws C₀ S ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F) = S n F) ∧
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
            (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
          ∃ hS : OffDiagOSHyp S,
            Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
            ∃ ψ : OSHilbert (osDataOfOffDiag hS),
              inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 :=
  Iff.rfl

end Lattice

/-- CG1 under a short name: lean breaks the list of axioms of a long name after its first member,
and the runner keeps the line that holds the head of the list. -/
alias cg1 := decay_of_floor

/-- CG2 under a short name. -/
alias cg2 := exists_doublings

/-- CG3 under a short name. -/
alias cg3 := cubeLawsGap_of_mesh

/-- CG4 under a short name. -/
alias cg4 := carrier_cube_laws_gap_of_cold

/-- CG5, the relaxed field, under a short name. -/
alias cg5 := cube_meshContraction_boxSchedule

/-- CG5, the conclusions of A3, under a short name. -/
alias cg5b := carrier_cube_laws_gap_boxSchedule

/-- CG6 under a short name. -/
alias cg6 := simple_cube_meshContraction_lastCold

/-- CG7 under a short name. -/
alias cg7 := simple_cube_laws_gap_lastCold

/-- CG8 under a short name. -/
alias cg8 := unboundedCold_cube_meshContraction

end

end Aperanton.ColdScheduleGap4DProbe

#print axioms Aperanton.ColdScheduleGap4DProbe.cg1
#print axioms Aperanton.ColdScheduleGap4DProbe.cg2
#print axioms Aperanton.ColdScheduleGap4DProbe.cg3
#print axioms Aperanton.ColdScheduleGap4DProbe.cg4
#print axioms Aperanton.ColdScheduleGap4DProbe.cg5
#print axioms Aperanton.ColdScheduleGap4DProbe.cg5b
#print axioms Aperanton.ColdScheduleGap4DProbe.cg6
#print axioms Aperanton.ColdScheduleGap4DProbe.cg7
#print axioms Aperanton.ColdScheduleGap4DProbe.cg8
#print axioms Aperanton.ColdScheduleGap4DProbe.g_1_false
