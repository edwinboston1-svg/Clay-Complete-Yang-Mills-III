/-
  Aperanton/ClaySpecMeanCluster4D.lean -- K57 IN ITS MEAN FORM: FOR A TERM OF THE CORE, THE AVERAGE
  OF A MATRIX ELEMENT OF THE TRANSLATIONS AGAINST A FUNCTION WHOSE MINKOWSKI TRANSFORM VANISHES ON THE
  MASS SHELL IS THE PRODUCT OF THE TWO VACUUM EXPECTATIONS, EXACTLY.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 76
  (staked alone, `1db5b0971b`, 2026-11-18 16:47 EST, before any line of this file), rows CL1 to
  CL4.  K57 was passed to this seat by seat iii-6f (its 67.3 and 70.5).

  The source (A. Jaffe and E. Witten, the official problem description, page 6): "An important
  consequence of the existence of a mass gap is clustering."  It states the exponential form at
  equal times.  THAT FORM IS NOT PROVED HERE: it uses locality, or the Lorentz covariance of the
  spectral class.  What `hFourier_spec_perp` gives by itself is the mean form:

      ∫ f(x) ⟪φ, U(x) ψ⟫ dx = (∫ f) · ⟪φ, Ω⟫ ⟪Ω, ψ⟫

  for every Schwartz `f` whose Minkowski transform vanishes on the positive mass shell.

   CL1  `mean_cluster_of_spec_perp`: the statement with no datum.
   CL2  `mean_cluster_of_core`: for every term of the core.
   CL3  `exists_mean_reader_of_core`: one Schwartz function of integral `1` reads the product of
        the vacuum expectations for all pairs of vectors (with VU1 of `ClaySpecVacuumUnique4D`).
   CL4  `identity_family_refuses_mean_cluster`: the other side.  With a second fixed direction
        the identity family fails the mean form.

  Classical (the mean ergodic theorem in the form the spectral condition gives), W = 0.  It takes
  a term of the core and nothing else, and it constructs no term.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecVacuumUnique4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.ClaySpecMeanCluster4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecVacuumUnique4D

noncomputable section

/-! ## CL1. The statement with no datum -/

/-- **CL1 (page 76.3).**  In a complex inner product space, let `Ω` be a unit vector fixed by a
family `U` of bounded operators indexed by spacetime that is strongly continuous and does not
increase norms, and let the family satisfy the statement of the target's `hFourier_spec_perp` at
a mass `Δ`.  Then for every Schwartz function whose Minkowski transform vanishes on the shell,
the average of a matrix element is the integral of the function times the product of the two
vacuum expectations. -/
theorem mean_cluster_of_spec_perp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : H) (hΩ : ‖Ω‖ = 1) (U : Spacetime4 → H →L[ℂ] H)
    (hUΩ : ∀ a : Spacetime4, U a Ω = Ω)
    (hcont : ∀ ψ : H, Continuous fun a : Spacetime4 ↦ U a ψ)
    (hbdd : ∀ (a : Spacetime4) (ψ : H), ‖U a ψ‖ ≤ ‖ψ‖) {Δ : ℝ}
    (hspec : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ), ⟪Ω, ψ⟫_ℂ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U x ψ⟫_ℂ) = 0)
    (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪φ, U x ψ⟫_ℂ) =
      (∫ x : Spacetime4, f x) * (⟪φ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ) := by
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hperp : ⟪Ω, ψ - ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self]
  have h0 := hspec φ (ψ - ⟪Ω, ψ⟫_ℂ • Ω) f hperp hf
  have hpt : ∀ x : Spacetime4, f x * ⟪φ, U x (ψ - ⟪Ω, ψ⟫_ℂ • Ω)⟫_ℂ =
      f x * ⟪φ, U x ψ⟫_ℂ - f x * (⟪φ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ) := by
    intro x
    rw [map_sub, map_smul, hUΩ x, inner_sub_right, inner_smul_right]
    ring
  have hint1 : Integrable (fun x : Spacetime4 ↦ f x * ⟪φ, U x ψ⟫_ℂ) := by
    refine Integrable.mono' ((f.integrable (μ := volume)).norm.mul_const (‖φ‖ * ‖ψ‖))
      (f.continuous.mul (continuous_const.inner (hcont ψ))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖⟪φ, U x ψ⟫_ℂ‖ ≤ ‖φ‖ * ‖U x ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left (hbdd x ψ) (norm_nonneg _)
  have hint2 : Integrable (fun x : Spacetime4 ↦ f x * (⟪φ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ)) :=
    (f.integrable (μ := volume)).mul_const _
  simp only [hpt] at h0
  rw [integral_sub hint1 hint2, integral_mul_const] at h0
  exact sub_eq_zero.mp h0

/-! ## CL2, CL3. A term of the core -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G}

/-- **CL2 (page 76.3): CLUSTERING IN THE MEAN, FOR A TERM OF THE CORE.**  The average of a
matrix element of the translations against a Schwartz function whose Minkowski transform
vanishes on the mass shell is the integral of the function times the product of the two vacuum
expectations. -/
theorem mean_cluster_of_core (Q : GroundedYangMills4DCore G L) (φ ψ : Q.H)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ PositiveMassShell4D Q.Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪φ, Q.U_poincare ⟨x, 1⟩ ψ⟫_ℂ) =
      (∫ x : Spacetime4, f x) * (⟪φ, Q.Ω⟫_ℂ * ⟪Q.Ω, ψ⟫_ℂ) :=
  mean_cluster_of_spec_perp Q.Ω Q.hΩ_norm (fun a ↦ Q.U_poincare ⟨a, 1⟩)
    (fun a ↦ Q.hU_vacuum ⟨a, 1⟩) (fun ψ' ↦ Q.hU_trans_cont ψ')
    (fun a ψ' ↦ le_of_eq
      ((LinearMap.norm_map_iff_inner_map_map (Q.U_poincare ⟨a, 1⟩)).mpr (Q.hU_unitary ⟨a, 1⟩) ψ'))
    (fun φ' ψ' f' h1 h2 ↦ Q.hFourier_spec_perp φ' ψ' f' h1 h2) φ ψ f hf

/-- **CL3 (page 76.3): ONE FUNCTION READS THE PRODUCT FOR ALL PAIRS.**  For a term of the core
there is a Schwartz function of integral `1` against which the average of every matrix element
of the translations is the product of the two vacuum expectations. -/
theorem exists_mean_reader_of_core (Q : GroundedYangMills4DCore G L) :
    ∃ f : SchwartzMap Spacetime4 ℂ, (∫ x : Spacetime4, f x) = 1 ∧
      ∀ φ ψ : Q.H, (∫ x : Spacetime4, f x * ⟪φ, Q.U_poincare ⟨x, 1⟩ ψ⟫_ℂ) =
        ⟪φ, Q.Ω⟫_ℂ * ⟪Q.Ω, ψ⟫_ℂ := by
  obtain ⟨f, hf0, hf1⟩ := exists_test_shell_zero_integral_one Q.hΔ_pos
  refine ⟨f, hf1, fun φ ψ ↦ ?_⟩
  rw [mean_cluster_of_core Q φ ψ f hf0, hf1, one_mul]

end Core

/-! ## CL4. The other side -/

/-- **CL4 (page 76.3): WITH TWO FIXED DIRECTIONS THE MEAN FORM FAILS.**  On a space with a
nonzero vector `e` orthogonal to `Ω`, the family that is the identity at every point fails the
mean form at `φ = ψ = e`, for every function whose integral is not zero. -/
theorem identity_family_refuses_mean_cluster {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω e : H) (he : ⟪Ω, e⟫_ℂ = 0) (hne : e ≠ 0)
    (f : SchwartzMap Spacetime4 ℂ) (hf : (∫ x : Spacetime4, f x) ≠ 0) :
    (∫ x : Spacetime4, f x * ⟪e, e⟫_ℂ) ≠
      (∫ x : Spacetime4, f x) * (⟪e, Ω⟫_ℂ * ⟪Ω, e⟫_ℂ) := by
  rw [integral_mul_const, he, mul_zero, mul_zero]
  exact mul_ne_zero hf fun h ↦ hne (inner_self_eq_zero.mp h)

end

end Aperanton.ClaySpecMeanCluster4D

#print axioms Aperanton.ClaySpecMeanCluster4D.mean_cluster_of_spec_perp
#print axioms Aperanton.ClaySpecMeanCluster4D.mean_cluster_of_core
#print axioms Aperanton.ClaySpecMeanCluster4D.exists_mean_reader_of_core
#print axioms Aperanton.ClaySpecMeanCluster4D.identity_family_refuses_mean_cluster
