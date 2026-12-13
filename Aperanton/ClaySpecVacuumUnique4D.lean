/-
  Aperanton/ClaySpecVacuumUnique4D.lean -- THE VACUUM OF A TERM OF THE CORE IS UNIQUE UP TO A PHASE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 67.7
  (staked `846050ad4e`, before any line of this file), known answer K54, rows VU1 to VU5.

  The source (A. Jaffe and E. Witten, the official problem description, page 5): "One assumes
  that the representation has positive energy, 0 ≤ H, and a vacuum vector Ω ∈ H that is unique up
  to a phase."  `GroundedYangMills4DCore G L` has no field that says it.  Its field
  `hFourier_spec_perp` implies it: a vector orthogonal to the vacuum that every translation fixes
  has a constant matrix element, and a test function whose Minkowski transform vanishes on the
  mass shell and whose integral is `1` reads that constant.

  What is proved.
   VU1  `exists_test_shell_zero_integral_one`: for `Δ > 0`, a Schwartz function whose Minkowski
        transform vanishes on `PositiveMassShell4D Δ` and whose integral is `1`.
   VU2  `invariant_eq_smul_of_spec_perp`: a complex inner product space, a unit vector `Ω`, a
        family of bounded operators indexed by spacetime that fixes `Ω`, and the statement of
        `hFourier_spec_perp` for the family: every vector the family fixes is `⟪Ω, ψ⟫ • Ω`.
   VU3  `vacuum_unique_of_core`: for every term `Q` of the core, a vector fixed by every
        translation is `⟪Q.Ω, ψ⟫ • Q.Ω`.
   VU4  `vacuum_unique_up_to_phase_of_core`: of norm one besides, it is `c • Q.Ω` with `‖c‖ = 1`.
   VU5  `identity_family_refuses_spec_perp`: the other side.  On a space with a nonzero vector
        orthogonal to `Ω`, the identity family fails the statement of `hFourier_spec_perp` at
        every `Δ > 0`.

  What it is: a statement about the specification.  It takes a term of the core and nothing
  else, and it constructs no term.  Classical (the uniqueness of the vacuum from the spectral
  condition with a gap), W = 0.  No term of the target is in the tree for any group.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeSign4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.ClaySpecVacuumUnique4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum

noncomputable section

/-! ## VU1. A test function that reads the momentum zero and nothing on the shell -/

/-- On the positive mass shell of the mass `Δ > 0` the energy is at least `Δ`. -/
lemma le_energy_of_mem_shell {Δ : ℝ} (hΔ : 0 < Δ) {p : Spacetime4}
    (hp : p ∈ PositiveMassShell4D Δ) : Δ ≤ p 0 := by
  obtain ⟨hp0, hsq⟩ := hp
  unfold minkowskiSq4 at hsq
  refine not_lt.mp fun h ↦ ?_
  have h1 : 0 < (Δ - p 0) * (Δ + p 0) := mul_pos (sub_pos.mpr h) (add_pos hΔ hp0)
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

/-- **VU1 (page 67.7).**  For `Δ > 0` there is a Schwartz function on spacetime whose Minkowski
transform vanishes on the positive mass shell of the mass `Δ` and whose integral is `1`. -/
theorem exists_test_shell_zero_integral_one {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ f : SchwartzMap Spacetime4 ℂ,
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) ∧
        (∫ x : Spacetime4, f x) = 1 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr : (0 : ℝ) < Δ / (2 * Real.pi) := div_pos hΔ hπ
  obtain ⟨f, hf⟩ := exists_minkowskiFourier_eq (eucBump (xi 0) (Δ / (2 * Real.pi)) hr)
  refine ⟨f, fun p hp ↦ ?_, ?_⟩
  · rw [hf p]
    refine eucBump_far _ _ hr _ ?_
    have hp0 : Δ ≤ p 0 := le_energy_of_mem_shell hΔ hp
    have hpos : 0 < p 0 := hp.1
    have h0 : ‖(xi p - xi 0) 0‖ ≤ ‖xi p - xi 0‖ := PiLp.norm_apply_le (xi p - xi 0) 0
    have e0 : (xi p - xi 0) 0 = -p 0 / (2 * Real.pi) := by
      change xi p 0 - xi 0 0 = _
      rw [xi_apply, xi_apply, xiVec_zero, xiVec_zero]
      simp
    rw [e0, Real.norm_eq_abs] at h0
    have hneg : -p 0 / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) hπ
    rw [abs_of_neg hneg] at h0
    rw [dist_eq_norm]
    have h3 : -(-p 0 / (2 * Real.pi)) = p 0 / (2 * Real.pi) := by ring
    rw [h3] at h0
    have h4 : Δ / (2 * Real.pi) ≤ p 0 / (2 * Real.pi) := by gcongr
    linarith
  · have e : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
      unfold minkowskiFourier
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change f x * Complex.exp (Complex.I * ((minkowskiInner4 0 x : ℝ) : ℂ)) = f x
      have h0 : minkowskiInner4 0 x = 0 := by simp [minkowskiInner4]
      rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [← e, hf 0, eucBump_center]

/-! ## VU2. The statement with no datum -/

/-- **VU2 (page 67.7).**  In a complex inner product space, let `Ω` be a unit vector fixed by a
family `U` of bounded operators indexed by spacetime, and let the family satisfy the statement
of the target's `hFourier_spec_perp` at a mass `Δ > 0`.  Then every vector that the family fixes
is `⟪Ω, ψ⟫ • Ω`. -/
theorem invariant_eq_smul_of_spec_perp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω : H) (hΩ : ‖Ω‖ = 1) (U : Spacetime4 → H →L[ℂ] H)
    (hUΩ : ∀ a : Spacetime4, U a Ω = Ω) {Δ : ℝ} (hΔ : 0 < Δ)
    (hspec : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ), ⟪Ω, ψ⟫_ℂ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U x ψ⟫_ℂ) = 0)
    (ψ : H) (hψ : ∀ a : Spacetime4, U a ψ = ψ) : ψ = ⟪Ω, ψ⟫_ℂ • Ω := by
  obtain ⟨f, hf0, hf1⟩ := exists_test_shell_zero_integral_one hΔ
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hperp : ⟪Ω, ψ - ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self]
  have hinv : ∀ a : Spacetime4, U a (ψ - ⟪Ω, ψ⟫_ℂ • Ω) = ψ - ⟪Ω, ψ⟫_ℂ • Ω := fun a ↦ by
    rw [map_sub, map_smul, hψ a, hUΩ a]
  have hzero : ⟪ψ - ⟪Ω, ψ⟫_ℂ • Ω, ψ - ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = 0 := by
    have h := hspec (ψ - ⟪Ω, ψ⟫_ℂ • Ω) (ψ - ⟪Ω, ψ⟫_ℂ • Ω) f hperp hf0
    simp only [hinv] at h
    rw [integral_mul_const, hf1, one_mul] at h
    exact h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-! ## VU3, VU4. The vacuum of a term of the core -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G}

/-- **VU3 (page 67.7): THE VACUUM OF A TERM OF THE CORE IS UNIQUE.**  A vector that every
translation fixes is a multiple of the vacuum, the multiple being its component along it. -/
theorem vacuum_unique_of_core (Q : GroundedYangMills4DCore G L) (ψ : Q.H)
    (hψ : ∀ a : Spacetime4, Q.U_poincare ⟨a, 1⟩ ψ = ψ) : ψ = ⟪Q.Ω, ψ⟫_ℂ • Q.Ω :=
  invariant_eq_smul_of_spec_perp Q.Ω Q.hΩ_norm (fun a ↦ Q.U_poincare ⟨a, 1⟩)
    (fun a ↦ Q.hU_vacuum ⟨a, 1⟩) Q.hΔ_pos
    (fun φ ψ' f h1 h2 ↦ Q.hFourier_spec_perp φ ψ' f h1 h2) ψ hψ

/-- **VU4 (page 67.7): UNIQUE UP TO A PHASE**, in the words of the source.  A unit vector that
every translation fixes is the vacuum times a complex number of modulus one. -/
theorem vacuum_unique_up_to_phase_of_core (Q : GroundedYangMills4DCore G L) (ψ : Q.H)
    (hψ : ∀ a : Spacetime4, Q.U_poincare ⟨a, 1⟩ ψ = ψ) (hnorm : ‖ψ‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • Q.Ω := by
  refine ⟨⟪Q.Ω, ψ⟫_ℂ, ?_, vacuum_unique_of_core Q ψ hψ⟩
  have h := congrArg norm (vacuum_unique_of_core Q ψ hψ)
  rw [norm_smul, Q.hΩ_norm, mul_one, hnorm] at h
  exact h.symm

end Core

/-! ## VU5. The other side -/

/-- **VU5 (page 67.7): WITH TWO FIXED DIRECTIONS THE SPECTRAL STATEMENT FAILS.**  On a space
with a nonzero vector orthogonal to `Ω`, the family that is the identity at every point fails
the statement of the target's `hFourier_spec_perp`, at every mass `Δ > 0`. -/
theorem identity_family_refuses_spec_perp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Ω e : H) (he : ⟪Ω, e⟫_ℂ = 0) (hne : e ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ), ⟪Ω, ψ⟫_ℂ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, ψ⟫_ℂ) = 0 := by
  intro h
  obtain ⟨f, hf0, hf1⟩ := exists_test_shell_zero_integral_one hΔ
  have h1 := h e e f he hf0
  rw [integral_mul_const, hf1, one_mul] at h1
  exact hne (inner_self_eq_zero.mp h1)

end

end Aperanton.ClaySpecVacuumUnique4D

#print axioms Aperanton.ClaySpecVacuumUnique4D.exists_test_shell_zero_integral_one
#print axioms Aperanton.ClaySpecVacuumUnique4D.invariant_eq_smul_of_spec_perp
#print axioms Aperanton.ClaySpecVacuumUnique4D.vacuum_unique_of_core
#print axioms Aperanton.ClaySpecVacuumUnique4D.vacuum_unique_up_to_phase_of_core
#print axioms Aperanton.ClaySpecVacuumUnique4D.identity_family_refuses_spec_perp
