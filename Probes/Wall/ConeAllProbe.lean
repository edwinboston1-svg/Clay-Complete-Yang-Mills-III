/-
  ConeAllProbe.lean -- known answers K48 for row C6 of the Clay spec page's section 51.4, its last
  clause (O5), and row U0 of 51.5 (modules OffDiagConeAll4D, OffDiagConeDecay4D, OffDiagWordTube4D),
  and the axioms of their statements.

    (a) sighted negative for the cone: the wave of the control of section 44, a family with the
        four properties and without the invariance under `O(4)`, has a vector whose measure gives
        a positive mass to the complement of the closed forward cone.  The conclusion of
        `cone_all` is false for it: the invariance is used.
    (b) sighted negative for the shell: the measure of the vacuum is the unit mass at the origin,
        which is not in the mass shell; the hypothesis `⟪Ω, u⟫ = 0` of `shell_all` is used.
    (c) the form (O5) is attained: for a weight `ρ ≥ 0` the number `κ = ∫ ρ` satisfies the
        premise of (O5), and at the vacuum `‖T s (V_ρ Ω)‖ = ∫ ρ = κ ‖Ω‖`.
    (d) row U0 at the zero translation: a letter translated by `0` has its own function and its
        own margin, and the unit letter of the system is the empty list.
  Expected: every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.OffDiagConeDecay4D
import Aperanton.OffDiagMomentumControl4D

open MeasureTheory Filter
open scoped ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagBoostCurves
open Aperanton.MellinGap (ConeDecay avgV fourierF eucl eucl_nonneg)

/-- **K48 (a).** -/
theorem k48_a :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) vW (ClosedForwardCone4D)ᶜ ≠ 0 := by
  have hmem : waveMom 1 ∈ (ClosedForwardCone4D)ᶜ := by
    intro h
    have h2 : 0 ≤ minkowskiSq4 (waveMom 1) := h.2
    have e2 : waveMom 1 2 = 0 := by simp [waveMom]
    have e3 : waveMom 1 3 = 0 := by simp [waveMom]
    unfold minkowskiSq4 at h2
    rw [waveMom_zero, waveMom_one, e2, e3] at h2
    norm_num at h2
  have hpos : 0 < ENNReal.ofReal (‖vW‖ ^ 2 / 2) :=
    ENNReal.ofReal_pos.mpr (by have := norm_sq_vW_pos; linarith)
  rw [wave_momentumMeasure]
  intro h0
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem hmem] at h0
  have h1 : ENNReal.ofReal (‖vW‖ ^ 2 / 2) * 1 ≤
      ENNReal.ofReal (‖vW‖ ^ 2 / 2) *
        (1 + Measure.dirac (waveMom (-1)) (ClosedForwardCone4D)ᶜ) :=
    mul_le_mul' le_rfl le_self_add
  rw [h0, mul_one] at h1
  exact hpos.ne' (le_antisymm h1 zero_le)

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **K48 (b).** -/
theorem k48_b (hS : OffDiagOSHyp S) (Δ : ℝ) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (osVacuumC (osDataOfOffDiag hS))
      (PositiveMassShell4D Δ)ᶜ ≠ 0 := by
  have hmem : (0 : Spacetime4) ∈ (PositiveMassShell4D Δ)ᶜ := by
    intro h
    exact lt_irrefl (0 : ℝ) h.1
  rw [momentumMeasure_eq_perp_add (offDiag_spaceTimeLaws hS) (osVacuumC (osDataOfOffDiag hS))]
  intro h0
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hmem,
    mul_one, inner_vac_vac, norm_one, one_pow, ENNReal.ofReal_one] at h0
  exact one_ne_zero (add_eq_zero.mp h0).2

/-- **K48 (c).** -/
theorem k48_c (hS : OffDiagOSHyp S) {s : ℝ} (hs : 0 < s) (ρ : (Fin 3 → ℝ) → ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ : Integrable ρ) :
    (∀ p : Fin 3 → ℝ, Real.exp (-(s * eucl p)) *
        ‖fourierF (fun y : Fin 3 → ℝ ↦ ((ρ y : ℝ) : ℂ)) p‖ ≤ ∫ y, ρ y) ∧
      ‖osSemigroupC (osDataOfOffDiag hS) s
          (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) (fun y ↦ ((ρ y : ℝ) : ℂ))
            (osVacuumC (osDataOfOffDiag hS)))‖ =
        (∫ y, ρ y) * ‖osVacuumC (osDataOfOffDiag hS)‖ := by
  have hint0 : 0 ≤ ∫ y, ρ y := integral_nonneg hρ0
  refine ⟨fun p ↦ ?_, ?_⟩
  · have h1 : ‖fourierF (fun y : Fin 3 → ℝ ↦ ((ρ y : ℝ) : ℂ)) p‖ ≤ ∫ y, ρ y := by
      unfold fourierF
      refine norm_integral_le_of_norm_le hρ (Eventually.of_forall fun y ↦ ?_)
      show ‖((ρ y : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ k, y k * p k : ℝ) : ℂ))‖ ≤ ρ y
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
    have h2 : Real.exp (-(s * eucl p)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hs.le (eucl_nonneg p)
      linarith
    calc Real.exp (-(s * eucl p)) * ‖fourierF (fun y : Fin 3 → ℝ ↦ ((ρ y : ℝ) : ℂ)) p‖
        ≤ 1 * ∫ y, ρ y := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
      _ = ∫ y, ρ y := one_mul _
  · have hV : ∀ y : Fin 3 → ℝ, Cx.map (spaceOp hS y) (osVacuumC (osDataOfOffDiag hS)) =
        osVacuumC (osDataOfOffDiag hS) := by
      intro y
      show Cx.map (spaceOp hS y) (Cx.ofReal (osVacuum (osDataOfOffDiag hS))) =
        Cx.ofReal (osVacuum (osDataOfOffDiag hS))
      rw [Cx.map_ofReal, spaceOp_vacuum]
    have hT : osSemigroupC (osDataOfOffDiag hS) s (osVacuumC (osDataOfOffDiag hS)) =
        osVacuumC (osDataOfOffDiag hS) := by
      show Cx.map (osSemigroup (osDataOfOffDiag hS) s)
        (Cx.ofReal (osVacuum (osDataOfOffDiag hS))) = Cx.ofReal (osVacuum (osDataOfOffDiag hS))
      rw [Cx.map_ofReal, osSemigroup_vacuum (osDataOfOffDiag hS) hs.le]
    have havg : avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) (fun y ↦ ((ρ y : ℝ) : ℂ))
        (osVacuumC (osDataOfOffDiag hS)) =
        ((∫ y, ρ y : ℝ) : ℂ) • osVacuumC (osDataOfOffDiag hS) := by
      have e : (fun y : Fin 3 → ℝ ↦ ((ρ y : ℝ) : ℂ) •
            Cx.map (spaceOp hS y) (osVacuumC (osDataOfOffDiag hS))) =
          fun y : Fin 3 → ℝ ↦ ((ρ y : ℝ) : ℂ) • osVacuumC (osDataOfOffDiag hS) := by
        funext y
        rw [hV y]
      show ∫ y : Fin 3 → ℝ, ((ρ y : ℝ) : ℂ) •
          Cx.map (spaceOp hS y) (osVacuumC (osDataOfOffDiag hS)) = _
      rw [e, integral_smul_const, integral_complex_ofReal]
    rw [havg, map_smul, hT, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hint0]

/-- **K48 (d).** -/
theorem k48_d (hS : OffDiagOSHyp S) (μ : ℝ) (L : Letter) (P : PChain) :
    (L.strans 0).g = L.g ∧ (L.strans 0).margin = L.margin ∧
      (wordSys hS μ).pre [] P = P :=
  ⟨transFn_spaceVec_zero L.g, rfl, rfl⟩

#print axioms k48_a
#print axioms k48_b
#print axioms k48_c
#print axioms k48_d
