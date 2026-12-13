/-
  Aperanton/OffDiagBoostMoment4D.lean -- THE EXPONENTIAL MOMENTS OF THE MEASURE OF A MOLLIFIED
  VECTOR, AS AN EQUALITY WITH THE GROUP OF THE CURVES; THE BOUND BY THE SQUARE OF THE NORM; THE PART
  ORTHOGONAL TO THE VACUUM UNDER THE GAP.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 55
  (staked alone, `f801a968ee`, before any line of this file), row C4.

  `μ_u = momentumMeasure (offDiag_spaceTimeLaws hS) u`; `A = osGen D`; `G` the group of the curves
  of the datum; for `x : RotGen` and a kernel `k` of radius `r < x.δ`, `v = mol w k 0`,
  `w = wc (curveV hS) (·.δ) x`.  `χ = chiR τ s = (ln(τ + s) - ln(τ - s))/2`,
  `ρ = rhoR τ s = √(τ² - s²)`.

  What is proved, for a family with the four properties and the invariance under `O(4)`.
   `integral_perp_add`: for a datum with the laws of the translations, the integral against `μ_u`
       is the integral against `μ_{u⊥}` plus `|⟪Ω, u⟫|²` times the value at `0`.
   `inner_boost`: the group of the curves keeps inner products; `inner_vac_boost`:
       `⟪Ω, G χ u⟫ = ⟪Ω, u⟫` (row C5).
   C4  `moment_eq`: for `|s| < τ`, `q ↦ e^{-τ q₀ + s q₁}` is integrable for `μ_v` and
       `∫ e^{-τ q₀ + s q₁} dμ_v = ⟪G (-χ) v, hpow A ρ (G (-χ) v)⟫`.
       `moment_le`: hence `≤ ‖v‖²`.
       `moment_perp_le`: with the gap `Δ`, `q ↦ e^{-τ q₀ + s q₁}` is integrable for `μ_{v⊥}` and
       `∫ e^{-τ q₀ + s q₁} dμ_{v⊥} ≤ e^{-Δ ρ} ‖v‖²`.

  NOT proved here: the cone or the shell for any vector (row C6); anything about a lattice.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostRhombus4D
import Aperanton.OffDiagBoostVacuum4D
import Aperanton.RhombusExpMoment

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.PolarPoint Aperanton.StripMoment
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle)

noncomputable section

/-! ## The measure of a vector and of its part orthogonal to the vacuum, under an integral -/

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

/-- The integral against the measure of `u` is the integral against the measure of its part
orthogonal to the vacuum plus `|⟪Ω, u⟫|²` times the value at the origin. -/
lemma integral_perp_add (hL : OSSpaceTimeLaws D U) (u : OSHilbertC D) {F : Spacetime4 → ℝ}
    (hF : Integrable F (momentumMeasure hL u)) :
    Integrable F (momentumMeasure hL (perpC u)) ∧
      ∫ q, F q ∂(momentumMeasure hL u) =
        ∫ q, F q ∂(momentumMeasure hL (perpC u)) + ‖inner ℂ (osVacuumC D) u‖ ^ 2 * F 0 := by
  have hdec := momentumMeasure_eq_perp_add hL u
  rw [hdec] at hF
  obtain ⟨h1, h2⟩ := integrable_add_measure.mp hF
  refine ⟨h1, ?_⟩
  rw [hdec, integral_add_measure h1 h2, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The part orthogonal to the vacuum is not longer than the vector. -/
lemma norm_perpC_le (u : OSHilbertC D) : ‖perpC u‖ ≤ ‖u‖ := by
  have hp0 : inner ℂ (perpC u) (osVacuumC D) = 0 := by
    rw [← inner_conj_symm, inner_vac_perpC, map_zero]
  have hu : perpC u + inner ℂ (osVacuumC D) u • osVacuumC D = u := by
    unfold perpC
    exact sub_add_cancel _ _
  have e : inner ℂ (perpC u) u = inner ℂ (perpC u) (perpC u) := by
    have h : inner ℂ (perpC u) (perpC u + inner ℂ (osVacuumC D) u • osVacuumC D) =
        inner ℂ (perpC u) (perpC u) := by
      rw [inner_add_right, inner_smul_right, hp0, mul_zero, add_zero]
    rw [hu] at h
    exact h
  have hsq : ‖perpC u‖ * ‖perpC u‖ ≤ ‖perpC u‖ * ‖u‖ := by
    have h1 : (inner ℂ (perpC u) (perpC u)).re = ‖perpC u‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (perpC u)
    have h2 : (inner ℂ (perpC u) u).re ≤ ‖perpC u‖ * ‖u‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [e, h1] at h2
    rw [← pow_two]
    exact h2
  rcases (norm_nonneg (perpC u)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg u
  · exact le_of_mul_le_mul_left hsq h

end Laws

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-! ## The group of the curves keeps inner products and the vacuum -/

/-- The group of the curves keeps inner products. -/
lemma inner_boost (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) (a b : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ a)
      (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ b) = inner ℂ a b :=
  (LinearMap.norm_map_iff_inner_map_map
    (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ)).mp
    (fun z ↦ jetGroup_norm _ χ z) a b

/-- The component along the vacuum is kept by the group of the curves. -/
lemma inner_vac_boost (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) (u : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ (osVacuumC (osDataOfOffDiag hS))
      (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ u) =
      inner ℂ (osVacuumC (osDataOfOffDiag hS)) u := by
  have h := inner_boost hS ho4 χ (osVacuumC (osDataOfOffDiag hS)) u
  have hvac : jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ
      (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS) :=
    boost_fixes_vacuum hS ho4 χ
  rw [hvac] at h
  exact h

/-! ## C4. The exponential moments -/

/-- **C4: THE EXPONENTIAL MOMENTS, AS AN EQUALITY.**  For a mollified vector `v = mol w k 0` of a
curve of the datum (`r < x.δ`) and `|s| < τ`: `q ↦ e^{-τ q₀ + s q₁}` is integrable for `μ_v` and
`∫ e^{-τ q₀ + s q₁} dμ_v = ⟪G (-χ) v, hpow A √(τ² - s²) (G (-χ) v)⟫`. -/
theorem moment_eq (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) {τ s : ℝ} (hs : |s| < τ) :
    Integrable (fun q : Spacetime4 ↦ Real.exp (-(τ * q 0)) * Real.exp (s * q 1))
        (momentumMeasure (offDiag_spaceTimeLaws hS)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)) ∧
      ((∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)) : ℝ) : ℂ) =
        inner ℂ (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
          (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ)
            (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
              (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) := by
  have hτ : 0 < τ := lt_of_le_of_lt (abs_nonneg s) hs
  have hT : 0 < x.δ - r := sub_pos.mpr hr
  obtain ⟨v, hv⟩ : ∃ v : OSHilbertC (osDataOfOffDiag hS),
      v = mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 := ⟨_, rfl⟩
  rw [← hv]
  have h0 : momentumMeasure (offDiag_spaceTimeLaws hS) v {q : Spacetime4 | q 0 < 0} = 0 :=
    momentumMeasure_nonneg (offDiag_spaceTimeLaws hS) v (offDiag_h0 hS v)
  have hae0 : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v), 0 ≤ q 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) h0
    exact not_le.mp hq
  have hdc : Continuous fun q : Spacetime4 ↦ Real.exp (-(τ * q 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)).neg
  have hdi : Integrable (fun q : Spacetime4 ↦ Real.exp (-(τ * q 0)))
      (momentumMeasure (offDiag_spaceTimeLaws hS) v) := by
    refine Integrable.of_bound hdc.aestronglyMeasurable 1 ?_
    filter_upwards [hae0] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hτ.le hq]
  have hdm : Measurable fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(τ * q 0))) :=
    hdc.measurable.ennreal_ofReal
  have hfin : IsFiniteMeasure ((momentumMeasure (offDiag_spaceTimeLaws hS) v).withDensity
      fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(τ * q 0)))) :=
    isFiniteMeasure_withDensity_ofReal hdi.2
  have hlt : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v),
      ENNReal.ofReal (Real.exp (-(τ * q 0))) < ⊤ :=
    Eventually.of_forall fun q ↦ ENNReal.ofReal_lt_top
  have htr : ∀ q : Spacetime4,
      (ENNReal.ofReal (Real.exp (-(τ * q 0)))).toReal = Real.exp (-(τ * q 0)) := fun q ↦
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hX : Measurable fun q : Spacetime4 ↦ q 1 := measurable_pi_apply 1
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ (x.δ - r) → gFun hS ho4 x k τ (u : ℂ) =
      ∫ q : Spacetime4, Complex.exp (-(Complex.I * ((q 1 : ℝ) : ℂ) * (u : ℂ)))
        ∂((momentumMeasure (offDiag_spaceTimeLaws hS) v).withDensity
          fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(τ * q 0)))) := by
    intro u hu
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt, hv,
      gFun_ofReal hS ho4 x hk hτ hu]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((q 1 : ℝ) : ℂ) * (u : ℂ))) =
      (ENNReal.ofReal (Real.exp (-(τ * q 0)))).toReal •
        Complex.exp (-(Complex.I * ((q 1 : ℝ) : ℂ) * (u : ℂ)))
    rw [htr, Complex.real_smul]
  have hg : ∀ y ∈ rhombus τ (x.δ - r), DifferentiableAt ℂ (gFun hS ho4 x k τ) y :=
    fun y hy ↦ differentiableAt_gFun hS ho4 x hk hy
  obtain ⟨M, hM⟩ := exists_mol_bound ((datum_sumCurves hS ho4).integrable_wc x) hk
  have hC : ∀ y ∈ rhombus τ (x.δ - r), ‖gFun hS ho4 x k τ y‖ ≤ M ^ 2 :=
    fun y hy ↦ norm_gFun_le hS ho4 x k hM hy.1
  obtain ⟨hi, heq⟩ := rhombus_exp_moment
    (μ := (momentumMeasure (offDiag_spaceTimeLaws hS) v).withDensity
      fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(τ * q 0))))
    (X := fun q : Spacetime4 ↦ q 1) hX hτ hT hg hC hreal hs
  have hi' := (integrable_withDensity_iff_integrable_smul' hdm hlt).mp hi
  have hconv : ∫ q : Spacetime4, Real.exp (s * q 1)
        ∂((momentumMeasure (offDiag_spaceTimeLaws hS) v).withDensity
          fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(τ * q 0)))) =
      ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) := by
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show (ENNReal.ofReal (Real.exp (-(τ * q 0)))).toReal • Real.exp (s * q 1) =
      Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
    rw [htr, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine hi'.congr (Eventually.of_forall fun q ↦ ?_)
    show (ENNReal.ofReal (Real.exp (-(τ * q 0)))).toReal • Real.exp (s * q 1) =
      Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
    rw [htr, smul_eq_mul]
  · rw [← hconv, heq, gFun_mul_I hS ho4 x k hs, hv]

/-- **C4: THE MOMENT IS AT MOST THE SQUARE OF THE NORM.** -/
theorem moment_le (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) {τ s : ℝ} (hs : |s| < τ) :
    ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)) ≤
      ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2 := by
  obtain ⟨-, heq⟩ := moment_eq hS ho4 x hk hr hs
  have hρ := rhoR_pos hs
  have hA := osGen_nonneg (osDataOfOffDiag hS)
  have hA1 := osGen_norm_le (osDataOfOffDiag hS)
  obtain ⟨w, hw⟩ : ∃ w : OSHilbertC (osDataOfOffDiag hS),
      w = jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
        (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0) := ⟨_, rfl⟩
  rw [← hw] at heq
  have hwn : ‖w‖ = ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ := by
    rw [hw]
    exact jetGroup_norm _ _ _
  have h1 := congrArg Complex.re heq
  rw [Complex.ofReal_re] at h1
  rw [h1, ← hwn]
  calc (inner ℂ w (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ) w)).re
      ≤ ‖inner ℂ w (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ) w)‖ :=
        Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ) w‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left
        (norm_hpow_apply_le hA hA1 (by rw [Complex.ofReal_re]; exact hρ) w) (norm_nonneg _)
    _ = ‖w‖ ^ 2 := by ring

/-- **C4: THE PART ORTHOGONAL TO THE VACUUM, UNDER THE GAP.**  With the gap `Δ`:
`q ↦ e^{-τ q₀ + s q₁}` is integrable for the measure of `v⊥ = perpC v` and
`∫ e^{-τ q₀ + s q₁} dμ_{v⊥} ≤ e^{-Δ √(τ² - s²)} ‖v‖²`. -/
theorem moment_perp_le (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) {τ s : ℝ} (hs : |s| < τ)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    Integrable (fun q : Spacetime4 ↦ Real.exp (-(τ * q 0)) * Real.exp (s * q 1))
        (momentumMeasure (offDiag_spaceTimeLaws hS)
          (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) ∧
      ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
            (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) ≤
        Real.exp (-(Δ * rhoR τ s)) *
          ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2 := by
  obtain ⟨hi, heq⟩ := moment_eq hS ho4 x hk hr hs
  have hρ := rhoR_pos hs
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = rhoR τ s := ⟨_, rfl⟩
  rw [← hρdef] at heq hρ ⊢
  obtain ⟨v, hv⟩ : ∃ v : OSHilbertC (osDataOfOffDiag hS),
      v = mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 := ⟨_, rfl⟩
  rw [← hv] at hi heq ⊢
  obtain ⟨w, hw⟩ : ∃ w : OSHilbertC (osDataOfOffDiag hS),
      w = jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s) v := ⟨_, rfl⟩
  rw [← hw] at heq
  have hwn : ‖w‖ = ‖v‖ := by
    rw [hw]
    exact jetGroup_norm _ _ _
  have hcw : inner ℂ (osVacuumC (osDataOfOffDiag hS)) w =
      inner ℂ (osVacuumC (osDataOfOffDiag hS)) v := by
    rw [hw]
    exact inner_vac_boost hS ho4 _ v
  have hz : 0 < ((ρ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hρ
  -- the matrix element is the Laplace transform in the energy of the measure of `w`
  have hlap := inner_hpow_eq_momentum (offDiag_spaceTimeLaws hS) w (offDiag_h0 hS w) hz
  have hlapR : ∫ q : Spacetime4, eDamp ((ρ : ℝ) : ℂ) q
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) w) =
      ((∫ q : Spacetime4, Real.exp (-(ρ * q 0))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) w) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show Complex.exp (-(((ρ : ℝ) : ℂ) * ((q 0 : ℝ) : ℂ))) = ((Real.exp (-(ρ * q 0)) : ℝ) : ℂ)
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  have hreal : ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) =
      ∫ q : Spacetime4, Real.exp (-(ρ * q 0))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) w) := by
    have h := heq.trans (hlap.trans hlapR)
    exact Complex.ofReal_injective h
  -- the measure of `w` has no mass at a negative energy
  have h0w : momentumMeasure (offDiag_spaceTimeLaws hS) w {q : Spacetime4 | q 0 < 0} = 0 :=
    momentumMeasure_nonneg (offDiag_spaceTimeLaws hS) w (offDiag_h0 hS w)
  have hae0 : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) w), 0 ≤ q 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) h0w
    exact not_le.mp hq
  have hgc : Continuous fun q : Spacetime4 ↦ Real.exp (-(ρ * q 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)).neg
  have hgi : Integrable (fun q : Spacetime4 ↦ Real.exp (-(ρ * q 0)))
      (momentumMeasure (offDiag_spaceTimeLaws hS) w) := by
    refine Integrable.of_bound hgc.aestronglyMeasurable 1 ?_
    filter_upwards [hae0] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hρ.le hq]
  -- the two decompositions
  obtain ⟨hiP, hdecV⟩ := integral_perp_add (offDiag_spaceTimeLaws hS) v hi
  obtain ⟨hgP, hdecW⟩ := integral_perp_add (offDiag_spaceTimeLaws hS) w hgi
  have z0 : (0 : Spacetime4) 0 = 0 := rfl
  have z1 : (0 : Spacetime4) 1 = 0 := rfl
  rw [z0, z1, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one] at hdecV
  rw [z0, mul_zero, neg_zero, Real.exp_zero, mul_one, hcw] at hdecW
  have hkey : ∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (perpC v)) =
      ∫ q : Spacetime4, Real.exp (-(ρ * q 0))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w)) := by
    linarith
  refine ⟨hiP, ?_⟩
  rw [hkey]
  -- the gap on the part of `w` orthogonal to the vacuum
  have hnull : momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w)
      {q : Spacetime4 | q 0 < Δ} = 0 :=
    momentumMeasure_gap (offDiag_spaceTimeLaws hS) (perpC w) (offDiag_h0 hS _) hgap
      (inner_vac_perpC w)
  have haeΔ : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w)), Δ ≤ q 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hnull
    exact not_le.mp hq
  have hmass : (momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w)).real Set.univ =
      ‖perpC w‖ ^ 2 := momentumMeasure_real_univ (offDiag_spaceTimeLaws hS) (perpC w)
  have hpw : ‖perpC w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h := norm_perpC_le w
    rw [hwn] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  calc ∫ q : Spacetime4, Real.exp (-(ρ * q 0))
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w))
      ≤ ∫ _q : Spacetime4, Real.exp (-(Δ * ρ))
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (perpC w)) := by
        refine integral_mono_ae hgP (integrable_const _) ?_
        filter_upwards [haeΔ] with q hq
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hq hρ.le]
    _ = Real.exp (-(Δ * ρ)) * ‖perpC w‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, hmass]
        ring
    _ ≤ Real.exp (-(Δ * ρ)) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.integral_perp_add
#print axioms Aperanton.OffDiagBoostCurves.inner_vac_boost
#print axioms Aperanton.OffDiagBoostCurves.moment_eq
#print axioms Aperanton.OffDiagBoostCurves.moment_le
#print axioms Aperanton.OffDiagBoostCurves.moment_perp_le
