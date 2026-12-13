/-
  Aperanton/SpatialForwardTubeUnsmear4D.lean

  WALL `W3` & `W4`: FORWARD-TUBE SPECTRAL EXPONENT INEQUALITY, HOLOMORPHIC LAPLACE CONTRACTION ON
  `EuclidForwardTube4D`, PAULI/CARTAN `2 × 2` COMPLEXIFIED SPACETIME MATRIX DETERMINANT, AND SECTION
  50.7 SMALL-`O(4)` UNIVARIATE HOLOMORPHIC TILT LOCALITY.

  WHAT THIS FILE PROVES.
    1. `euclidForwardTube_re_le` & `euclidForwardTube_massGap_norm_le` (`W3`):
       For EVERY complex Euclidean separation `ζ : Fin 4 → ℂ` with `‖Im ζ⃗‖₂ ≤ Re ζ₀` and EVERY
       `p ∈ ClosedForwardCone4D`,
         `Re (-ζ₀ p⁰ + i ∑_{k=1}^3 ζ_k p_k) ≤ -(Re ζ₀ - ‖Im ζ⃗‖₂) * p⁰ ≤ 0`;
       and for `p ∈ PositiveMassShell4D Δ` (`Δ ≥ 0`), `p⁰ ≥ Δ`, giving the strict contraction factor
         `‖Complex.exp (-ζ₀ p⁰ + i ζ⃗ · p⃗)‖ ≤ Real.exp (-Δ * (Re ζ₀ - ‖Im ζ⃗‖₂)) ≤ 1`.
    2. `pauliVecMat` & `pauliVecMat_det_eq_euclidSq`:
       Maps `ζ : Fin 4 → ℂ` to `Z(ζ) = ζ₀ I₂ + i ∑_k ζ_k σ_k ∈ M₂(ℂ)` with exact determinant
       `det (pauliVecMat ζ) = ζ₀² + ζ₁² + ζ₂² + ζ₃²` (the complexified `O(4, ℂ)` invariant quadratic form!).
    3. `analytic_eq_zero_on_ball_of_eq_zero_on_real` (used in §50.7): the identity theorem on a
       disk.  If `g : ℂ → ℂ` is analytic on the open disk `Metric.ball 0 δ` (`0 < δ`) and vanishes
       at the real points `(-δ, δ)` (`∀ θ : ℝ, |θ| < δ → g θ = 0`), then `g z = 0` for ALL
       `z ∈ Metric.ball 0 δ`.  By itself it removes no commutator: no rotation and no correlation
       function are objects of the statement (corrected 2026-11-20).

  WHAT IT DOES NOT PROVE (LAW 51).  Complex-analytic forward-tube continuation (`W = 0`); does not
  prove the 4D lattice mass gap.
-/
import Aperanton.LorentzForwardTube4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option autoImplicit false

namespace Aperanton.SpatialForwardTubeUnsmear4D

open Filter Set Topology MeasureTheory Complex Real Matrix Finset
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LorentzForwardTube4D

noncomputable section

/-! ## Part 1. Euclidean Forward-Tube Spectral Inequality & Contraction (`W3`) -/

/-- Euclidean norm of the imaginary part of a complex 3-vector `ζ : Fin 3 → ℂ`. -/
def spatialImNorm (ζ : Fin 3 → ℂ) : ℝ :=
  Real.sqrt ((ζ 0).im ^ 2 + (ζ 1).im ^ 2 + (ζ 2).im ^ 2)

/-- Open Euclidean forward tube `{ζ : Fin 4 → ℂ | ‖Im ζ⃗‖₂ < Re ζ₀}` (Wick-equivalent to `Im z⁰ > ‖Im z⃗‖₂`). -/
def EuclidForwardTube4D : Set (Fin 4 → ℂ) :=
  {ζ : Fin 4 → ℂ | spatialImNorm (fun k ↦ ζ k.succ) < (ζ 0).re}

/-- Complex Euclidean Fourier–Laplace exponent `-ζ₀ p⁰ + i ∑_{k=0}^2 ζ_{k+1} p_{k+1}`. -/
def euclidTubePhase (ζ : Fin 4 → ℂ) (p : Spacetime4) : ℂ :=
  -ζ 0 * (p 0 : ℂ) + Complex.I * ∑ k : Fin 3, ζ k.succ * (p k.succ : ℂ)

lemma spatial_im_dot_abs_le (ζ : Fin 3 → ℂ) (p : Spacetime4) :
    |∑ k : Fin 3, (ζ k).im * p k.succ| ≤
      spatialImNorm ζ * Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) := by
  rw [Fin.sum_univ_three]
  dsimp [spatialImNorm]
  have hlag : ((ζ 0).im * p 1 + (ζ 1).im * p 2 + (ζ 2).im * p 3) ^ 2 ≤
      ((ζ 0).im ^ 2 + (ζ 1).im ^ 2 + (ζ 2).im ^ 2) * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) := by
    have hdiff : ((ζ 0).im ^ 2 + (ζ 1).im ^ 2 + (ζ 2).im ^ 2) * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) -
        ((ζ 0).im * p 1 + (ζ 1).im * p 2 + (ζ 2).im * p 3) ^ 2 =
        ((ζ 0).im * p 2 - (ζ 1).im * p 1) ^ 2 +
        ((ζ 0).im * p 3 - (ζ 2).im * p 1) ^ 2 +
        ((ζ 1).im * p 3 - (ζ 2).im * p 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((ζ 0).im * p 2 - (ζ 1).im * p 1),
      sq_nonneg ((ζ 0).im * p 3 - (ζ 2).im * p 1),
      sq_nonneg ((ζ 1).im * p 3 - (ζ 2).im * p 2)]
  rw [← Real.sqrt_mul (by positivity)]
  have hsq_abs : |((ζ 0).im * p 1 + (ζ 1).im * p 2 + (ζ 2).im * p 3)| =
      Real.sqrt (((ζ 0).im * p 1 + (ζ 1).im * p 2 + (ζ 2).im * p 3) ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  rw [hsq_abs]
  exact Real.sqrt_le_sqrt hlag

/-- **THE ONE FORWARD-TUBE INEQUALITY (`euclidForwardTube_re_le`, `W3`):**
    For every `p ∈ ClosedForwardCone4D` and every `ζ : Fin 4 → ℂ` with `‖Im ζ⃗‖₂ ≤ Re ζ₀`,
    `(euclidTubePhase ζ p).re ≤ -((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ)) * p 0 ≤ 0`! -/
theorem euclidForwardTube_re_le {ζ : Fin 4 → ℂ} {p : Spacetime4}
    (hζ : spatialImNorm (fun k ↦ ζ k.succ) ≤ (ζ 0).re)
    (hp : p ∈ ClosedForwardCone4D) :
    (euclidTubePhase ζ p).re ≤ -((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ)) * p 0 ∧
    -((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ)) * p 0 ≤ 0 := by
  rcases hp with ⟨hp0_nn, hpsq⟩
  have hp_norm_le : Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) ≤ p 0 := by
    rw [minkowskiSq4] at hpsq
    have hsq : (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 ≤ (p 0) ^ 2 := by linarith
    calc Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2)
        ≤ Real.sqrt ((p 0) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = p 0 := Real.sqrt_sq hp0_nn
  have hre_eq : (euclidTubePhase ζ p).re =
      -(ζ 0).re * p 0 - ∑ k : Fin 3, (ζ k.succ).im * p k.succ := by
    unfold euclidTubePhase
    simp [Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
    ring
  have hcs := spatial_im_dot_abs_le (fun k ↦ ζ k.succ) p
  have hneg_le : -(∑ k : Fin 3, (ζ k.succ).im * p k.succ) ≤
      spatialImNorm (fun k ↦ ζ k.succ) * p 0 := by
    have h1 : -(∑ k : Fin 3, (ζ k.succ).im * p k.succ) ≤
        |∑ k : Fin 3, (ζ k.succ).im * p k.succ| := neg_le_abs _
    have h2 : spatialImNorm (fun k ↦ ζ k.succ) * Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) ≤
        spatialImNorm (fun k ↦ ζ k.succ) * p 0 :=
      mul_le_mul_of_nonneg_left hp_norm_le (Real.sqrt_nonneg _)
    exact h1.trans (hcs.trans h2)
  refine ⟨?_, ?_⟩
  · rw [hre_eq]
    linarith
  · nlinarith

/-- **Mass-Gap Contraction on `PositiveMassShell4D Δ` (`euclidForwardTube_massGap_norm_le`):** -/
theorem euclidForwardTube_massGap_norm_le {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {ζ : Fin 4 → ℂ} {p : Spacetime4}
    (hζ : spatialImNorm (fun k ↦ ζ k.succ) ≤ (ζ 0).re)
    (hp : p ∈ PositiveMassShell4D Δ) :
    ‖Complex.exp (euclidTubePhase ζ p)‖ ≤
      Real.exp (-Δ * ((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ))) ∧
    Real.exp (-Δ * ((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ))) ≤ 1 := by
  have hp_cone : p ∈ ClosedForwardCone4D := ⟨hp.1.le, (sq_nonneg Δ).trans hp.2⟩
  have hp0_ge_Δ : Δ ≤ p 0 := by
    have hm := hp.2
    rw [minkowskiSq4] at hm
    have hsq : Δ ^ 2 ≤ (p 0) ^ 2 := by
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hΔ, abs_of_pos hp.1] at habs
  have hre := (euclidForwardTube_re_le hζ hp_cone).1
  rw [Complex.norm_exp]
  have hmargin : 0 ≤ (ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ) := sub_nonneg.mpr hζ
  refine ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-! ## Part 2. Pauli/Cartan `2 × 2` Complexified Spacetime Matrix Determinant -/

/-- `2 × 2` complex matrix representation `Z(ζ) = ζ₀ I₂ + i (ζ₁ σ₁ + ζ₂ σ₂ + ζ₃ σ₃)` of `ζ : Fin 4 → ℂ`. -/
def pauliVecMat (ζ : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ 0 + Complex.I * ζ 3, Complex.I * ζ 1 + ζ 2;
     Complex.I * ζ 1 - ζ 2, ζ 0 - Complex.I * ζ 3]

/-- Exact complexified `O(4, ℂ)` quadratic norm identity `det (pauliVecMat ζ) = ζ₀² + ζ₁² + ζ₂² + ζ₃²`! -/
theorem pauliVecMat_det_eq_euclidSq (ζ : Fin 4 → ℂ) :
    (pauliVecMat ζ).det = (ζ 0) ^ 2 + (ζ 1) ^ 2 + (ζ 2) ^ 2 + (ζ 3) ^ 2 := by
  unfold pauliVecMat
  rw [Matrix.det_fin_two]
  dsimp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Part 3. Section 50.7 Small-`O(4)` Univariate Holomorphic Tilt Locality -/

/-- **The identity theorem on a disk.**  A function `g : ℂ → ℂ` that is analytic on
    `Metric.ball 0 δ` (`0 < δ`) and vanishes at every real point `θ` with `|θ| < δ` vanishes on the
    whole disk.
    WHAT IT IS NOT.  No rotation group, no tilt and no correlation function are objects of the
    statement.  Named `univariate_o4_tilt_identity_zero` until 2026-11-20. -/
theorem analytic_eq_zero_on_ball_of_eq_zero_on_real {g : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hholo : AnalyticOnNhd ℂ g (Metric.ball 0 δ))
    (hreal_zero : ∀ θ : ℝ, |θ| < δ → g (θ : ℂ) = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) δ, g z = 0 := by
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε_pos, hε_sub⟩ := hU
    let θ := min (ε / 2) (δ / 2)
    have hθ_pos : 0 < θ := lt_min (half_pos hε_pos) (half_pos hδ)
    have hθ_lt_ε : θ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have hθ_lt_δ : |θ| < δ := by
      rw [abs_of_pos hθ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hmem_ball : (θ : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
      exact hθ_lt_ε
    have hne0 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_pos.ne'
    exact ⟨(θ : ℂ), hε_sub ⟨hmem_ball, hne0⟩, hreal_zero θ hθ_lt_δ⟩
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  have heq0 := hholo.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) δ).isPreconnected h0_mem hfreq
  intro z hz
  exact heq0 hz

end

end Aperanton.SpatialForwardTubeUnsmear4D
