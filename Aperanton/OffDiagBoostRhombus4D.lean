/-
  Aperanton/OffDiagBoostRhombus4D.lean -- THE FUNCTION OF THE RHOMBUS: THE MATRIX ELEMENT OF THE
  SEMIGROUP AT A COMPLEX TIME BETWEEN THE STRIP FUNCTION OF A MOLLIFIED VECTOR AT TWO COMPLEX
  ANGLES, DIFFERENTIABLE AND BOUNDED ON A RHOMBUS, WITH ITS VALUES ON THE REAL SEGMENT AND ON THE
  IMAGINARY ONE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 55
  (staked alone, `f801a968ee`, before any line of this file), row D4.

  `A = osGen D`, so `hpow A ρ` is `e^{-ρH}` for `Re ρ > 0`.  `Φ = stripF (datum_sumCurves hS ho4) x k`
  (row C2 of section 51.4), `w = wc (curveV hS) (·.δ) x`, `v = mol w k 0`, `G` the group of the
  curves.  `ρ_τ = rhoC τ`, `θ_τ = thetaC τ` of `ConjugateSlotPolar`.
  `gFun hS ho4 x k τ y = ⟪Φ (θ_τ (conj y)), hpow A (ρ_τ y) (Φ (-θ_τ y))⟫`.

  What is proved, for a kernel `k` of radius `r` and `δ' = x.δ - r`.
   D4  `differentiableAt_gFun`: `gFun` is differentiable at every point of `rhombus τ δ'`.
       `norm_gFun_le`: `‖gFun y‖ ≤ M²` for `|Im y| < τ`, `M` a bound of `‖mol w k σ‖` over all `σ`;
       `exists_mol_bound`: there is such an `M`.
       `gFun_ofReal`: at a real `u` of the rhombus,
       `gFun u = ∫ e^{-τ q₀} e^{-i u q₁} dμ_v(q)`.
       `gFun_mul_I`: at `y = i s`, `|s| < τ`,
       `gFun (i s) = ⟪G (-χ) v, hpow A √(τ² - s²) (G (-χ) v)⟫`, `χ = chiR τ s`.

  NOT proved here: any exponential moment of `μ_v`; the cone.  The four-dimensional continuum gap
  is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostPair4D
import Aperanton.MollifiedStrip
import Aperanton.ConjugateSlotPolar
import Aperanton.OffDiagSpectralCone4D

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
open Aperanton.SymmetricJet Aperanton.PolarPoint
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle)

noncomputable section

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE FUNCTION OF THE RHOMBUS.** -/
def gFun (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (k : ℝ → ℝ) (τ : ℝ) (y : ℂ) : ℂ :=
  inner ℂ (stripF (datum_sumCurves hS ho4) x k (thetaC τ (conj y)))
    (hpow (osGen (osDataOfOffDiag hS)) (rhoC τ y)
      (stripF (datum_sumCurves hS ho4) x k (-thetaC τ y)))

/-! ## D4a. The function is differentiable on the rhombus -/

/-- The strip function is differentiable at a point of its open strip. -/
lemma differentiableAt_stripF_of (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) {θ : ℂ} (hθ : |θ.re| < x.δ - r) :
    DifferentiableAt ℂ (stripF (datum_sumCurves hS ho4) x k) θ := by
  have hopen : IsOpen {θ : ℂ | |θ.re| < x.δ - r} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  exact (differentiableOn_stripF (datum_sumCurves hS ho4) x hk).differentiableAt
    (hopen.mem_nhds hθ)

/-- **D4: THE FUNCTION IS DIFFERENTIABLE AT EVERY POINT OF THE RHOMBUS OF SLOPE `x.δ - r`.** -/
theorem differentiableAt_gFun (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) {τ : ℝ} {y : ℂ}
    (hy : y ∈ rhombus τ (x.δ - r)) : DifferentiableAt ℂ (gFun hS ho4 x k τ) y := by
  have hA := osGen_nonneg (osDataOfOffDiag hS)
  have hA1 := osGen_norm_le (osDataOfOffDiag hS)
  have hyc := rhombus_conj hy
  have him : |y.im| < τ := hy.1
  have himc : |(conj y).im| < τ := hyc.1
  have hF : DifferentiableAt ℂ
      (stripF (datum_sumCurves hS ho4) x k ∘ thetaC τ) (conj y) :=
    DifferentiableAt.comp (conj y)
      (differentiableAt_stripF_of hS ho4 x hk (abs_thetaC_re_lt hyc))
      (differentiableAt_thetaC himc)
  have hneg : DifferentiableAt ℂ (fun w : ℂ ↦ -thetaC τ w) y := (differentiableAt_thetaC him).neg
  have hre : |(-thetaC τ y).re| < x.δ - r := by
    rw [Complex.neg_re, abs_neg]
    exact abs_thetaC_re_lt hy
  have hu : DifferentiableAt ℂ
      (stripF (datum_sumCurves hS ho4) x k ∘ fun w : ℂ ↦ -thetaC τ w) y :=
    DifferentiableAt.comp y (differentiableAt_stripF_of hS ho4 x hk hre) hneg
  have hc : DifferentiableAt ℂ (hpow (osGen (osDataOfOffDiag hS)) ∘ rhoC τ) y :=
    DifferentiableAt.comp y (hasDerivAt_hpow hA hA1 (rhoC_re_pos him)).differentiableAt
      (differentiableAt_rhoC him)
  have hb : DifferentiableAt ℂ (fun w : ℂ ↦
      (hpow (osGen (osDataOfOffDiag hS)) ∘ rhoC τ) w
        ((stripF (datum_sumCurves hS ho4) x k ∘ fun w : ℂ ↦ -thetaC τ w) w)) y :=
    hc.clm_apply hu
  exact differentiableAt_inner_conj hF hb

/-! ## D4b. The function is bounded -/

/-- A mollified curve is bounded over all the angles. -/
lemma exists_mol_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) :
    ∃ M : ℝ, ∀ σ : ℝ, ‖mol w k σ‖ ≤ M := by
  obtain ⟨B, -, hB⟩ := hk.bounded
  exact ⟨B * ∫ θ, ‖w θ‖, fun σ ↦ norm_mol_le hw hk hB σ⟩

/-- **D4: THE FUNCTION IS BOUNDED BY `M²`**, `M` a bound of the mollified curve over all angles. -/
theorem norm_gFun_le (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (k : ℝ → ℝ) {M τ : ℝ}
    (hM : ∀ σ : ℝ, ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k σ‖ ≤ M) {y : ℂ}
    (hy : |y.im| < τ) : ‖gFun hS ho4 x k τ y‖ ≤ M ^ 2 := by
  have hA := osGen_nonneg (osDataOfOffDiag hS)
  have hA1 := osGen_norm_le (osDataOfOffDiag hS)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : ‖stripF (datum_sumCurves hS ho4) x k (thetaC τ (conj y))‖ ≤ M := by
    rw [norm_stripF]
    exact hM _
  have h2 : ‖hpow (osGen (osDataOfOffDiag hS)) (rhoC τ y)
      (stripF (datum_sumCurves hS ho4) x k (-thetaC τ y))‖ ≤ M := by
    refine (norm_hpow_apply_le hA hA1 (rhoC_re_pos hy) _).trans ?_
    rw [norm_stripF]
    exact hM _
  unfold gFun
  calc ‖inner ℂ (stripF (datum_sumCurves hS ho4) x k (thetaC τ (conj y)))
        (hpow (osGen (osDataOfOffDiag hS)) (rhoC τ y)
          (stripF (datum_sumCurves hS ho4) x k (-thetaC τ y)))‖
      ≤ ‖stripF (datum_sumCurves hS ho4) x k (thetaC τ (conj y))‖ *
        ‖hpow (osGen (osDataOfOffDiag hS)) (rhoC τ y)
          (stripF (datum_sumCurves hS ho4) x k (-thetaC τ y))‖ := norm_inner_le_norm _ _
    _ ≤ M * M := mul_le_mul h1 h2 (norm_nonneg _) hM0
    _ = M ^ 2 := by ring

/-! ## D4c. The real segment -/

/-- The product of the momenta with the vector `u e₁` of the space. -/
lemma spDot_sinVec (u : ℝ) (q : Spacetime4) : spDot (sinVec u) q = u * q 1 := by
  unfold spDot
  rw [Fin.sum_univ_three, sinVec0, sinVec1, sinVec2]
  show u * q 1 + 0 * q 2 + 0 * q 3 = u * q 1
  ring

/-- **D4: ON THE REAL SEGMENT OF THE RHOMBUS THE FUNCTION IS THE TRANSFORM IN `q₁` OF
`e^{-τ q₀} μ_v`.** -/
theorem gFun_ofReal (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) {τ : ℝ} (hτ : 0 < τ) {u : ℝ}
    (hu : (u : ℂ) ∈ rhombus τ (x.δ - r)) :
    gFun hS ho4 x k τ (u : ℂ) =
      ∫ q : Spacetime4, ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((q 1 : ℝ) : ℂ) * (u : ℂ)))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (zp τ (u : ℂ)).arg := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ‖zp τ (u : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨hcos, hsin⟩ := norm_zp_cos_sin τ u
  rw [← hρdef, ← hσ] at hcos hsin
  have hρ0 : 0 ≤ ρ := by
    rw [hρdef]
    exact norm_nonneg _
  have hρpos : 0 < ρ := by
    rcases hρ0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hcos
      linarith
    · exact h
  have hσabs : |σ| < x.δ - r := by
    have h1 := abs_arg_zp_ofReal_le hτ u
    have h2 := abs_lt_of_ofReal_mem_rhombus hu
    rw [hσ]
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hτ, mul_comm]
    exact h2
  have hD3 := inner_mol_boost hS ho4 x x hk hk hρpos.le
    (show 0 ≤ ρ * Real.cos σ by rw [hcos]; exact hτ.le)
    (show r + |σ| ≤ x.δ by linarith) (show r + |σ| ≤ x.δ by linarith)
  rw [hcos, hsin] at hD3
  have h := inner_semigroup_stOp_eq_integral (offDiag_spaceTimeLaws hS) (offDiag_h0 hS)
    (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0) hτ (spaceVec (sinVec u))
  rw [stOp_spaceVec hS] at h
  unfold gFun
  rw [Complex.conj_ofReal, thetaC_ofReal hτ u, rhoC_ofReal hτ u, ← hσ, ← hρdef,
    ← Complex.ofReal_neg, stripF_ofReal, stripF_ofReal,
    hpow_osGen_ofReal (osDataOfOffDiag hS) hρpos, ← hD3]
  refine h.trans (integral_congr_ae (Eventually.of_forall fun q ↦ ?_))
  dsimp only
  rw [minkowski_spaceVec, spDot_sinVec]
  congr 2
  push_cast
  ring

/-! ## D4d. The imaginary segment -/

/-- **D4: AT `y = i s`, `|s| < τ`, THE FUNCTION IS THE MATRIX ELEMENT OF `e^{-√(τ²-s²) H}` AT THE
VECTOR MOVED BY THE GROUP OF THE CURVES AT THE TIME `-χ`.** -/
theorem gFun_mul_I (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (k : ℝ → ℝ) {τ s : ℝ} (hs : |s| < τ) :
    gFun hS ho4 x k τ ((s : ℂ) * Complex.I) =
      inner ℂ (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
        (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ)
          (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) := by
  have e : ∀ χ : ℝ, stripF (datum_sumCurves hS ho4) x k (-(Complex.I * (χ : ℂ))) =
      jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-χ)
        (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0) := by
    intro χ
    unfold stripF
    rw [Complex.neg_im, Complex.neg_re, Complex.I_mul_im, Complex.I_mul_re, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, neg_zero]
  unfold gFun
  rw [thetaC_conj_mul_I hs, thetaC_mul_I hs, rhoC_mul_I hs, e]

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.differentiableAt_gFun
#print axioms Aperanton.OffDiagBoostCurves.norm_gFun_le
#print axioms Aperanton.OffDiagBoostCurves.gFun_ofReal
#print axioms Aperanton.OffDiagBoostCurves.gFun_mul_I
