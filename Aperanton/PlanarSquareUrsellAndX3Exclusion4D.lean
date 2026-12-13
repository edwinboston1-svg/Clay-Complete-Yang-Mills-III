/-
  Aperanton/PlanarSquareUrsellAndX3Exclusion4D.lean -- ΤΕΤΡΑΓΩΝΟΝ (`PlanarUrsellX3`):
    YM Record §5.2 (viii) (`X-3` / non-triviality `U_4 ≠ 0`) & Blueprint Step I.4 (Audit §5.1):
    1. `PU1`: Microscopic `48 = 16 + 32` single-loop Wick contraction budget (`16 * 1536 = 24576`
       adjacent perimeter cycle + `32 * 96 = 3072` diagonal-suppressed figure-eight cycles = `27648`,
       `27648 / 16 = 1728`), reconciling identically with `ymFreeUrsell4 d_L (squareConfig4D r)`
       and `shortDistanceSquareVertexRatio d_L = 3 / (4 d_L) > 0`;
    2. `PU2`: Antisymmetric 2-Form Proca GFF Positive-Spectral Monotonicity Obstruction
       (`procaRadialProfile u = exp(-u) * (1 + u + u^2 / 2)` antitone on `[0, ∞)`, forcing
       `procaSpectralRescaled μ` to be antitone on `(0, ∞)` and `(ln(1/r))^2 * ... → +∞` as `r → 0⁺`
       for EVERY nonzero positive Borel spectral measure `μ` on `[0, ∞)`, closing the antisymmetric
       2-form loophole that survives tetrahedral `Tr(Λ² A) = 0` cancellation);
    3. `PU3`: arithmetic on the `4 × 4` table QUOTED from Lüscher–Weisz (1985) (`det = -1 / 12 ≠ 0`,
       the unique solution `![5 / 3, -1 / 12, 0, 0]` of one linear system on it, and one entry
       `-1 / 12 ≠ 0`); no entry of the table is derived from the lattice action here;
    4. `PU4`: Dütsch–Rehren Continuous-Spectrum Diagonal `δ_ε(0)` Wick-Square Norm Divergence `→ +∞`
       and Aks (1965) 4D Inelastic Production Threshold `s_inel = 16 Δ^2 > 9 Δ^2 > 4 Δ^2` & Elastic
       Unitarity Obstruction (`‖S_el‖^2 < 1` whenever `P_inel > 0`).

  Serves: `DOCS/III-SUZUKI-PLANAR-URSELL-AND-X3-EXCLUSION-4D-PREREGISTRATION.md`
    (staked strictly FIRST at `01022dc071`, rows `PU1`–`PU4`).

  Honest Scope & Strict Clay Spec §105 / Slope §93.0 (4) / Law 51 Candor:
    Strictly unconditional `W = 0` theorems (zero conditional open-wall wrapper structures).
    `ColdCubeVarianceFloor4D.lean` (`4bbc24a5ee`) remains submitted for the readers' check of
    Slope §93.0 (4) and §94.1 (`(V)` is not marked proved until read there). Neither `(UNB)` nor
    the four-dimensional continuum Yang–Mills mass gap is claimed proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SuzukiEMTAndNonTrivial4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 400000

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ContinuumUrsell4NonVanishing4D

namespace Aperanton.PlanarSquareUrsellAndX3Exclusion4D

noncomputable section

/-! ## Section 1 (`PU1`, Audit §5.1): Microscopic `48 = 16 + 32` Planar-Square Wick Budget -/

/-- Adjacent perimeter 4-cycle `(12)(23)(34)(41)` Wick pairing count (`2^4 = 16` internal orientations, `PU1`). -/
def wickSquareAdjCount : ℕ := 16

/-- Crossed figure-eight 4-cycle `(12)(24)(43)(31)` & `(13)(32)(24)(41)` Wick pairing count (`2 * 16 = 32`, `PU1`). -/
def wickSquareCrossCount : ℕ := 32

/-- Adjacent perimeter 4-cycle numerator budget `16 * 1536 = 24576` (`PU1`). -/
def wickSquareAdjBudget : ℕ := 16 * 1536

/-- Diagonal-suppressed figure-eight 4-cycle numerator budget `32 * 96 = 3072` (`1536 / (√2)^8 = 96`, `PU1`). -/
def wickSquareCrossBudget : ℕ := 32 * 96

/-- Total 48-contraction single-loop planar-square Wick numerator `24576 + 3072 = 27648` (`PU1`). -/
def wickSquare48TotalBudget : ℕ := wickSquareAdjBudget + wickSquareCrossBudget

/-- **PU1 (`planar_square_48_wick_budget_reconciles_ymFreeUrsell4` — AUDIT §5.1 48-WICK BUDGET):**
    1. `wickSquareAdjCount + wickSquareCrossCount = 48` (`16` perimeter + `32` figure-eight contractions);
    2. `wickSquareAdjBudget = 24576`, `wickSquareCrossBudget = 3072`, `wickSquare48TotalBudget = 27648`,
       and `27648 / 16 = 1728`;
    3. For every Lie algebra dimension `0 < d_L` and side length `0 < r`,
       `((wickSquare48TotalBudget : ℝ) * d_L) / (16 * Real.pi ^ 8 * r ^ 16) = ymFreeUrsell4 d_L (squareConfig4D r)`
       and `((wickSquare48TotalBudget : ℝ) * d_L) / (192 * (d_L : ℝ)) ^ 2 = shortDistanceSquareVertexRatio d_L > 0`. -/
theorem planar_square_48_wick_budget_reconciles_ymFreeUrsell4
    {d_L : ℕ} (hd : 0 < d_L) {r : ℝ} (hr : 0 < r) :
    wickSquareAdjCount + wickSquareCrossCount = 48 ∧
    wickSquareAdjBudget = 24576 ∧
    wickSquareCrossBudget = 3072 ∧
    wickSquare48TotalBudget = 27648 ∧
    wickSquare48TotalBudget / 16 = 1728 ∧
    ((wickSquare48TotalBudget : ℝ) * (d_L : ℝ)) / (16 * Real.pi ^ 8 * r ^ 16) =
      ymFreeUrsell4 d_L (squareConfig4D r) ∧
    ((wickSquare48TotalBudget : ℝ) * (d_L : ℝ)) / (192 * (d_L : ℝ)) ^ 2 =
      shortDistanceSquareVertexRatio d_L ∧
    0 < shortDistanceSquareVertexRatio d_L := by
  have hdR_pos : (0 : ℝ) < (d_L : ℝ) := Nat.cast_pos.mpr hd
  have hdR : (d_L : ℝ) ≠ 0 := hdR_pos.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · let x := squareConfig4D r
    have hns01 : TraceAmplitude.normSq (x 0 - x 1) = r ^ 2 := by
      unfold TraceAmplitude.normSq
      rw [Fin.sum_univ_four]
      simp [x, squareConfig4D]
      ring
    have hS2 : ymFreeTwoPoint d_L (x 0 - x 1) = 48 * (d_L : ℝ) / (Real.pi ^ 4 * r ^ 8) := by
      rw [ymFreeTwoPoint_eq d_L (by rw [hns01]; exact pow_ne_zero 2 hr'), hns01]
      ring
    have hS2_ne : ymFreeTwoPoint d_L (x 0 - x 1) ≠ 0 := by
      rw [hS2]; positivity
    have hrat := (ym_square_holonomies_and_ratio hd hr one_ne_zero).2.1
    change ymFreeUrsell4 d_L x / (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L at hrat
    have hU4_eq : ymFreeUrsell4 d_L x =
        shortDistanceSquareVertexRatio d_L * (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hS2_ne)).mp hrat
    change ((wickSquare48TotalBudget : ℝ) * (d_L : ℝ)) / (16 * Real.pi ^ 8 * r ^ 16) = ymFreeUrsell4 d_L x
    rw [hU4_eq, hS2]
    unfold shortDistanceSquareVertexRatio wickSquare48TotalBudget wickSquareAdjBudget wickSquareCrossBudget
    push_cast
    field_simp [hdR, hr', hpi]
    ring
  · unfold shortDistanceSquareVertexRatio wickSquare48TotalBudget wickSquareAdjBudget wickSquareCrossBudget
    push_cast
    field_simp [hdR]
    ring
  · unfold shortDistanceSquareVertexRatio
    positivity

/-! ## Section 2 (`PU2`, Audit §5.1): Antisymmetric 2-Form Proca Positive-Spectral Monotonicity Obstruction -/

/-- Dimensionless radial Proca Laplace-Yukawa kernel `ψ(u) = exp(-u) * (1 + u + u^2 / 2)` (`PU2`). -/
def procaRadialProfile (u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + u + u ^ 2 / 2)

/-- Rescaled `r^4 G_{Proca}(r)` Källén–Lehmann spectral integral over `[0, ∞)` (`PU2`). -/
def procaSpectralRescaled (μ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ m in Ici (0 : ℝ), procaRadialProfile (m * r) ∂μ

lemma procaRadialProfile_pos_and_antitone :
    (∀ u : ℝ, 0 ≤ u → 0 < procaRadialProfile u) ∧
    AntitoneOn procaRadialProfile (Ici (0 : ℝ)) := by
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < procaRadialProfile u := fun u hu ↦ by
    unfold procaRadialProfile
    have h1 : 0 < 1 + u + u ^ 2 / 2 := by positivity
    exact mul_pos (Real.exp_pos (-u)) h1
  refine ⟨hpos, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hderiv : ∀ x : ℝ, HasDerivAt procaRadialProfile (-(Real.exp (-x) * (x ^ 2 / 2))) x := fun x ↦ by
      unfold procaRadialProfile
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).neg.exp
      have hp : HasDerivAt (fun y : ℝ ↦ 1 + y + y ^ 2 / 2) (1 + x) x := by
        have hp1 : HasDerivAt (fun y : ℝ ↦ 1 + y) (0 + 1) x :=
          (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
        have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          simpa using hsq.div_const 2
        convert hp1.add hp2 using 1
        ring
      convert he.mul hp using 1
      ring
    have hcont : ContinuousOn procaRadialProfile (Icc u₁ u₂) :=
      fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope procaRadialProfile
      (fun x ↦ -(Real.exp (-x) * (x ^ 2 / 2))) hlt hcont (fun x _ ↦ hderiv x)
    have hdu : 0 < u₂ - u₁ := sub_pos.mpr hlt
    rw [eq_div_iff hdu.ne'] at hc_eq
    have hneg : -(Real.exp (-c) * (c ^ 2 / 2)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (Real.exp_pos (-c)).le (by positivity))
    have hmul : procaRadialProfile u₂ - procaRadialProfile u₁ ≤ 0 := by
      rw [← hc_eq]
      exact mul_nonpos_of_nonpos_of_nonneg hneg hdu.le
    linarith

/-- **PU2 (`proca_2form_positive_spectral_refused_by_af_log` — AUDIT §5.1 PROCA 2-FORM OBSTRUCTION):**
    Even though an antisymmetric 2-form Proca GFF can match Yang–Mills's tetrahedral `Tr(Λ² A) = 0`
    identity, for ANY positive Borel spectral measure `μ` on `[0, ∞)` with integrable `procaRadialProfile (m * r)`
    for `r > 0` and nonzero spectral weight (`0 < procaSpectralRescaled μ 1`):
    1. `procaSpectralRescaled μ` is antitone on `(0, ∞)` (`0 < r₁ ≤ r₂ → F(r₂) ≤ F(r₁)`);
    2. `¬ Filter.Tendsto (procaSpectralRescaled μ) (𝓝[>] 0) (𝓝 0)`;
    3. For every `1 ≤ M` and every `c_AF : ℝ`, `(Real.log (1 / r))^2 * (2 * M * (procaSpectralRescaled μ r)^2) → +∞`
       as `r → 0⁺`, so `¬ Tendsto ... (𝓝[>] 0) (𝓝 c_AF)`! -/
theorem proca_2form_positive_spectral_refused_by_af_log
    (μ : Measure ℝ)
    (hint : ∀ r : ℝ, 0 < r → IntegrableOn (fun m : ℝ ↦ procaRadialProfile (m * r)) (Ici 0) μ)
    (hpos1 : 0 < procaSpectralRescaled μ 1)
    {M : ℕ} (hM : 1 ≤ M) (c_AF : ℝ) :
    (∀ ⦃r₁ r₂ : ℝ⦄, 0 < r₁ → r₁ ≤ r₂ → procaSpectralRescaled μ r₂ ≤ procaSpectralRescaled μ r₁) ∧
    ¬ Filter.Tendsto (procaSpectralRescaled μ) (𝓝[>] 0) (𝓝 0) ∧
    Filter.Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2 * (2 * (M : ℝ) * (procaSpectralRescaled μ r) ^ 2))
      (𝓝[>] 0) atTop ∧
    ¬ Filter.Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2 * (2 * (M : ℝ) * (procaSpectralRescaled μ r) ^ 2))
      (𝓝[>] 0) (𝓝 c_AF) := by
  have hanti_prof := procaRadialProfile_pos_and_antitone.2
  have hanti : ∀ ⦃r₁ r₂ : ℝ⦄, 0 < r₁ → r₁ ≤ r₂ →
      procaSpectralRescaled μ r₂ ≤ procaSpectralRescaled μ r₁ := by
    intro r₁ r₂ hr₁ hle
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
    unfold procaSpectralRescaled
    refine setIntegral_mono_on (hint r₂ hr₂) (hint r₁ hr₁) measurableSet_Ici fun m hm ↦ ?_
    have hm0 : 0 ≤ m := hm
    exact hanti_prof (mul_nonneg hm0 hr₁.le) (mul_nonneg hm0 hr₂.le)
      (mul_le_mul_of_nonneg_left hle hm0)
  have hev_ge : ∀ᶠ r : ℝ in 𝓝[>] 0, procaSpectralRescaled μ 1 ≤ procaSpectralRescaled μ r := by
    have hlt1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hlt1] with r hr0 hr1
    exact hanti hr0 (le_of_lt hr1)
  have hnot_zero : ¬ Filter.Tendsto (procaSpectralRescaled μ) (𝓝[>] 0) (𝓝 0) := by
    intro hlim0
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, procaSpectralRescaled μ r < procaSpectralRescaled μ 1 :=
      hlim0.eventually (Iio_mem_nhds hpos1)
    obtain ⟨r, hge, hlt'⟩ := (hev_ge.and hlt).exists
    linarith
  have hdiv : Filter.Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2 * (2 * (M : ℝ) * (procaSpectralRescaled μ r) ^ 2))
      (𝓝[>] 0) atTop := by
    let c0 : ℝ := 2 * (M : ℝ) * (procaSpectralRescaled μ 1) ^ 2
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
    have hlog2_top : Filter.Tendsto (fun r : ℝ ↦ c0 * (Real.log (1 / r)) ^ 2) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hc0_pos
        ((tendsto_pow_atTop two_ne_zero).comp TraceAmplitude.tendsto_log_one_div)
    refine tendsto_atTop_mono' _ ?_ hlog2_top
    filter_upwards [hev_ge] with r hge
    have hsq : (procaSpectralRescaled μ 1) ^ 2 ≤ (procaSpectralRescaled μ r) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hge 2
    have hlog_nn : 0 ≤ (Real.log (1 / r)) ^ 2 := sq_nonneg _
    dsimp [c0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hlog_nn]
  refine ⟨hanti, hnot_zero, hdiv, fun hlim_c ↦ ?_⟩
  have hcon := (hlim_c.eventually (Iio_mem_nhds (lt_add_one c_AF))).and
    (hdiv.eventually (Ioi_mem_atTop (c_AF + 1)))
  obtain ⟨r, hr1, hr2⟩ := hcon.exists
  linarith

/-! ## Section 3 (`PU3`, Audit §5.1): the Quoted Lüscher–Weisz Table, Its Determinant and the Unique Solution `(5/3, -1/12, 0, 0)` -/

/-- Lüscher–Weisz (1985) `4 × 4` continuum-matching loop matrix mapping loop couplings `(c_0, c_1, c_2, c_3)`
    (`1×1` plaquette, `1×2` rectangle, `2×2` parallelogram, `1×1×1` twisted 6-link) to
    `(coeff(F^2), coeff(a^2 𝒪_1), coeff(a^2 𝒪_2), coeff(a^2 𝒪_3))` (`PU3`). -/
def luscherWeiszLoopMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 8, 8, 16;
     -1 / 12, -5 / 3, -1 / 3, -1;
     0, 0, 1 / 4, 1;
     0, 0, 0, 1 / 3]

/-- Unique tree-level Symanzik `O(a^2)`-improved loop-weight vector `![5 / 3, -1 / 12, 0, 0]` (`PU3`). -/
def luscherWeiszCoeffVec : Fin 4 → ℝ :=
  ![5 / 3, -1 / 12, 0, 0]

/-- **PU3 (`luscherWeiszLoopMatrix_det_and_unique_solution`): ARITHMETIC ON A QUOTED TABLE.**
    1. `luscherWeiszLoopMatrix.det = -1 / 12 ≠ 0`;
    2. `luscherWeiszLoopMatrix.mulVec c = ![1, 0, 0, 0] ↔ c = luscherWeiszCoeffVec` (`![5 / 3, -1 / 12, 0, 0]`);
    3. `luscherWeiszLoopMatrix.mulVec ![1, 0, 0, 0] 1 = -1 / 12`.

    What it is not: a derivation of the table.  The sixteen entries of `luscherWeiszLoopMatrix` are
    QUOTED from Lüscher and Weisz (1985) as the tree-level coefficients of four loop classes; no entry
    is derived from the lattice action in this library, and no statement about the Wilson measure is
    made. -/
theorem luscherWeiszLoopMatrix_det_and_unique_solution :
    luscherWeiszLoopMatrix.det = -1 / 12 ∧
    luscherWeiszLoopMatrix.det ≠ 0 ∧
    (∀ c : Fin 4 → ℝ, luscherWeiszLoopMatrix.mulVec c = ![1, 0, 0, 0] ↔ c = luscherWeiszCoeffVec) ∧
    luscherWeiszLoopMatrix.mulVec ![1, 0, 0, 0] 1 = -1 / 12 := by
  have hdet : luscherWeiszLoopMatrix.det = -1 / 12 := by
    simp only [luscherWeiszLoopMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    norm_num [Fin.succAbove]
  refine ⟨hdet, by linarith, fun c ↦ ?_, ?_⟩
  · constructor
    · intro hmv
      have h0 := congr_fun hmv 0
      have h1 := congr_fun hmv 1
      have h2 := congr_fun hmv 2
      have h3 := congr_fun hmv 3
      norm_num [luscherWeiszLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
      have hc3 : c 3 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      have hc1 : c 1 = -1 / 12 := by linarith
      have hc0 : c 0 = 5 / 3 := by linarith
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    · rintro rfl
      ext i
      fin_cases i <;>
        norm_num [luscherWeiszLoopMatrix, luscherWeiszCoeffVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
  · norm_num [luscherWeiszLoopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ## Section 4 (`PU4`, Audit §5.1): Dütsch–Rehren Continuous-Spectrum Divergence & Aks `16 Δ^2` Threshold -/

/-- `ε`-regularized diagonal Wick-square continuous-spectrum norm `(1 / ε) * ∫ s in a..b, (w s)^2` (`PU4a`). -/
def dutschRehrenDiagNorm (w : ℝ → ℝ) (a b ε : ℝ) : ℝ :=
  (1 / ε) * ∫ s in a..b, (w s) ^ 2

/-- Aks (1965) 4D parity-conserving 4-particle inelastic production threshold `s_inel = (4 Δ)^2 = 16 Δ^2` (`PU4b`). -/
def aksInelasticThreshold (Δ : ℝ) : ℝ :=
  (4 * Δ) ^ 2

/-- **PU4 (`dutsch_rehren_continuous_norm_div_and_aks_threshold` — AUDIT §5.1 DÜTSCH–REHREN & AKS):**
    1. For any continuous spectral weight `w` on `[a, b]` (`a < b`) with `0 < w_min` and
       `∀ s ∈ Icc a b, w_min ≤ w s`, `((b - a) * w_min^2) / ε ≤ dutschRehrenDiagNorm w a b ε` for all
       `ε > 0`, hence `dutschRehrenDiagNorm w a b ε → +∞` as `ε → 0⁺`;
    2. For mass gap `0 < Δ`, `0 < 4 * Δ^2`, `4 * Δ^2 < 9 * Δ^2`, `9 * Δ^2 < aksInelasticThreshold Δ`,
       `aksInelasticThreshold Δ = 16 * Δ^2`, and whenever an inelastic production channel opens
       (`0 < P_inel`, `‖S_el‖^2 + P_inel ≤ 1`), purely elastic unitarity fails (`‖S_el‖^2 < 1` and `‖S_el‖ ≠ 1`). -/
theorem dutsch_rehren_continuous_norm_div_and_aks_threshold
    {a b w_min : ℝ} (hab : a < b) (hw_pos : 0 < w_min)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Icc a b))
    (hw_ge : ∀ s ∈ Icc a b, w_min ≤ w s)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (S_el : ℂ) {P_inel : ℝ} (hP : 0 < P_inel) (hunit : ‖S_el‖ ^ 2 + P_inel ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ((b - a) * w_min ^ 2) / ε ≤ dutschRehrenDiagNorm w a b ε) ∧
    Filter.Tendsto (dutschRehrenDiagNorm w a b) (𝓝[>] 0) atTop ∧
    (0 < 4 * Δ ^ 2 ∧ 4 * Δ ^ 2 < 9 * Δ ^ 2 ∧ 9 * Δ ^ 2 < aksInelasticThreshold Δ ∧
      aksInelasticThreshold Δ = 16 * Δ ^ 2) ∧
    (‖S_el‖ ^ 2 < 1 ∧ ‖S_el‖ ≠ 1) := by
  have hw2_cont : ContinuousOn (fun s : ℝ ↦ (w s) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact hw_cont.pow 2
  have hint_w2 : IntervalIntegrable (fun s : ℝ ↦ (w s) ^ 2) volume a b :=
    hw2_cont.intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ w_min ^ 2) volume a b :=
    intervalIntegrable_const
  have hint_ge : (b - a) * w_min ^ 2 ≤ ∫ s in a..b, (w s) ^ 2 := by
    have hmono : (∫ _s in a..b, w_min ^ 2) ≤ ∫ s in a..b, (w s) ^ 2 :=
      intervalIntegral.integral_mono_on hab.le hint_c hint_w2 fun s hs ↦
        pow_le_pow_left₀ hw_pos.le (hw_ge s hs) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hlow : ∀ ε : ℝ, 0 < ε → ((b - a) * w_min ^ 2) / ε ≤ dutschRehrenDiagNorm w a b ε := by
    intro ε hε
    unfold dutschRehrenDiagNorm
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hε.le)
  have hdiv : Filter.Tendsto (dutschRehrenDiagNorm w a b) (𝓝[>] 0) atTop := by
    have hc_pos : 0 < (b - a) * w_min ^ 2 := mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hw_pos)
    have hinv_top : Filter.Tendsto (fun ε : ℝ ↦ ((b - a) * w_min ^ 2) * ε⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero
    refine tendsto_atTop_mono' _ ?_ hinv_top
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← div_eq_mul_inv]
    exact hlow ε hε
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have haks : aksInelasticThreshold Δ = 16 * Δ ^ 2 := by
    unfold aksInelasticThreshold; ring
  have hlt1 : ‖S_el‖ ^ 2 < 1 := by linarith
  have hne1 : ‖S_el‖ ≠ 1 := by
    intro heq
    rw [heq] at hlt1
    norm_num at hlt1
  exact ⟨hlow, hdiv, ⟨by linarith, by linarith, by rw [haks]; linarith, haks⟩, ⟨hlt1, hne1⟩⟩

end

end Aperanton.PlanarSquareUrsellAndX3Exclusion4D

#print axioms Aperanton.PlanarSquareUrsellAndX3Exclusion4D.planar_square_48_wick_budget_reconciles_ymFreeUrsell4
#print axioms Aperanton.PlanarSquareUrsellAndX3Exclusion4D.procaRadialProfile_pos_and_antitone
#print axioms Aperanton.PlanarSquareUrsellAndX3Exclusion4D.proca_2form_positive_spectral_refused_by_af_log
#print axioms Aperanton.PlanarSquareUrsellAndX3Exclusion4D.luscherWeiszLoopMatrix_det_and_unique_solution
#print axioms Aperanton.PlanarSquareUrsellAndX3Exclusion4D.dutsch_rehren_continuous_norm_div_and_aks_threshold
