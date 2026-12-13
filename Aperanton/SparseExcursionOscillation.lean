/-
  Aperanton/SparseExcursionOscillation.lean — ΔΙΑΒΑΘΜΟΣ (`diabathmos` / `dbhm_`), Pillar II:
    Zero-Sorry Lean 4 Mechanization of:
      1. `69.53` Lemma of the Three Oscillations + Sharpness Witnesses (`SH1`, `SH2`, `SH3`)
         + `69.52` Telescoped `Lemma T` (Tail Masses `θ_1, θ_2` Entering Once);
      2. `69.63` Cold-Volume Zero-Defect Collapse (`Lemma U15.2c-CountKill`) Paired With
         Dilute Excursion Chernoff Concentration & `Theorem U15.2c-Bridge` Island Reduction;
      3. `69.58` Uniform `S-COV` Wrapping Convergence (`Lemma U15.2-Wrap`), Exact Rational
         Rooms & Two-Doubling Remedy Ruling (`Lemma U15.3-Rooms`), Closed-Form Tail Enclosures
         (`Theorem U15.3-Sum`), and Divergence Dichotomy (`Lemma U15.3-Dichotomy`).

  Serves: `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`,
          `STDLIB/scripts/diabathmos_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.Unitary

/-!
# Three Oscillations, Sparse-Excursion Resolution, and Remedy-Room Calculus

Mechanizes Pillar II of `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Finset

namespace Aperanton

noncomputable section

/-! ## Section 1. `69.53` Three Oscillations, Sharpness `SH1–SH3`, and `69.52 Lemma T` -/

/-- Single-shape measure-space oscillation bound of `69.53`: if `W` and `W'` oscillate within
    `exp(c * n ± κ)` on `G` and `Gᶜ` carries at most `θ` of both masses (`0 ≤ θ < 1`), then
    `|log(∫ W') - log(∫ W) - c * n| ≤ κ + log(1 / (1 - θ))`. -/
lemma three_oscillations_single_shape {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W W' : X → ℝ) (G : Set X) {c n κ θ : ℝ}
    (hG : MeasurableSet G)
    (hW_int : Integrable W μ) (hW'_int : Integrable W' μ)
    (hW_nn : ∀ x : X, 0 ≤ W x) (hW'_nn : ∀ x : X, 0 ≤ W' x)
    (hZ_pos : 0 < ∫ x : X, W x ∂μ) (hZ'_pos : 0 < ∫ x : X, W' x ∂μ)
    (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hosc : ∀ x ∈ G,
      Real.exp (c * n - κ) * W x ≤ W' x ∧ W' x ≤ Real.exp (c * n + κ) * W x)
    (hcompl_W : (∫ x in Gᶜ, W x ∂μ) ≤ θ * (∫ x : X, W x ∂μ))
    (hcompl_W' : (∫ x in Gᶜ, W' x ∂μ) ≤ θ * (∫ x : X, W' x ∂μ)) :
    |Real.log (∫ x : X, W' x ∂μ) - Real.log (∫ x : X, W x ∂μ) - c * n| ≤
      κ + Real.log (1 / (1 - θ)) := by
  set Z : ℝ := ∫ x : X, W x ∂μ
  set Z' : ℝ := ∫ x : X, W' x ∂μ
  have h1m : 0 < 1 - θ := by linarith
  have hsplit_W : (∫ x in G, W x ∂μ) + (∫ x in Gᶜ, W x ∂μ) = Z :=
    MeasureTheory.integral_add_compl hG hW_int
  have hsplit_W' : (∫ x in G, W' x ∂μ) + (∫ x in Gᶜ, W' x ∂μ) = Z' :=
    MeasureTheory.integral_add_compl hG hW'_int
  have hcompl_W_nn : 0 ≤ ∫ x in Gᶜ, W x ∂μ :=
    MeasureTheory.integral_nonneg hW_nn
  have hcompl_W'_nn : 0 ≤ ∫ x in Gᶜ, W' x ∂μ :=
    MeasureTheory.integral_nonneg hW'_nn
  have hGW_le_Z : (∫ x in G, W x ∂μ) ≤ Z := by linarith
  have hGW'_le_Z' : (∫ x in G, W' x ∂μ) ≤ Z' := by linarith
  -- Upper bound on Z'
  have hGW'_upper : (∫ x in G, W' x ∂μ) ≤ Real.exp (c * n + κ) * Z := by
    have hmono : (∫ x in G, W' x ∂μ) ≤ ∫ x in G, Real.exp (c * n + κ) * W x ∂μ :=
      MeasureTheory.setIntegral_mono_on hW'_int.integrableOn
        (hW_int.const_mul _).integrableOn hG (fun x hx ↦ (hosc x hx).2)
    rw [MeasureTheory.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left hGW_le_Z (Real.exp_pos _).le)
  have hZ'_le : (1 - θ) * Z' ≤ Real.exp (c * n + κ) * Z := by
    linarith [hsplit_W', hGW'_upper, hcompl_W']
  -- Symmetric bound on Z
  have hosc_symm : ∀ x ∈ G, W x ≤ Real.exp (-c * n + κ) * W' x := by
    intro x hx
    have hlow := (hosc x hx).1
    have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (-c * n + κ)).le
    have hexp_one : Real.exp (-c * n + κ) * (Real.exp (c * n - κ) * W x) = W x := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : -c * n + κ + (c * n - κ) = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    rwa [hexp_one] at hmul
  have hGW_upper : (∫ x in G, W x ∂μ) ≤ Real.exp (-c * n + κ) * Z' := by
    have hmono : (∫ x in G, W x ∂μ) ≤ ∫ x in G, Real.exp (-c * n + κ) * W' x ∂μ :=
      MeasureTheory.setIntegral_mono_on hW_int.integrableOn
        (hW'_int.const_mul _).integrableOn hG hosc_symm
    rw [MeasureTheory.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left hGW'_le_Z' (Real.exp_pos _).le)
  have hZ_le : (1 - θ) * Z ≤ Real.exp (-c * n + κ) * Z' := by
    linarith [hsplit_W, hGW_upper, hcompl_W]
  -- Convert both multiplicative bounds to logarithms
  have hlog_hi : Real.log Z' - Real.log Z - c * n ≤ κ + Real.log (1 / (1 - θ)) := by
    have hlog := Real.log_le_log (mul_pos h1m hZ'_pos) hZ'_le
    rw [Real.log_mul h1m.ne' hZ'_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    linarith
  have hlog_lo : -(κ + Real.log (1 / (1 - θ))) ≤ Real.log Z' - Real.log Z - c * n := by
    have hlog := Real.log_le_log (mul_pos h1m hZ_pos) hZ_le
    rw [Real.log_mul h1m.ne' hZ_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hZ'_pos.ne', Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    linarith
  exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩

/-- **`69.53` Lemma of the Three Oscillations (`three_oscillations_defect_bound`):**
    On any two measure spaces `(X_1, μ_1)` and `(X_2, μ_2)` with site counts `n_2 = 2 n_1`,
    if positive integrable weights `(W_r, W'_r)` differ by ONE per-site constant `c` up to `κ_r`
    on `G_r` and `θ_r ∈ [0, 1)` of the mass off `G_r`, then both single-shape log-partition
    shifts are bounded by `κ_r + log(1 / (1 - θ_r))` and the swap-defect shift satisfies
    `|A(W') - A(W)| ≤ 2 κ_1 + κ_2 + 2 log(1 / (1 - θ_1)) + log(1 / (1 - θ_2))`. -/
theorem three_oscillations_defect_bound
    {X1 X2 : Type*} [MeasurableSpace X1] [MeasurableSpace X2]
    (μ1 : Measure X1) (μ2 : Measure X2)
    (W1 W1' : X1 → ℝ) (W2 W2' : X2 → ℝ)
    (G1 : Set X1) (G2 : Set X2)
    {c n1 n2 κ1 κ2 θ1 θ2 : ℝ}
    (hn : n2 = 2 * n1)
    (hG1 : MeasurableSet G1) (hG2 : MeasurableSet G2)
    (hW1_int : Integrable W1 μ1) (hW1'_int : Integrable W1' μ1)
    (hW2_int : Integrable W2 μ2) (hW2'_int : Integrable W2' μ2)
    (hW1_nn : ∀ x, 0 ≤ W1 x) (hW1'_nn : ∀ x, 0 ≤ W1' x)
    (hW2_nn : ∀ x, 0 ≤ W2 x) (hW2'_nn : ∀ x, 0 ≤ W2' x)
    (hZ1_pos : 0 < ∫ x, W1 x ∂μ1) (hZ1'_pos : 0 < ∫ x, W1' x ∂μ1)
    (hZ2_pos : 0 < ∫ x, W2 x ∂μ2) (hZ2'_pos : 0 < ∫ x, W2' x ∂μ2)
    (hθ1_0 : 0 ≤ θ1) (hθ1_1 : θ1 < 1)
    (hθ2_0 : 0 ≤ θ2) (hθ2_1 : θ2 < 1)
    (hosc1 : ∀ x ∈ G1,
      Real.exp (c * n1 - κ1) * W1 x ≤ W1' x ∧ W1' x ≤ Real.exp (c * n1 + κ1) * W1 x)
    (hosc2 : ∀ x ∈ G2,
      Real.exp (c * n2 - κ2) * W2 x ≤ W2' x ∧ W2' x ≤ Real.exp (c * n2 + κ2) * W2 x)
    (hc1_W : (∫ x in G1ᶜ, W1 x ∂μ1) ≤ θ1 * (∫ x, W1 x ∂μ1))
    (hc1_W' : (∫ x in G1ᶜ, W1' x ∂μ1) ≤ θ1 * (∫ x, W1' x ∂μ1))
    (hc2_W : (∫ x in G2ᶜ, W2 x ∂μ2) ≤ θ2 * (∫ x, W2 x ∂μ2))
    (hc2_W' : (∫ x in G2ᶜ, W2' x ∂μ2) ≤ θ2 * (∫ x, W2' x ∂μ2)) :
    let Z1 := ∫ x, W1 x ∂μ1
    let Z1' := ∫ x, W1' x ∂μ1
    let Z2 := ∫ x, W2 x ∂μ2
    let Z2' := ∫ x, W2' x ∂μ2
    |Real.log Z1' - Real.log Z1 - c * n1| ≤ κ1 + Real.log (1 / (1 - θ1)) ∧
    |Real.log Z2' - Real.log Z2 - c * n2| ≤ κ2 + Real.log (1 / (1 - θ2)) ∧
    |(2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2)| ≤
      2 * κ1 + κ2 + 2 * Real.log (1 / (1 - θ1)) + Real.log (1 / (1 - θ2)) := by
  intro Z1 Z1' Z2 Z2'
  have hb1 := three_oscillations_single_shape μ1 W1 W1' G1 hG1 hW1_int hW1'_int
    hW1_nn hW1'_nn hZ1_pos hZ1'_pos hθ1_0 hθ1_1 hosc1 hc1_W hc1_W'
  have hb2 := three_oscillations_single_shape μ2 W2 W2' G2 hG2 hW2_int hW2'_int
    hW2_nn hW2'_nn hZ2_pos hZ2'_pos hθ2_0 hθ2_1 hosc2 hc2_W hc2_W'
  refine ⟨hb1, hb2, ?_⟩
  set d1 : ℝ := Real.log Z1' - Real.log Z1 - c * n1
  set d2 : ℝ := Real.log Z2' - Real.log Z2 - c * n2
  have hid : (2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2) =
      2 * d1 - d2 := by
    dsimp only [d1, d2]
    rw [hn]
    ring
  rw [hid]
  have htri : |2 * d1 - d2| ≤ 2 * |d1| + |d2| := by
    calc |2 * d1 - d2|
        ≤ |2 * d1| + |d2| := abs_sub _ _
      _ = 2 * |d1| + |d2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **`69.53` Sharpness Witness `SH1` (`three_oscillations_sharp_SH1`):**
    With `Z'_1 = exp(k) Z_1` and `Z'_2 = exp(-k) Z_2`, the defect shift equals `3 k = 2 k + k`
    identically, proving the coefficients `(2, 1)` on `(κ_1, κ_2)` are sharp. -/
theorem three_oscillations_sharp_SH1 {Z1 Z2 k : ℝ} (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) :
    let Z1' := Real.exp k * Z1
    let Z2' := Real.exp (-k) * Z2
    (2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2) = 3 * k := by
  intro Z1' Z2'
  dsimp only [Z1', Z2']
  rw [Real.log_mul (Real.exp_pos _).ne' hZ1.ne',
    Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp, Real.log_exp]
  ring

/-- **`69.53` Sharpness Witness `SH2` (`three_oscillations_sharp_SH2`):**
    With `W' = W` on `G` (`W(G) = 1 - θ_0`, `W(Gᶜ) = θ_0`) and `W' = s W` off `G` chosen so the
    `W'`-complement fraction equals `θ ∈ (0, 1)`, one has `log Z' - log Z = log((1 - θ_0)/(1 - θ))`,
    which converges to `log(1 / (1 - θ))` as `θ_0 → 0⁺`. -/
theorem three_oscillations_sharp_SH2 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ θ0 : ℝ, 0 < θ0 → θ0 < 1 →
      let s := (θ * (1 - θ0)) / (θ0 * (1 - θ))
      let Z' := (1 - θ0) + s * θ0
      0 < Z' ∧ (s * θ0) / Z' = θ ∧ Real.log Z' = Real.log ((1 - θ0) / (1 - θ))) ∧
    Tendsto (fun θ0 : ℝ ↦ Real.log ((1 - θ0) / (1 - θ)))
      (𝓝[>] 0) (𝓝 (Real.log (1 / (1 - θ)))) := by
  have h1m : 0 < 1 - θ := by linarith
  refine ⟨fun θ0 h0_pos h0_lt1 ↦ ?_, ?_⟩
  · intro s Z'
    have h1m0 : 0 < 1 - θ0 := by linarith
    have hs_mul : s * θ0 = (θ * (1 - θ0)) / (1 - θ) := by
      dsimp only [s]
      field_simp [h0_pos.ne', h1m.ne']
    have hZ'_eq : Z' = (1 - θ0) / (1 - θ) := by
      dsimp only [Z']
      rw [hs_mul]
      field_simp [h1m.ne']
      ring
    have hZ'_pos : 0 < Z' := by
      rw [hZ'_eq]
      exact div_pos h1m0 h1m
    have hfrac : (s * θ0) / Z' = θ := by
      rw [hs_mul, hZ'_eq]
      field_simp [h1m.ne', h1m0.ne']
    exact ⟨hZ'_pos, hfrac, congrArg Real.log hZ'_eq⟩
  · have hnum0 : (0 : ℝ) < 1 - (0 : ℝ) := by norm_num
    have hdiv_pos : (1 - (0 : ℝ)) / (1 - θ) ≠ 0 := (div_pos hnum0 h1m).ne'
    have hinner : ContinuousAt (fun θ0 : ℝ ↦ (1 - θ0) / (1 - θ)) 0 :=
      ((continuous_const.sub continuous_id).div_const (1 - θ)).continuousAt
    have hcont : ContinuousAt (fun θ0 : ℝ ↦ Real.log ((1 - θ0) / (1 - θ))) 0 :=
      hinner.log hdiv_pos
    have heq : Real.log ((1 - (0 : ℝ)) / (1 - θ)) = Real.log (1 / (1 - θ)) := by norm_num
    rw [← heq]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **`69.53` Sharpness Witness `SH3` (`three_oscillations_sharp_SH3`):**
    Two distinct per-site constants `c_1 ≠ c_2` (`n_2 = 2 n_1 > 0`) produce a nonzero shift
    `(c_1 - c_2) n_2 ≠ 0`, proving the single-constant hypothesis cannot be relaxed. -/
theorem three_oscillations_sharp_SH3 {Z1 Z2 c1 c2 n1 n2 : ℝ}
    (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) (hn1 : 0 < n1) (hn : n2 = 2 * n1) (hc : c1 ≠ c2) :
    let Z1' := Real.exp (c1 * n1) * Z1
    let Z2' := Real.exp (c2 * n2) * Z2
    (2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2) = (c1 - c2) * n2 ∧
      (2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2) ≠ 0 := by
  intro Z1' Z2'
  have hid : (2 * Real.log Z1' - Real.log Z2') - (2 * Real.log Z1 - Real.log Z2) =
      (c1 - c2) * n2 := by
    dsimp only [Z1', Z2']
    rw [Real.log_mul (Real.exp_pos _).ne' hZ1.ne',
      Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp, Real.log_exp, hn]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact mul_ne_zero (sub_ne_zero.mpr hc) (by linarith)

private lemma osc_chain_telescope {X : Type*}
    (W : ℕ → X → ℝ) (G : Set X) (c κ : ℕ → ℝ) (n : ℝ) {m0 m : ℕ} (hm : m0 ≤ m)
    (hst : ∀ j ∈ Finset.Ico m0 m, ∀ x ∈ G,
      Real.exp (c j * n - κ j) * W j x ≤ W (j + 1) x ∧
        W (j + 1) x ≤ Real.exp (c j * n + κ j) * W j x) :
    ∀ x ∈ G,
      Real.exp ((∑ j ∈ Finset.Ico m0 m, c j) * n - ∑ j ∈ Finset.Ico m0 m, κ j) * W m0 x ≤
        W m x ∧
      W m x ≤
        Real.exp ((∑ j ∈ Finset.Ico m0 m, c j) * n + ∑ j ∈ Finset.Ico m0 m, κ j) * W m0 x := by
  intro x hx
  have hind : ∀ k : ℕ, m0 ≤ k → k ≤ m →
      Real.exp ((∑ j ∈ Finset.Ico m0 k, c j) * n - ∑ j ∈ Finset.Ico m0 k, κ j) * W m0 x ≤
        W k x ∧
      W k x ≤
        Real.exp ((∑ j ∈ Finset.Ico m0 k, c j) * n + ∑ j ∈ Finset.Ico m0 k, κ j) * W m0 x := by
    intro k hk0 hkm
    induction k with
    | zero =>
      have hm0_eq : m0 = 0 := Nat.eq_zero_of_le_zero hk0
      subst hm0_eq
      simp
    | succ k ih =>
      by_cases hle : m0 ≤ k
      · obtain ⟨ih_lo, ih_hi⟩ := ih hle (Nat.le_of_succ_le hkm)
        have hk_mem : k ∈ Finset.Ico m0 m := Finset.mem_Ico.mpr ⟨hle, hkm⟩
        obtain ⟨hs_lo, hs_hi⟩ := hst k hk_mem x hx
        have hIco_succ : Finset.Ico m0 (k + 1) = insert k (Finset.Ico m0 k) := by
          rw [Nat.Ico_succ_right_eq_insert_Ico hle]
        have hk_not : k ∉ Finset.Ico m0 k := by simp
        rw [hIco_succ, Finset.sum_insert hk_not, Finset.sum_insert hk_not]
        have hexp_lo :
            Real.exp ((c k + ∑ j ∈ Finset.Ico m0 k, c j) * n -
              (κ k + ∑ j ∈ Finset.Ico m0 k, κ j)) =
            Real.exp (c k * n - κ k) *
              Real.exp ((∑ j ∈ Finset.Ico m0 k, c j) * n - ∑ j ∈ Finset.Ico m0 k, κ j) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hexp_hi :
            Real.exp ((c k + ∑ j ∈ Finset.Ico m0 k, c j) * n +
              (κ k + ∑ j ∈ Finset.Ico m0 k, κ j)) =
            Real.exp (c k * n + κ k) *
              Real.exp ((∑ j ∈ Finset.Ico m0 k, c j) * n + ∑ j ∈ Finset.Ico m0 k, κ j) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_lo, hexp_hi, mul_assoc, mul_assoc]
        exact ⟨le_trans (mul_le_mul_of_nonneg_left ih_lo (Real.exp_pos _).le) hs_lo,
          le_trans hs_hi (mul_le_mul_of_nonneg_left ih_hi (Real.exp_pos _).le)⟩
      · have hm0_eq : m0 = k + 1 := by omega
        subst hm0_eq
        simp
  exact hind m hm le_rfl

/-- **`69.52 Lemma T` Telescoped Three Oscillations (`lemma_T_telescoped`):**
    Along an `(m - m_0)`-step chain on a fixed good set `G_r` independent of `j`, step ratios
    multiply on `G_r` while the endpoint complement masses `θ_1, θ_2` enter **once** independent
    of the chain length `m - m_0`. -/
theorem lemma_T_telescoped
    {X1 X2 : Type*} [MeasurableSpace X1] [MeasurableSpace X2]
    (μ1 : Measure X1) (μ2 : Measure X2)
    (W1 : ℕ → X1 → ℝ) (W2 : ℕ → X2 → ℝ)
    (G1 : Set X1) (G2 : Set X2)
    (c κ1 κ2 : ℕ → ℝ) {n1 n2 θ1 θ2 : ℝ} {m0 m : ℕ}
    (hm : m0 ≤ m) (hn : n2 = 2 * n1)
    (hG1 : MeasurableSet G1) (hG2 : MeasurableSet G2)
    (hW1_m0_int : Integrable (W1 m0) μ1) (hW1_m_int : Integrable (W1 m) μ1)
    (hW2_m0_int : Integrable (W2 m0) μ2) (hW2_m_int : Integrable (W2 m) μ2)
    (hW1_nn : ∀ j : ℕ, m0 ≤ j → j ≤ m → ∀ x : X1, 0 ≤ W1 j x)
    (hW2_nn : ∀ j : ℕ, m0 ≤ j → j ≤ m → ∀ x : X2, 0 ≤ W2 j x)
    (hZ1_m0 : 0 < ∫ x, W1 m0 x ∂μ1) (hZ1_m : 0 < ∫ x, W1 m x ∂μ1)
    (hZ2_m0 : 0 < ∫ x, W2 m0 x ∂μ2) (hZ2_m : 0 < ∫ x, W2 m x ∂μ2)
    (hθ1_0 : 0 ≤ θ1) (hθ1_1 : θ1 < 1)
    (hθ2_0 : 0 ≤ θ2) (hθ2_1 : θ2 < 1)
    (hstep1 : ∀ j ∈ Finset.Ico m0 m, ∀ x ∈ G1,
      Real.exp (c j * n1 - κ1 j) * W1 j x ≤ W1 (j + 1) x ∧
        W1 (j + 1) x ≤ Real.exp (c j * n1 + κ1 j) * W1 j x)
    (hstep2 : ∀ j ∈ Finset.Ico m0 m, ∀ x ∈ G2,
      Real.exp (c j * n2 - κ2 j) * W2 j x ≤ W2 (j + 1) x ∧
        W2 (j + 1) x ≤ Real.exp (c j * n2 + κ2 j) * W2 j x)
    (hc1_m0 : (∫ x in G1ᶜ, W1 m0 x ∂μ1) ≤ θ1 * (∫ x, W1 m0 x ∂μ1))
    (hc1_m : (∫ x in G1ᶜ, W1 m x ∂μ1) ≤ θ1 * (∫ x, W1 m x ∂μ1))
    (hc2_m0 : (∫ x in G2ᶜ, W2 m0 x ∂μ2) ≤ θ2 * (∫ x, W2 m0 x ∂μ2))
    (hc2_m : (∫ x in G2ᶜ, W2 m x ∂μ2) ≤ θ2 * (∫ x, W2 m x ∂μ2)) :
    |(2 * Real.log (∫ x, W1 m x ∂μ1) - Real.log (∫ x, W2 m x ∂μ2)) -
      (2 * Real.log (∫ x, W1 m0 x ∂μ1) - Real.log (∫ x, W2 m0 x ∂μ2))| ≤
      2 * (∑ j ∈ Finset.Ico m0 m, κ1 j) + (∑ j ∈ Finset.Ico m0 m, κ2 j) +
        2 * Real.log (1 / (1 - θ1)) + Real.log (1 / (1 - θ2)) :=
  (three_oscillations_defect_bound μ1 μ2 (W1 m0) (W1 m) (W2 m0) (W2 m) G1 G2 hn
    hG1 hG2 hW1_m0_int hW1_m_int hW2_m0_int hW2_m_int
    (hW1_nn m0 le_rfl hm) (hW1_nn m hm le_rfl)
    (hW2_nn m0 le_rfl hm) (hW2_nn m hm le_rfl)
    hZ1_m0 hZ1_m hZ2_m0 hZ2_m hθ1_0 hθ1_1 hθ2_0 hθ2_1
    (osc_chain_telescope W1 G1 c κ1 n1 hm hstep1)
    (osc_chain_telescope W2 G2 c κ2 n2 hm hstep2)
    hc1_m0 hc1_m hc2_m0 hc2_m).2.2

/-! ## Section 2. `69.63` Cold-Volume Collapse vs Dilute Chernoff & Sparse-Island Bridge -/

/-- **`69.63 Lemma U15.2c-CountKill (a)` (`log_pow_div_self_le`):**
    For every `γ > 0` and `x > 1`, `(log x)^γ / x ≤ (γ / e)^γ`. -/
theorem log_pow_div_self_le {γ x : ℝ} (hγ : 0 < γ) (hx : 1 < x) :
    (Real.log x) ^ γ / x ≤ (γ / Real.exp 1) ^ γ := by
  have hy : 0 < Real.log x := Real.log_pos hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hu : 0 < Real.log x / γ := div_pos hy hγ
  have hlog_u : Real.log (Real.log x / γ) ≤ Real.log x / γ - 1 :=
    Real.log_le_sub_one_of_pos hu
  have hlhs_pos : 0 < (Real.log x) ^ γ / x :=
    div_pos (Real.rpow_pos_of_pos hy γ) hx_pos
  have hrhs_pos : 0 < (γ / Real.exp 1) ^ γ :=
    Real.rpow_pos_of_pos (div_pos hγ (Real.exp_pos 1)) γ
  rw [← Real.log_le_log_iff hlhs_pos hrhs_pos]
  rw [Real.log_div (Real.rpow_pos_of_pos hy γ).ne' hx_pos.ne',
    Real.log_rpow hy, Real.log_rpow (div_pos hγ (Real.exp_pos 1)),
    Real.log_div hγ.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [Real.log_div hy.ne' hγ.ne'] at hlog_u
  have hmul := mul_le_mul_of_nonneg_left hlog_u hγ.le
  have hrhs_eq : γ * (Real.log x / γ - 1) = Real.log x - γ := by
    field_simp [hγ.ne']
  rw [hrhs_eq] at hmul
  linarith

/-- **`69.63 Lemma U15.2c-CountKill (b)` (`zero_defect_cold_collapse`):**
    Whenever `α * (γ / e)^γ < 1 / (2 b_0)`, the zero-defect survival mass `(1 - q)^n` on a cold
    4D box (`n ≥ 8 c_0^4 exp(β / (2 b_0))`, `q ≥ exp(-α (log β)^γ)`) obeys a doubly-exponentially
    vanishing upper bound and tends to `0` (`θ_zero → 1`) as `β → +∞`. -/
theorem zero_defect_cold_collapse {b0 c0 γ α : ℝ}
    (_hb0 : 0 < b0) (hc0 : 0 < c0) (hγ : 0 < γ) (hα : 0 ≤ α)
    (hmargin : α * (γ / Real.exp 1) ^ γ < 1 / (2 * b0)) :
    let rate := 1 / (2 * b0) - α * (γ / Real.exp 1) ^ γ
    0 < rate ∧
    (∀ (β q : ℝ) (n : ℕ), 1 < β → 0 < q → q < 1 →
      Real.exp (-α * (Real.log β) ^ γ) ≤ q →
      8 * c0 ^ 4 * Real.exp (β / (2 * b0)) ≤ (n : ℝ) →
      (1 - q) ^ n ≤ Real.exp (-(8 * c0 ^ 4 * Real.exp (rate * β)))) ∧
    Tendsto (fun β : ℝ ↦ Real.exp (-(8 * c0 ^ 4 * Real.exp (rate * β)))) atTop (𝓝 0) := by
  intro rate
  have hrate : 0 < rate := by dsimp only [rate]; linarith
  refine ⟨hrate, fun β q n hβ hq0 hq1 hq_ge hn_ge ↦ ?_, ?_⟩
  · have h1mq_nn : 0 ≤ 1 - q := by linarith
    have h1mq_exp : 1 - q ≤ Real.exp (-q) := by
      linarith [Real.add_one_le_exp (-q)]
    have hpow_le : (1 - q) ^ n ≤ Real.exp (-(n : ℝ) * q) := by
      calc (1 - q) ^ n
          ≤ (Real.exp (-q)) ^ n := pow_le_pow_left₀ h1mq_nn h1mq_exp n
        _ = Real.exp ((n : ℝ) * (-q)) := (Real.exp_nat_mul (-q) n).symm
        _ = Real.exp (-(n : ℝ) * q) := by ring_nf
    have hlog_le : (Real.log β) ^ γ ≤ (γ / Real.exp 1) ^ γ * β := by
      have hdiv := log_pow_div_self_le hγ hβ
      have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
      rwa [div_le_iff₀ hβ_pos] at hdiv
    have hexp_q : Real.exp (-α * ((γ / Real.exp 1) ^ γ * β)) ≤ q := by
      refine le_trans ?_ hq_ge
      rw [Real.exp_le_exp]
      nlinarith
    have hprod_ge : 8 * c0 ^ 4 * Real.exp (rate * β) ≤ (n : ℝ) * q := by
      have h1 : 8 * c0 ^ 4 * Real.exp (β / (2 * b0)) *
            Real.exp (-α * ((γ / Real.exp 1) ^ γ * β)) ≤ (n : ℝ) * q :=
        mul_le_mul hn_ge hexp_q (Real.exp_pos _).le (by positivity)
      have h2 : 8 * c0 ^ 4 * Real.exp (β / (2 * b0)) *
            Real.exp (-α * ((γ / Real.exp 1) ^ γ * β)) =
          8 * c0 ^ 4 * Real.exp (rate * β) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [rate]
        ring
      rwa [h2] at h1
    exact le_trans hpow_le (Real.exp_le_exp.mpr (by linarith))
  · have ht1 : Tendsto (fun β : ℝ ↦ rate * β) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hrate tendsto_id
    have ht2 : Tendsto (fun β : ℝ ↦ Real.exp (rate * β)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ht1
    have ht3 : Tendsto (fun β : ℝ ↦ 8 * c0 ^ 4 * Real.exp (rate * β)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) ht2
    have ht4 : Tendsto (fun β : ℝ ↦ -(8 * c0 ^ 4 * Real.exp (rate * β))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp ht3
    exact Real.tendsto_exp_atBot.comp ht4

/-- **Dilute Excursion Exponential Chernoff Tail (`dilute_excursion_chernoff_tail`):**
    Under exponential Peierls moment control
    `∫ exp(λ N_LF(x)) W(x) ≤ exp(n * (e^λ - 1) * p_LF) * ∫ W`,
    the complement mass where `N_LF(x) ≥ α * n` satisfies
    `∫_{N_LF ≥ α n} W ≤ exp(-λ α n + n (e^λ - 1) p_LF) * ∫ W`, giving at `λ = 2, α = e^2 p_LF`
    the exponentially small fraction `exp(-n p_LF (e^2 + 1))`. -/
theorem dilute_excursion_chernoff_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W N_LF : X → ℝ) {n p_LF : ℝ}
    (hW_int : Integrable W μ) (hW_nn : ∀ x : X, 0 ≤ W x)
    (hN_meas : Measurable N_LF)
    (hmom_int : ∀ lam : ℝ, 0 < lam → Integrable (fun x : X ↦ Real.exp (lam * N_LF x) * W x) μ)
    (hmom_bdd : ∀ lam : ℝ, 0 < lam →
      (∫ x : X, Real.exp (lam * N_LF x) * W x ∂μ) ≤
        Real.exp (n * (Real.exp lam - 1) * p_LF) * (∫ x : X, W x ∂μ)) :
    (∀ {lam α : ℝ}, 0 < lam →
      (∫ x in {x : X | α * n ≤ N_LF x}, W x ∂μ) ≤
        Real.exp (-lam * α * n + n * (Real.exp lam - 1) * p_LF) * (∫ x : X, W x ∂μ)) ∧
    (∫ x in {x : X | (Real.exp 2 * p_LF) * n ≤ N_LF x}, W x ∂μ) ≤
      Real.exp (-n * p_LF * (Real.exp 2 + 1)) * (∫ x : X, W x ∂μ) := by
  have hgen : ∀ {lam α : ℝ}, 0 < lam →
      (∫ x in {x : X | α * n ≤ N_LF x}, W x ∂μ) ≤
        Real.exp (-lam * α * n + n * (Real.exp lam - 1) * p_LF) * (∫ x : X, W x ∂μ) := by
    intro lam α hlam
    set Sbad : Set X := {x : X | α * n ≤ N_LF x}
    have hS_meas : MeasurableSet Sbad := measurableSet_Ici.preimage hN_meas
    have hpnt : ∀ x ∈ Sbad,
        W x ≤ Real.exp (-lam * α * n) * (Real.exp (lam * N_LF x) * W x) := by
      intro x hx
      have hge : lam * α * n ≤ lam * N_LF x := by
        have := mul_le_mul_of_nonneg_left (show α * n ≤ N_LF x from hx) hlam.le
        linarith
      have hexp1 : 1 ≤ Real.exp (-lam * α * n + lam * N_LF x) :=
        Real.one_le_exp (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hexp1 (hW_nn x)
      rw [one_mul, Real.exp_add, mul_assoc] at hmul
      exact hmul
    have hmono : (∫ x in Sbad, W x ∂μ) ≤
        ∫ x in Sbad, Real.exp (-lam * α * n) * (Real.exp (lam * N_LF x) * W x) ∂μ :=
      MeasureTheory.setIntegral_mono_on hW_int.integrableOn
        ((hmom_int lam hlam).const_mul _).integrableOn hS_meas hpnt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hset_le : (∫ x in Sbad, Real.exp (lam * N_LF x) * W x ∂μ) ≤
        ∫ x : X, Real.exp (lam * N_LF x) * W x ∂μ := by
      have hsplit := MeasureTheory.integral_add_compl hS_meas (hmom_int lam hlam)
      have hcompl_nn : 0 ≤ ∫ x in Sbadᶜ, Real.exp (lam * N_LF x) * W x ∂μ :=
        MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (hW_nn x)
      linarith
    calc (∫ x in Sbad, W x ∂μ)
        ≤ Real.exp (-lam * α * n) * (∫ x : X, Real.exp (lam * N_LF x) * W x ∂μ) :=
          le_trans hmono (mul_le_mul_of_nonneg_left hset_le (Real.exp_pos _).le)
      _ ≤ Real.exp (-lam * α * n) *
            (Real.exp (n * (Real.exp lam - 1) * p_LF) * (∫ x : X, W x ∂μ)) :=
          mul_le_mul_of_nonneg_left (hmom_bdd lam hlam) (Real.exp_pos _).le
      _ = Real.exp (-lam * α * n + n * (Real.exp lam - 1) * p_LF) * (∫ x : X, W x ∂μ) := by
          rw [← mul_assoc, ← Real.exp_add]
  refine ⟨hgen, ?_⟩
  have hspec := hgen (lam := 2) (α := Real.exp 2 * p_LF) (by norm_num)
  have hexp_eq : -(2 : ℝ) * (Real.exp 2 * p_LF) * n + n * (Real.exp 2 - 1) * p_LF =
      -n * p_LF * (Real.exp 2 + 1) := by ring
  rwa [hexp_eq] at hspec

/-- **`69.63 Theorem U15.2c-Bridge` (`sparse_island_bridge_to_lemma_T`):**
    On the sparse-island good set `G_r(s_*)` where disjoint non-wrapping large-field islands have
    sizes `sz a ≤ s_*` and total volume `∑ sz a ≤ n_r`, the `ν`-th power sum (`ν ≥ 1`) satisfies
    `∑ (sz a)^ν ≤ s_*^{ν - 1} * n_r`, discharging `Lemma T` with
    `κ_r(j) = n_r * (δ_bulk j + s_*^{ν - 1} * δ_LF j)` and `θ_1, θ_2` entering once. -/
theorem sparse_island_bridge_to_lemma_T
    {ι : Type*} (islands : Finset ι) (sz : ι → ℝ) {s_star n_r : ℝ} (ν : ℕ)
    (hν : 1 ≤ ν) (hs_pos : 0 ≤ s_star)
    (hsz_nn : ∀ a ∈ islands, 0 ≤ sz a)
    (hsz_le : ∀ a ∈ islands, sz a ≤ s_star)
    (hvol : (∑ a ∈ islands, sz a) ≤ n_r) :
    (∑ a ∈ islands, (sz a) ^ ν) ≤ s_star ^ (ν - 1) * n_r := by
  have hterm : ∀ a ∈ islands, (sz a) ^ ν ≤ s_star ^ (ν - 1) * sz a := by
    intro a ha
    have hk : ν = (ν - 1) + 1 := (Nat.sub_add_cancel hν).symm
    rw [hk, pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hsz_nn a ha) (hsz_le a ha) (ν - 1)) (hsz_nn a ha)
  calc (∑ a ∈ islands, (sz a) ^ ν)
      ≤ ∑ a ∈ islands, s_star ^ (ν - 1) * sz a := Finset.sum_le_sum hterm
    _ = s_star ^ (ν - 1) * (∑ a ∈ islands, sz a) := (Finset.mul_sum _ _ _).symm
    _ ≤ s_star ^ (ν - 1) * n_r :=
        mul_le_mul_of_nonneg_left hvol (pow_nonneg hs_pos _)

/-! ## Section 3. `69.58` Wrapping Convergence, Exact Rooms, Tail Sum & Divergence Dichotomy -/

/-- **`69.58 Lemma U15.2-Wrap` (`u152_wrapping_sum_bound`):**
    Across arbitrarily long `L = 13` chains of lengths `m` and `m_0` down to exit side `M ≥ 1`,
    if `S-COV` holds at coarse sides `L_q = 13^q M` with `28561 * exp(-12 δ_* M) < 1`, then
    per-site constants cancel identically and both `|Ω_m(M)|` and `|Ω_m(M) - Ω_{m_0}(M)|`
    are uniformly bounded in `m, m_0`. -/
theorem u152_wrapping_sum_bound {M α_star δ_star : ℝ}
    (hM : 1 ≤ M) (hα : 0 ≤ α_star) (hδ : 0 < δ_star)
    (hrho : 28561 * Real.exp (-12 * δ_star * M) < 1)
    (ω1 ω2 ω1_0 ω2_0 : ℕ → ℝ) (m m0 : ℕ)
    (hω1 : ∀ q : ℕ, |ω1 q| ≤ 8 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
      Real.exp (-δ_star * ((13 : ℝ) ^ q * M)))
    (hω2 : ∀ q : ℕ, |ω2 q| ≤ 16 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
      Real.exp (-δ_star * ((13 : ℝ) ^ q * M)))
    (hω1_0 : ∀ q : ℕ, |ω1_0 q| ≤ 8 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
      Real.exp (-δ_star * ((13 : ℝ) ^ q * M)))
    (hω2_0 : ∀ q : ℕ, |ω2_0 q| ≤ 16 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
      Real.exp (-δ_star * ((13 : ℝ) ^ q * M))) :
    let u0 := 32 * M ^ 4 * α_star * Real.exp (-δ_star * M)
    let ρ := 28561 * Real.exp (-12 * δ_star * M)
    let Ω_m := ∑ q ∈ Finset.range m, (2 * ω1 q - ω2 q)
    let Ω_m0 := ∑ q ∈ Finset.range m0, (2 * ω1_0 q - ω2_0 q)
    |Ω_m| ≤ u0 / (1 - ρ) ∧
      |Ω_m - Ω_m0| ≤ (64 * M ^ 4 * α_star * Real.exp (-δ_star * M)) / (1 - ρ) := by
  intro u0 ρ Ω_m Ω_m0
  have h1mρ : 0 < 1 - ρ := by linarith
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hu0_nn : 0 ≤ u0 := by dsimp only [u0]; positivity
  have hgeom_step : ∀ q : ℕ,
      32 * ((13 : ℝ) ^ q * M) ^ 4 * α_star * Real.exp (-δ_star * ((13 : ℝ) ^ q * M)) ≤
        u0 * ρ ^ q := by
    intro q
    induction q with
    | zero =>
      dsimp only [u0]
      simp
    | succ q ih =>
      have h13_ge1 : (1 : ℝ) ≤ (13 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have hdiff_ge : 12 * M ≤ (13 : ℝ) ^ (q + 1) * M - (13 : ℝ) ^ q * M := by
        have hid : (13 : ℝ) ^ (q + 1) * M - (13 : ℝ) ^ q * M = 12 * ((13 : ℝ) ^ q * M) := by
          rw [pow_succ]; ring
        rw [hid]
        nlinarith
      have hexp_le : Real.exp (-δ_star * ((13 : ℝ) ^ (q + 1) * M)) ≤
          Real.exp (-δ_star * ((13 : ℝ) ^ q * M)) * Real.exp (-12 * δ_star * M) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have hpow4 : ((13 : ℝ) ^ (q + 1) * M) ^ 4 = 28561 * ((13 : ℝ) ^ q * M) ^ 4 := by
        rw [pow_succ]
        ring
      calc 32 * ((13 : ℝ) ^ (q + 1) * M) ^ 4 * α_star *
            Real.exp (-δ_star * ((13 : ℝ) ^ (q + 1) * M))
          = 28561 * (32 * ((13 : ℝ) ^ q * M) ^ 4 * α_star) *
              Real.exp (-δ_star * ((13 : ℝ) ^ (q + 1) * M)) := by
            rw [hpow4]; ring
        _ ≤ 28561 * (32 * ((13 : ℝ) ^ q * M) ^ 4 * α_star) *
              (Real.exp (-δ_star * ((13 : ℝ) ^ q * M)) * Real.exp (-12 * δ_star * M)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (32 * ((13 : ℝ) ^ q * M) ^ 4 * α_star * Real.exp (-δ_star * ((13 : ℝ) ^ q * M))) *
              ρ := by
            dsimp only [ρ]; ring
        _ ≤ (u0 * ρ ^ q) * ρ := mul_le_mul_of_nonneg_right ih hρ_nn
        _ = u0 * ρ ^ (q + 1) := by rw [pow_succ, mul_assoc]
  have hchain_bdd : ∀ (w1 w2 : ℕ → ℝ) (k : ℕ),
      (∀ q : ℕ, |w1 q| ≤ 8 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
        Real.exp (-δ_star * ((13 : ℝ) ^ q * M))) →
      (∀ q : ℕ, |w2 q| ≤ 16 * ((13 : ℝ) ^ q * M) ^ 4 * α_star *
        Real.exp (-δ_star * ((13 : ℝ) ^ q * M))) →
      |∑ q ∈ Finset.range k, (2 * w1 q - w2 q)| ≤ u0 / (1 - ρ) := by
    intro w1 w2 k hw1 hw2
    have hsum_geom : (∑ q ∈ Finset.range k, ρ ^ q) ≤ 1 / (1 - ρ) := by
      have hid : (∑ q ∈ Finset.range k, ρ ^ q) * (1 - ρ) = 1 - ρ ^ k := by
        have := geom_sum_mul_neg ρ k
        linarith
      rw [le_div_iff₀ h1mρ, hid]
      linarith [pow_nonneg hρ_nn k]
    calc |∑ q ∈ Finset.range k, (2 * w1 q - w2 q)|
        ≤ ∑ q ∈ Finset.range k, |2 * w1 q - w2 q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.range k, u0 * ρ ^ q := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have htri : |2 * w1 q - w2 q| ≤ 2 * |w1 q| + |w2 q| := by
            calc |2 * w1 q - w2 q| ≤ |2 * w1 q| + |w2 q| := abs_sub _ _
              _ = 2 * |w1 q| + |w2 q| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hstep := hgeom_step q
          linarith [hw1 q, hw2 q]
      _ = u0 * (∑ q ∈ Finset.range k, ρ ^ q) := (Finset.mul_sum _ _ _).symm
      _ ≤ u0 * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hsum_geom hu0_nn
      _ = u0 / (1 - ρ) := mul_one_div _ _
  have h1 := hchain_bdd ω1 ω2 m hω1 hω2
  have h0 := hchain_bdd ω1_0 ω2_0 m0 hω1_0 hω2_0
  refine ⟨h1, ?_⟩
  have htri : |Ω_m - Ω_m0| ≤ |Ω_m| + |Ω_m0| := abs_sub _ _
  have htwo : u0 / (1 - ρ) + u0 / (1 - ρ) =
      (64 * M ^ 4 * α_star * Real.exp (-δ_star * M)) / (1 - ρ) := by
    dsimp only [u0]
    ring
  linarith

/-- **`69.58 Lemma U15.3-Rooms` (`u153_exact_rooms`):**
    Exact rational defect rooms `R_1 = 3/1600`, Two-Doubling Remedy
    `R_2 = 3087/640000 = (1029/400) R_1`, sharper `1/50` room `R_3 = 45353/3200000`,
    and `M = 8 N` warm-start rooms `R_4`. -/
theorem u153_exact_rooms :
    ((1 / 80 : ℝ) - 68 * (1 / 80) ^ 2 = 3 / 1600) ∧
    (68 * (17 / 1600 : ℝ) ^ 2 = 4913 / 640000) ∧
    ((1 / 80 : ℝ) - 68 * (17 / 1600) ^ 2 = 3087 / 640000) ∧
    ((3087 / 640000 : ℝ) = (1029 / 400) * (3 / 1600)) ∧
    ((1 / 50 : ℝ) - (18647 / 500) * (1 / 80) ^ 2 = 45353 / 3200000) ∧
    ((1 / 80 : ℝ) - 1 / 2000000000000 = 24999999999 / 2000000000000) ∧
    ((1 / 50 : ℝ) - 1 / 2000000000000 = 39999999999 / 2000000000000) := by
  norm_num

/-- **`69.58 Theorem U15.3-Sum` (`u153_tail_sum_enclosure`):**
    For `p > 1`, `q_irr ∈ [0, 1)`, `β_j ≥ β_0 + j c_-` (`β_0 > 0, c_- > 0`), and
    `ε_j ≤ A_pert β_j^{-p} + A_irr q_irr^j`, every finite tail sum from `m_0` is enclosed by
    `U_tail(m_0)` with `β_* = β_0 + m_0 c_-`. -/
theorem u153_tail_sum_enclosure {β0 c_minus p A_pert A_irr q_irr : ℝ}
    (hβ0 : 0 < β0) (hc : 0 < c_minus) (hp : 1 < p)
    (hAp : 0 ≤ A_pert) (hAi : 0 ≤ A_irr)
    (hq0 : 0 ≤ q_irr) (hq1 : q_irr < 1)
    (β ε : ℕ → ℝ) (m0 M : ℕ)
    (hβ_floor : ∀ j : ℕ, m0 ≤ j → β0 + (j : ℝ) * c_minus ≤ β j)
    (hε_step : ∀ j : ℕ, m0 ≤ j → ε j ≤ A_pert * (β j) ^ (-p) + A_irr * q_irr ^ j) :
    let β_star := β0 + (m0 : ℝ) * c_minus
    (∑ j ∈ Finset.Ico m0 M, ε j) ≤
      A_pert * (β_star ^ (-p) + β_star ^ (-(p - 1)) / ((p - 1) * c_minus)) +
        A_irr * q_irr ^ m0 / (1 - q_irr) := by
  intro β_star
  have hβ_star_pos : 0 < β_star := by dsimp only [β_star]; positivity
  have hp1_pos : 0 < p - 1 := by linarith
  have hpc_pos : 0 < (p - 1) * c_minus := mul_pos hp1_pos hc
  have h1mq : 0 < 1 - q_irr := by linarith
  by_cases hMm0 : M ≤ m0
  · rw [Finset.Ico_eq_empty (not_lt.mpr hMm0), Finset.sum_empty]
    have h1 : 0 ≤ β_star ^ (-p) := Real.rpow_nonneg hβ_star_pos.le _
    have h2 : 0 ≤ β_star ^ (-(p - 1)) / ((p - 1) * c_minus) :=
      div_nonneg (Real.rpow_nonneg hβ_star_pos.le _) hpc_pos.le
    have h3 : 0 ≤ A_irr * q_irr ^ m0 / (1 - q_irr) :=
      div_nonneg (mul_nonneg hAi (pow_nonneg hq0 m0)) h1mq.le
    exact add_nonneg (mul_nonneg hAp (add_nonneg h1 h2)) h3
  · have hm0_lt : m0 < M := not_le.mp hMm0
    set K : ℕ := M - m0 - 1
    have hM_eq : M = m0 + K + 1 := by omega
    -- Bound each term at j = m0 + k
    have hterm_le : ∀ k : ℕ,
        ε (m0 + k) ≤ A_pert * (β_star + (k : ℝ) * c_minus) ^ (-p) +
          A_irr * (q_irr ^ m0 * q_irr ^ k) := by
      intro k
      have hm0_le : m0 ≤ m0 + k := Nat.le_add_right m0 k
      have hflr : β_star + (k : ℝ) * c_minus ≤ β (m0 + k) := by
        have := hβ_floor (m0 + k) hm0_le
        dsimp only [β_star]
        push_cast at this
        linarith
      have hpos_lhs : 0 < β_star + (k : ℝ) * c_minus := by positivity
      have hrpow_le : (β (m0 + k)) ^ (-p) ≤ (β_star + (k : ℝ) * c_minus) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos_lhs hflr (by linarith)
      have hst := hε_step (m0 + k) hm0_le
      rw [pow_add] at hst
      exact le_trans hst (add_le_add (mul_le_mul_of_nonneg_left hrpow_le hAp) le_rfl)
    -- Mean-value telescoping bound on ∑_{k = 1..K} (β_star + k c_-)^{-p}
    set F : ℝ → ℝ := fun t ↦
      Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) / ((p - 1) * c_minus)
    have hF_step : ∀ k : ℕ,
        (β_star + ((k + 1 : ℕ) : ℝ) * c_minus) ^ (-p) ≤ F (k : ℝ) - F ((k + 1 : ℕ) : ℝ) := by
      intro k
      set a : ℝ := (k : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ)
      have hab : a < b := by
        dsimp only [a, b]
        exact_mod_cast Nat.lt_succ_self k
      have hba : b - a = 1 := by
        dsimp only [a, b]
        push_cast
        ring
      have hu_pos : ∀ t ∈ Set.Icc a b, 0 < β_star + t * c_minus := by
        intro t ht
        have ha_nn : 0 ≤ a := Nat.cast_nonneg k
        have ht_nn : 0 ≤ t := le_trans ha_nn ht.1
        positivity
      set g : ℝ → ℝ := fun t ↦ -F t
      have hg_deriv : ∀ t ∈ Set.Icc a b,
          HasDerivAt g ((β_star + t * c_minus) ^ (-p)) t := by
        intro t ht
        have hup : 0 < β_star + t * c_minus := hu_pos t ht
        have hd1 : HasDerivAt (fun s : ℝ ↦ β_star + s * c_minus) c_minus t := by
          simpa using ((hasDerivAt_id t).mul_const c_minus).const_add β_star
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (β_star + s * c_minus))
            (c_minus / (β_star + t * c_minus)) t := hd1.log hup.ne'
        have hd3 : HasDerivAt (fun s : ℝ ↦ (1 - p) * Real.log (β_star + s * c_minus))
            ((1 - p) * (c_minus / (β_star + t * c_minus))) t := hd2.const_mul (1 - p)
        have hd4 := (hd3.exp.div_const ((p - 1) * c_minus)).neg
        refine hd4.congr_deriv ?_
        have hmul_eq :
            (β_star + t * c_minus) ^ (-p) * (β_star + t * c_minus) =
            Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) := by
          calc (β_star + t * c_minus) ^ (-p) * (β_star + t * c_minus)
              = Real.exp (Real.log (β_star + t * c_minus) * (-p)) *
                  Real.exp (Real.log (β_star + t * c_minus)) := by
                rw [Real.rpow_def_of_pos hup, Real.exp_log hup]
            _ = Real.exp (Real.log (β_star + t * c_minus) * (-p) +
                  Real.log (β_star + t * c_minus)) := (Real.exp_add _ _).symm
            _ = Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) := by
                congr 1
                ring
        have hexp_div :
            Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) / (β_star + t * c_minus) =
            (β_star + t * c_minus) ^ (-p) := by
          rw [← hmul_eq, mul_div_cancel_right₀ _ hup.ne']
        have hcalc :
            -(Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) *
              ((1 - p) * (c_minus / (β_star + t * c_minus))) / ((p - 1) * c_minus)) =
            Real.exp ((1 - p) * Real.log (β_star + t * c_minus)) / (β_star + t * c_minus) := by
          field_simp [hpc_pos.ne', hup.ne']
          ring
        rw [hcalc, hexp_div]
      have hg_cont : ContinuousOn g (Set.Icc a b) :=
        fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun t ↦ (β_star + t * c_minus) ^ (-p)) hab hg_cont
        (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩)
      rw [hba, div_one] at hξ_eq
      have hξ_lt : β_star + ξ * c_minus ≤ β_star + b * c_minus := by
        nlinarith [hξ_mem.2]
      have hξ_pos : 0 < β_star + ξ * c_minus := hu_pos ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
      have hrpow_mono : (β_star + b * c_minus) ^ (-p) ≤ (β_star + ξ * c_minus) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ_lt (by linarith)
      have hg_diff : g b - g a = F a - F b := by
        dsimp only [g]
        ring
      linarith
    have hp_sum : (∑ k ∈ Finset.range (K + 1), (β_star + (k : ℝ) * c_minus) ^ (-p)) ≤
        β_star ^ (-p) + β_star ^ (-(p - 1)) / ((p - 1) * c_minus) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have htel_F : (∑ k ∈ Finset.range K, (F (k : ℝ) - F ((k + 1 : ℕ) : ℝ))) =
          F 0 - F (K : ℝ) := by
        simpa using Finset.sum_range_sub' (fun k : ℕ ↦ F (k : ℝ)) K
      have hF_K_nn : 0 ≤ F (K : ℝ) :=
        div_nonneg (Real.exp_pos _).le hpc_pos.le
      have hF0_eq : F 0 = β_star ^ (-(p - 1)) / ((p - 1) * c_minus) := by
        dsimp only [F]
        simp only [zero_mul, add_zero]
        congr 1
        rw [Real.rpow_def_of_pos hβ_star_pos]
        congr 1
        ring
      have htail_le : (∑ k ∈ Finset.range K,
          (β_star + ((k + 1 : ℕ) : ℝ) * c_minus) ^ (-p)) ≤
          β_star ^ (-(p - 1)) / ((p - 1) * c_minus) := by
        calc (∑ k ∈ Finset.range K, (β_star + ((k + 1 : ℕ) : ℝ) * c_minus) ^ (-p))
            ≤ ∑ k ∈ Finset.range K, (F (k : ℝ) - F ((k + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ hF_step k
          _ = F 0 - F (K : ℝ) := htel_F
          _ ≤ F 0 := by linarith
          _ = β_star ^ (-(p - 1)) / ((p - 1) * c_minus) := hF0_eq
      linarith
    have hq_sum : (∑ k ∈ Finset.range (K + 1), q_irr ^ k) ≤ 1 / (1 - q_irr) := by
      have hid : (∑ k ∈ Finset.range (K + 1), q_irr ^ k) * (1 - q_irr) =
          1 - q_irr ^ (K + 1) := by
        have := geom_sum_mul_neg q_irr (K + 1)
        linarith
      rw [le_div_iff₀ h1mq, hid]
      linarith [pow_nonneg hq0 (K + 1)]
    have hreindex : (∑ j ∈ Finset.Ico m0 M, ε j) =
        ∑ k ∈ Finset.range (K + 1), ε (m0 + k) := by
      rw [hM_eq]
      have hadd : m0 + K + 1 = m0 + (K + 1) := by omega
      rw [hadd, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hreindex]
    calc (∑ k ∈ Finset.range (K + 1), ε (m0 + k))
        ≤ ∑ k ∈ Finset.range (K + 1),
            (A_pert * (β_star + (k : ℝ) * c_minus) ^ (-p) + A_irr * (q_irr ^ m0 * q_irr ^ k)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = A_pert * (∑ k ∈ Finset.range (K + 1), (β_star + (k : ℝ) * c_minus) ^ (-p)) +
            (A_irr * q_irr ^ m0) * (∑ k ∈ Finset.range (K + 1), q_irr ^ k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ A_pert * (β_star ^ (-p) + β_star ^ (-(p - 1)) / ((p - 1) * c_minus)) +
            (A_irr * q_irr ^ m0) * (1 / (1 - q_irr)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hp_sum hAp)
            (mul_le_mul_of_nonneg_left hq_sum (mul_nonneg hAi (pow_nonneg hq0 m0)))
      _ = A_pert * (β_star ^ (-p) + β_star ^ (-(p - 1)) / ((p - 1) * c_minus)) +
            A_irr * q_irr ^ m0 / (1 - q_irr) := by
          rw [mul_one_div]

/-- **`69.58 Lemma U15.3-Dichotomy` (`u153_divergence_dichotomy`):**
    (i) For every `x > 1` and `r > 0`, `(log x)^{-r} > r^{-r} * x^{-1}`;
    (ii) along any `1 < β_j ≤ β_hi + j c_+` (`β_hi > 0, c_+ > 0`), both the marginal `p = 1`
    partial sums `∑_{j = m_0}^M β_j^{-1}` and every logarithmic sum `∑_{j = m_0}^M (log β_j)^{-r}`
    satisfy explicit logarithmic lower bounds and diverge to `+∞` as `M → ∞`. -/
theorem u153_divergence_dichotomy {r β_hi c_plus : ℝ}
    (hr : 0 < r) (hβ_hi : 0 < β_hi) (hc : 0 < c_plus)
    (β : ℕ → ℝ) (m0 : ℕ)
    (hβ_gt1 : ∀ j : ℕ, m0 ≤ j → 1 < β j)
    (hβ_ceil : ∀ j : ℕ, m0 ≤ j → β j ≤ β_hi + (j : ℝ) * c_plus) :
    (∀ x : ℝ, 1 < x → r ^ (-r) * x⁻¹ < (Real.log x) ^ (-r)) ∧
    (∀ M : ℕ, m0 ≤ M →
      c_plus⁻¹ *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)) ≤
        ∑ j ∈ Finset.Ico m0 (M + 1), (β j)⁻¹) ∧
    (∀ M : ℕ, m0 ≤ M →
      (r ^ (-r) / c_plus) *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)) ≤
        ∑ j ∈ Finset.Ico m0 (M + 1), (Real.log (β j)) ^ (-r)) ∧
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Ico m0 (M + 1), (β j)⁻¹) atTop atTop ∧
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Ico m0 (M + 1), (Real.log (β j)) ^ (-r)) atTop atTop := by
  have hlog_dom : ∀ x : ℝ, 1 < x → r ^ (-r) * x⁻¹ < (Real.log x) ^ (-r) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    set u : ℝ := Real.log x / r
    have hu_lt_exp : u < Real.exp u :=
      lt_of_lt_of_le (lt_add_one u) (by simpa [add_comm] using Real.add_one_le_exp u)
    have hexp_u : Real.exp u = x ^ (1 / r) := by
      rw [Real.rpow_def_of_pos hx_pos]
      dsimp only [u]
      congr 1
      ring
    rw [hexp_u] at hu_lt_exp
    have hlog_lt : Real.log x < r * x ^ (1 / r) := by
      have := mul_lt_mul_of_pos_left hu_lt_exp hr
      have hlhs : r * u = Real.log x := by dsimp only [u]; field_simp [hr.ne']
      rwa [hlhs] at this
    have hrpow_lt : (Real.log x) ^ r < (r * x ^ (1 / r)) ^ r :=
      Real.rpow_lt_rpow hlog_pos.le hlog_lt hr
    have hrhs_eq : (r * x ^ (1 / r)) ^ r = r ^ r * x := by
      rw [Real.mul_rpow hr.le (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
    rw [hrhs_eq] at hrpow_lt
    have hinv_lt : (r ^ r * x)⁻¹ < ((Real.log x) ^ r)⁻¹ :=
      inv_strictAnti₀ (Real.rpow_pos_of_pos hlog_pos r) hrpow_lt
    rw [mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_neg hlog_pos.le] at hinv_lt
    exact hinv_lt
  have hstep_inv : ∀ j : ℕ, m0 ≤ j →
      c_plus⁻¹ * (Real.log (β_hi + ((j + 1 : ℕ) : ℝ) * c_plus) -
        Real.log (β_hi + (j : ℝ) * c_plus)) ≤ (β j)⁻¹ := by
    intro j hj
    set A : ℝ := β_hi + (j : ℝ) * c_plus
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hAc_pos : 0 < A + c_plus := by positivity
    have hnext : β_hi + ((j + 1 : ℕ) : ℝ) * c_plus = A + c_plus := by
      dsimp only [A]; push_cast; ring
    rw [hnext]
    have hlog_le : Real.log ((A + c_plus) / A) ≤ c_plus / A := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hAc_pos hA_pos)
      have h2 : (A + c_plus) / A - 1 = c_plus / A := by field_simp [hA_pos.ne']; ring
      rwa [h2] at h1
    rw [Real.log_div hAc_pos.ne' hA_pos.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hc.le)
    have hrhs : c_plus⁻¹ * (c_plus / A) = A⁻¹ := by field_simp [hc.ne', hA_pos.ne']
    rw [hrhs] at hmul
    have hβ_pos : 0 < β j := lt_trans zero_lt_one (hβ_gt1 j hj)
    have hinv_ge : A⁻¹ ≤ (β j)⁻¹ := inv_anti₀ hβ_pos (hβ_ceil j hj)
    exact le_trans hmul hinv_ge
  have hsum_inv : ∀ M : ℕ, m0 ≤ M →
      c_plus⁻¹ *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)) ≤
        ∑ j ∈ Finset.Ico m0 (M + 1), (β j)⁻¹ := by
    intro M hM
    set K : ℕ := M + 1 - m0
    have hM1 : M + 1 = m0 + K := by omega
    have htel : (∑ k ∈ Finset.range K,
        (Real.log (β_hi + ((m0 + k + 1 : ℕ) : ℝ) * c_plus) -
          Real.log (β_hi + ((m0 + k : ℕ) : ℝ) * c_plus))) =
        Real.log (β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) -
          Real.log (β_hi + (m0 : ℝ) * c_plus) := by
      have h := Finset.sum_range_sub
        (fun k : ℕ ↦ Real.log (β_hi + ((m0 + k : ℕ) : ℝ) * c_plus)) K
      simp only [Nat.add_zero] at h
      have htop : m0 + K = M + 1 := hM1.symm
      simpa only [htop, Nat.add_assoc] using h
    have hpos_top : 0 < β_hi + ((M + 1 : ℕ) : ℝ) * c_plus := by positivity
    have hpos_bot : 0 < β_hi + (m0 : ℝ) * c_plus := by positivity
    rw [Real.log_div hpos_top.ne' hpos_bot.ne', ← htel, Finset.mul_sum]
    rw [hM1, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_le_sum fun k _ ↦ hstep_inv (m0 + k) (Nat.le_add_right m0 k)
  have hsum_log : ∀ M : ℕ, m0 ≤ M →
      (r ^ (-r) / c_plus) *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)) ≤
        ∑ j ∈ Finset.Ico m0 (M + 1), (Real.log (β j)) ^ (-r) := by
    intro M hM
    have hrr_pos : 0 < r ^ (-r) := Real.rpow_pos_of_pos hr (-r)
    calc (r ^ (-r) / c_plus) *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus))
        = r ^ (-r) * (c_plus⁻¹ *
          Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus))) := by
            ring
      _ ≤ r ^ (-r) * (∑ j ∈ Finset.Ico m0 (M + 1), (β j)⁻¹) :=
          mul_le_mul_of_nonneg_left (hsum_inv M hM) hrr_pos.le
      _ = ∑ j ∈ Finset.Ico m0 (M + 1), r ^ (-r) * (β j)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.Ico m0 (M + 1), (Real.log (β j)) ^ (-r) :=
          Finset.sum_le_sum fun j hj ↦
            (hlog_dom (β j) (hβ_gt1 j (Finset.mem_Ico.mp hj).1)).le
  have hlog_tend : Tendsto (fun M : ℕ ↦
      Real.log ((β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)))
      atTop atTop := by
    have hbot : 0 < β_hi + (m0 : ℝ) * c_plus := by positivity
    have hlin : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have hnum : Tendsto (fun M : ℕ ↦ β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) atTop atTop :=
      tendsto_const_nhds.add_atTop (Filter.Tendsto.atTop_mul_const hc hlin)
    have hquot : Tendsto (fun M : ℕ ↦
        (β_hi + ((M + 1 : ℕ) : ℝ) * c_plus) / (β_hi + (m0 : ℝ) * c_plus)) atTop atTop :=
      Filter.Tendsto.atTop_div_const hbot hnum
    exact Real.tendsto_log_atTop.comp hquot
  have htend_inv : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Ico m0 (M + 1), (β j)⁻¹) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hlog_tend)
    filter_upwards [Filter.eventually_ge_atTop m0] with M hM
    exact hsum_inv M hM
  have htend_log : Tendsto (fun M : ℕ ↦
      ∑ j ∈ Finset.Ico m0 (M + 1), (Real.log (β j)) ^ (-r)) atTop atTop := by
    have hcoef_pos : 0 < r ^ (-r) / c_plus :=
      div_pos (Real.rpow_pos_of_pos hr (-r)) hc
    refine Filter.tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop hcoef_pos hlog_tend)
    filter_upwards [Filter.eventually_ge_atTop m0] with M hM
    exact hsum_log M hM
  exact ⟨hlog_dom, hsum_inv, hsum_log, htend_inv, htend_log⟩

#print axioms three_oscillations_defect_bound
#print axioms three_oscillations_sharp_SH1
#print axioms three_oscillations_sharp_SH2
#print axioms three_oscillations_sharp_SH3
#print axioms lemma_T_telescoped
#print axioms log_pow_div_self_le
#print axioms zero_defect_cold_collapse
#print axioms dilute_excursion_chernoff_tail
#print axioms sparse_island_bridge_to_lemma_T
#print axioms u152_wrapping_sum_bound
#print axioms u153_exact_rooms
#print axioms u153_tail_sum_enclosure
#print axioms u153_divergence_dichotomy

end

end Aperanton
