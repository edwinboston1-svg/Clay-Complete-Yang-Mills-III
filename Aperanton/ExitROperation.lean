/-
  Aperanton/ExitROperation.lean — ΔΙΑΒΑΘΜΟΣ (`diabathmos` / `dbhm_`), Pillar I:
    Zero-Sorry Lean 4 Mechanization of `69.52 Theorem EX (i)–(iii)` (Exit Pushforward,
    Multi-Step Normalization Chain, and Bałaban's `R`-Operation Integral Preservation),
    Compact-Group Product-Haar Fiber Exit Densities & Gauge-Conjugation Covariance
    (Composing `Aperanton.CompactHaarPeterWeyl`), Arbitrary-Factor `b ≥ 1` Blocking &
    Regular-Set Restricted Defect Identities, Two-Rung `R`-Operation Collar Quotient
    Contraction (`CMP 122 (0.3)/(0.6)`, Reducing `(H-ISLAND-LIP)`), and Whole-Group
    Compact Non-Abelian Decimation Contraction Across the `SU(2)` Antipode `θ = π`.

  Serves: `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`,
          `STDLIB/scripts/diabathmos_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CompactHaarPeterWeyl

/-!
# Exit Pushforward, Bałaban's `R`-Operation Collar Contraction, and Antipode Decimation

Mechanizes Pillar I of `DOCS/III-DIABATHMOS-THE-TWO-RUNG-CONTRACTION-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Finset

namespace Aperanton

noncomputable section

/-! ## Section 1. `69.52 Theorem EX (i)` & Product Compact-Group Haar Fiber Pushforward -/

/-- Exit pushforward density `W(v) = ∫ t(v, u) w(u) dμU` (`69.52 Theorem EX (i)`). -/
def exitPushforward {U_sp V_sp : Type*} [MeasurableSpace U_sp]
    (μU : Measure U_sp) (t : V_sp → U_sp → ℝ) (w : U_sp → ℝ) (v : V_sp) : ℝ :=
  ∫ u : U_sp, t v u * w u ∂μU

/-- **`69.52 Theorem EX (i)` (`theorem_EX_pushforward`):**
    If `t(v, u)` integrates to `1` over `v` for every `u` with `w u ≠ 0`, then the pushed-forward
    exit density `W(v) = ∫ t(v, u) w(u) dμU` satisfies `∫ W(v) dμV = ∫ w(u) dμU`. -/
theorem theorem_EX_pushforward {U_sp V_sp : Type*}
    [MeasurableSpace U_sp] [MeasurableSpace V_sp]
    (μU : Measure U_sp) (μV : Measure V_sp) [SFinite μU] [SFinite μV]
    (t : V_sp → U_sp → ℝ) (w : U_sp → ℝ)
    (htw : Integrable (fun p : V_sp × U_sp ↦ t p.1 p.2 * w p.2) (μV.prod μU))
    (ht_norm : ∀ u : U_sp, w u ≠ 0 → (∫ v : V_sp, t v u ∂μV) = 1) :
    (∫ v : V_sp, exitPushforward μU t w v ∂μV) = ∫ u : U_sp, w u ∂μU := by
  unfold exitPushforward
  rw [MeasureTheory.integral_integral_swap htw]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]
  by_cases hw0 : w u = 0
  · simp [hw0]
  · rw [ht_norm u hw0, one_mul]

section HaarExitFiber

variable (G_c G_int : Type*)
  [Group G_c] [TopologicalSpace G_c] [IsTopologicalGroup G_c]
  [CompactSpace G_c] [MeasurableSpace G_c] [BorelSpace G_c]
  [Group G_int] [TopologicalSpace G_int] [IsTopologicalGroup G_int]
  [CompactSpace G_int] [MeasurableSpace G_int] [BorelSpace G_int]

/-- Normalized Haar fiber exit density on `G_c` obtained by integrating out interior links `G_int`
    against `probHaar G_int` from `CompactHaarPeterWeyl`. -/
def haarExitDensity (w : G_c × G_int → ℝ) (u : G_c) : ℝ :=
  ∫ vint : G_int, w (u, vint) ∂(probHaar G_int)

/-- **Product Compact-Group Haar Pushforward Identity (`haar_exit_pushforward_integral`):**
    Integrating `haarExitDensity` against `probHaar G_c` equals the joint product-Haar integral
    over `G_c × G_int`. -/
theorem haar_exit_pushforward_integral (w : G_c × G_int → ℝ)
    (hw : Integrable w ((probHaar G_c).prod (probHaar G_int))) :
    (∫ u : G_c, haarExitDensity G_c G_int w u ∂(probHaar G_c)) =
      ∫ p : G_c × G_int, w p ∂((probHaar G_c).prod (probHaar G_int)) := by
  unfold haarExitDensity
  exact (MeasureTheory.integral_prod w hw).symm

omit [TopologicalSpace G_c] [IsTopologicalGroup G_c]
  [CompactSpace G_c] [MeasurableSpace G_c] [BorelSpace G_c] in
/-- **Gauge-Conjugation Covariance of `haarExitDensity` (`haar_exit_pushforward_conj`):**
    Composes `probHaar_conj` from `CompactHaarPeterWeyl`: if `w` is invariant under simultaneous
    conjugation `(h_c, h_int)` on coarse and interior links, then `haarExitDensity` is conjugation
    invariant under `h_c`. -/
theorem haar_exit_pushforward_conj (w : G_c × G_int → ℝ) (u h_c : G_c) (h_int : G_int)
    (hw_meas : AEStronglyMeasurable
      (fun vint : G_int ↦ w (h_c * u * h_c⁻¹, vint)) (probHaar G_int))
    (hw_conj : ∀ vint : G_int,
      w (h_c * u * h_c⁻¹, h_int * vint * h_int⁻¹) = w (u, vint)) :
    haarExitDensity G_c G_int w (h_c * u * h_c⁻¹) = haarExitDensity G_c G_int w u := by
  unfold haarExitDensity
  have hmap := probHaar_conj G_int h_int
  have hm : AEMeasurable (fun x : G_int ↦ h_int * x * h_int⁻¹) (probHaar G_int) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have h1 : (∫ vint : G_int, w (h_c * u * h_c⁻¹, vint) ∂(probHaar G_int)) =
      ∫ vint : G_int, w (h_c * u * h_c⁻¹, vint)
        ∂(Measure.map (fun x : G_int ↦ h_int * x * h_int⁻¹) (probHaar G_int)) := by
    rw [hmap]
  rw [h1]
  have hw_meas' : AEStronglyMeasurable (fun vint : G_int ↦ w (h_c * u * h_c⁻¹, vint))
      (Measure.map (fun x : G_int ↦ h_int * x * h_int⁻¹) (probHaar G_int)) := by
    rwa [hmap]
  rw [MeasureTheory.integral_map hm hw_meas']
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hw_conj)

end HaarExitFiber

/-! ## Section 2. `69.52 Theorem EX (ii)` Chain Identity & Arbitrary-`b` Blocking Defect -/

/-- **`69.52 Theorem EX (ii)` (`theorem_EX_chain`):**
    Along an `m`-step renormalization chain where each step rescales the partition integral
    by `I k = N k * I (k + 1)`, the bare partition function equals `(∏_{k < m} N_k) * I_m`. -/
theorem theorem_EX_chain (N I : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ k : ℕ, k < m → I k = N k * I (k + 1)) :
    I 0 = (∏ k ∈ Finset.range m, N k) * I m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    rw [hih, hstep m (Nat.lt_succ_self m), Finset.prod_range_succ, mul_assoc]

/-- **Arbitrary-Factor `b ≥ 1` Blocking Swap-Defect Cancellation (`blocking_defect_exact_cancel`):**
    Under `69.52` Box `U15.1`, when a blocking kernel of arbitrary integer factor `b ≥ 1`
    multiplies partition functions by `exp(c * n_r)` with `n_2 = 2 * n_1` (`|B_2| = 2 |B_1|`),
    the extensive constant `c` cancels identically out of `2 log Z_1 - log Z_2`. -/
theorem blocking_defect_exact_cancel {Z1 Z2 W1_int W2_int c n1 n2 : ℝ}
    (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) (hn : n2 = 2 * n1)
    (hW1 : W1_int = Real.exp (c * n1) * Z1)
    (hW2 : W2_int = Real.exp (c * n2) * Z2) :
    2 * Real.log W1_int - Real.log W2_int = 2 * Real.log Z1 - Real.log Z2 := by
  rw [hW1, hW2, Real.log_mul (Real.exp_pos _).ne' hZ1.ne',
    Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp, Real.log_exp, hn]
  ring

/-- **Regular-Set Restricted Kernel Blocking Identity (`blocking_defect_regular_restricted`):**
    When the blocking kernel is normalized only on regular configurations `Reg_r` carrying mass
    fraction `1 - θ_r` (`0 ≤ θ_r < 1`, `CMP 109 (0.13)` / `69.52 U15.1`), the bare swap defect
    equals the blocked defect plus `2 log(1 / (1 - θ_1)) - log(1 / (1 - θ_2))`. -/
theorem blocking_defect_regular_restricted {Z1 Z2 W1_int W2_int θ1 θ2 c n1 n2 : ℝ}
    (hZ1 : 0 < Z1) (hZ2 : 0 < Z2)
    (hθ1 : θ1 < 1) (hθ2 : θ2 < 1) (hn : n2 = 2 * n1)
    (hW1 : W1_int = Real.exp (c * n1) * ((1 - θ1) * Z1))
    (hW2 : W2_int = Real.exp (c * n2) * ((1 - θ2) * Z2)) :
    2 * Real.log Z1 - Real.log Z2 =
      (2 * Real.log W1_int - Real.log W2_int) +
        2 * Real.log (1 / (1 - θ1)) - Real.log (1 / (1 - θ2)) := by
  have h1m1 : 0 < 1 - θ1 := by linarith
  have h1m2 : 0 < 1 - θ2 := by linarith
  have hprod1 : 0 < (1 - θ1) * Z1 := mul_pos h1m1 hZ1
  have hprod2 : 0 < (1 - θ2) * Z2 := mul_pos h1m2 hZ2
  have hblk := blocking_defect_exact_cancel hprod1 hprod2 hn hW1 hW2
  rw [hblk, Real.log_mul h1m1.ne' hZ1.ne', Real.log_mul h1m2.ne' hZ2.ne',
    one_div, one_div, Real.log_inv, Real.log_inv]
  ring

/-! ## Section 3. `69.52 Theorem EX (iii)` Bałaban's `R`-Operation & Collar Contraction -/

/-- Bałaban's collar-pinned quotient `q_Z(v'') = (∫ ρ_Z(v', v'') dμ') / (∫ σ_Z(v', v'') dμ')`
    where the model denominator is nonzero, and `0` where it vanishes (`CMP 122 (0.3)`). -/
def rOpCollarQuot {X' X'' : Type*} [MeasurableSpace X']
    (μ' : Measure X') (ρz σz : X' × X'' → ℝ) (v'' : X'') : ℝ :=
  let den := ∫ v' : X', σz (v', v'') ∂μ'
  if den = 0 then 0 else (∫ v' : X', ρz (v', v'') ∂μ') / den

/-- Bałaban's `R`-operation `(Rρ)(v', v'') = ∑_{z ∈ S} σ_z(v', v'') q_z(v'')` (`69.52 EX (iii)`). -/
def balabanROp {ι X' X'' : Type*} [MeasurableSpace X']
    (μ' : Measure X') (S : Finset ι) (ρ σ : ι → X' × X'' → ℝ) (p : X' × X'') : ℝ :=
  ∑ z ∈ S, σ z p * rOpCollarQuot μ' (ρ z) (σ z) p.2

/-- **`69.52 Theorem EX (iii)` (`theorem_EX_R_operation`):**
    Under denominator domination `(D)` (`∫ σ_z(·, v'') dμ' = 0 → ∫ ρ_z(·, v'') dμ' = 0`),
    Bałaban's `R`-operation preserves the total partition integral identically:
    `∫ (Rρ) d(μ' × μ'') = ∑_{z ∈ S} ∫ ρ_z d(μ' × μ'')`. -/
theorem theorem_EX_R_operation {ι X' X'' : Type*}
    [MeasurableSpace X'] [MeasurableSpace X'']
    (μ' : Measure X') (μ'' : Measure X'') [SFinite μ'] [SFinite μ'']
    (S : Finset ι) (ρ σ : ι → X' × X'' → ℝ)
    (hρ_int : ∀ z ∈ S, Integrable (ρ z) (μ'.prod μ''))
    (hR_int : ∀ z ∈ S,
      Integrable (fun p : X' × X'' ↦ σ z p * rOpCollarQuot μ' (ρ z) (σ z) p.2) (μ'.prod μ''))
    (hDom : ∀ z ∈ S, ∀ v'' : X'',
      (∫ v' : X', σ z (v', v'') ∂μ') = 0 → (∫ v' : X', ρ z (v', v'') ∂μ') = 0) :
    (∫ p : X' × X'', balabanROp μ' S ρ σ p ∂(μ'.prod μ'')) =
      ∑ z ∈ S, ∫ p : X' × X'', ρ z p ∂(μ'.prod μ'') := by
  unfold balabanROp
  rw [MeasureTheory.integral_finsetSum S hR_int]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [MeasureTheory.integral_prod_symm _ (hR_int z hz),
    MeasureTheory.integral_prod_symm _ (hρ_int z hz)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v'' ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]
  unfold rOpCollarQuot
  dsimp only
  by_cases hden : (∫ v' : X', σ z (v', v'') ∂μ') = 0
  · simp only [hden, ↓reduceIte, mul_zero, hDom z hz v'' hden]
  · simp only [hden, ↓reduceIte, mul_div_cancel₀ _ hden]

/-- **Extensive Normalization Cancellation (`r_op_collar_quotient_scale_invariant`):**
    Any nonzero per-cell scale factor `c ≠ 0` (`e^{E_m |Z'|}`) multiplying both `ρ_z` and `σ_z`
    cancels identically out of `rOpCollarQuot`. -/
theorem r_op_collar_quotient_scale_invariant {X' X'' : Type*} [MeasurableSpace X']
    (μ' : Measure X') (ρz σz : X' × X'' → ℝ) (v'' : X'') {c : ℝ} (hc : c ≠ 0) :
    rOpCollarQuot μ' (fun p ↦ c * ρz p) (fun p ↦ c * σz p) v'' =
      rOpCollarQuot μ' ρz σz v'' := by
  unfold rOpCollarQuot
  dsimp only
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  by_cases hden : (∫ v' : X', σz (v', v'') ∂μ') = 0
  · simp [hden]
  · have hcden : c * (∫ v' : X', σz (v', v'') ∂μ') ≠ 0 := mul_ne_zero hc hden
    simp only [hcden, hden, ↓reduceIte, mul_div_mul_left _ _ hc]

/-- Elementary reciprocal-exponential bound: for `u ∈ [0, 1/2]`, `(1 + u) ≤ exp(2 u)` and
    `1 / (1 - u) ≤ exp(2 u)`. -/
lemma one_div_sub_le_exp_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 + u ≤ Real.exp (2 * u) ∧ 1 / (1 - u) ≤ Real.exp (2 * u) := by
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * u)
  have h1m : 0 < 1 - u := by linarith
  refine ⟨by linarith, ?_⟩
  have hprod : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hdiv : 1 / (1 - u) ≤ 1 + 2 * u := (div_le_iff₀ h1m).mpr (by linarith)
  exact le_trans hdiv hexp

/-- **Two-Rung `R`-Operation Collar Quotient Contraction (`r_op_collar_quotient_log_contraction`):**
    Reduces `69.63`'s `(H-ISLAND-LIP)` to relative contraction of the collar-pinned numerator and
    model denominator integrals: if `|N1 - c * N0| ≤ δN * (c * N0)` and
    `|D1 - c * D0| ≤ δD * (c * D0)` with `c > 0` and `δN, δD ∈ [0, 1/2]`, then `c` cancels and
    `|log((N1 / D1) / (N0 / D0))| ≤ 2 * (δN + δD)`. -/
theorem r_op_collar_quotient_log_contraction {N0 D0 N1 D1 c δN δD : ℝ}
    (hN0 : 0 < N0) (hD0 : 0 < D0) (hc : 0 < c)
    (hδN0 : 0 ≤ δN) (hδN1 : δN ≤ 1 / 2)
    (hδD0 : 0 ≤ δD) (hδD1 : δD ≤ 1 / 2)
    (hN_rel : |N1 - c * N0| ≤ δN * (c * N0))
    (hD_rel : |D1 - c * D0| ≤ δD * (c * D0)) :
    0 < N1 / D1 ∧ |Real.log ((N1 / D1) / (N0 / D0))| ≤ 2 * (δN + δD) := by
  have hcN0 : 0 < c * N0 := mul_pos hc hN0
  have hcD0 : 0 < c * D0 := mul_pos hc hD0
  have hNb := abs_sub_le_iff.mp hN_rel
  have hDb := abs_sub_le_iff.mp hD_rel
  have hN1_lo : (1 - δN) * (c * N0) ≤ N1 := by linarith [hNb.2]
  have hN1_hi : N1 ≤ (1 + δN) * (c * N0) := by linarith [hNb.1]
  have hD1_lo : (1 - δD) * (c * D0) ≤ D1 := by linarith [hDb.2]
  have hD1_hi : D1 ≤ (1 + δD) * (c * D0) := by linarith [hDb.1]
  have h1mN : 0 < 1 - δN := by linarith
  have h1mD : 0 < 1 - δD := by linarith
  have hN1_pos : 0 < N1 := lt_of_lt_of_le (mul_pos h1mN hcN0) hN1_lo
  have hD1_pos : 0 < D1 := lt_of_lt_of_le (mul_pos h1mD hcD0) hD1_lo
  have hq0_pos : 0 < N0 / D0 := div_pos hN0 hD0
  have hq1_pos : 0 < N1 / D1 := div_pos hN1_pos hD1_pos
  have hrat_pos : 0 < (N1 / D1) / (N0 / D0) := div_pos hq1_pos hq0_pos
  have hrat_eq : (N1 / D1) / (N0 / D0) = (N1 / (c * N0)) * ((c * D0) / D1) := by
    field_simp [hN0.ne', hD0.ne', hD1_pos.ne', hc.ne']
  have hrat_inv_eq : (N0 / D0) / (N1 / D1) = ((c * N0) / N1) * (D1 / (c * D0)) := by
    field_simp [hN0.ne', hD0.ne', hN1_pos.ne', hD1_pos.ne', hc.ne']
  obtain ⟨heN1, heN2⟩ := one_div_sub_le_exp_two hδN0 hδN1
  obtain ⟨heD1, heD2⟩ := one_div_sub_le_exp_two hδD0 hδD1
  have hup1 : N1 / (c * N0) ≤ Real.exp (2 * δN) :=
    le_trans ((div_le_iff₀ hcN0).mpr hN1_hi) heN1
  have hup2 : (c * D0) / D1 ≤ Real.exp (2 * δD) := by
    have hd : (c * D0) / D1 ≤ 1 / (1 - δD) := by
      rw [div_le_div_iff₀ hD1_pos h1mD]
      linarith
    exact le_trans hd heD2
  have hhi_exp : (N1 / D1) / (N0 / D0) ≤ Real.exp (2 * (δN + δD)) := by
    rw [hrat_eq, (by ring : 2 * (δN + δD) = 2 * δN + 2 * δD), Real.exp_add]
    exact mul_le_mul hup1 hup2 (by positivity) (Real.exp_pos _).le
  have hlo1 : (c * N0) / N1 ≤ Real.exp (2 * δN) := by
    have hn : (c * N0) / N1 ≤ 1 / (1 - δN) := by
      rw [div_le_div_iff₀ hN1_pos h1mN]
      linarith
    exact le_trans hn heN2
  have hlo2 : D1 / (c * D0) ≤ Real.exp (2 * δD) :=
    le_trans ((div_le_iff₀ hcD0).mpr hD1_hi) heD1
  have hlo_exp : (N0 / D0) / (N1 / D1) ≤ Real.exp (2 * (δN + δD)) := by
    rw [hrat_inv_eq, (by ring : 2 * (δN + δD) = 2 * δN + 2 * δD), Real.exp_add]
    exact mul_le_mul hlo1 hlo2 (by positivity) (Real.exp_pos _).le
  refine ⟨hq1_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlog_inv : Real.log ((N0 / D0) / (N1 / D1)) ≤ 2 * (δN + δD) := by
      calc Real.log ((N0 / D0) / (N1 / D1))
          ≤ Real.log (Real.exp (2 * (δN + δD))) :=
            Real.log_le_log (div_pos hq0_pos hq1_pos) hlo_exp
        _ = 2 * (δN + δD) := Real.log_exp _
    have hneg : Real.log ((N0 / D0) / (N1 / D1)) = -Real.log ((N1 / D1) / (N0 / D0)) := by
      rw [Real.log_div hq0_pos.ne' hq1_pos.ne', Real.log_div hq1_pos.ne' hq0_pos.ne']
      ring
    linarith
  · calc Real.log ((N1 / D1) / (N0 / D0))
        ≤ Real.log (Real.exp (2 * (δN + δD))) := Real.log_le_log hrat_pos hhi_exp
      _ = 2 * (δN + δD) := Real.log_exp _

/-! ## Section 4. Whole-Group Non-Abelian Decimation Contraction Across the `SU(2)` Antipode -/

/-- **Whole-Group Compact Decimation Contraction (`compact_decimation_antipode_contraction`):**
    Answers `69.52`'s named non-abelian testbed question globally on `G`: for any character-expanded
    exit weight `W_m(g) = 1 + ∑_{r ∈ S} d_r χ_r(g) λ_{r,m}` whose continuum heat-kernel limit
    `K_t(g) = 1 + ∑_{r ∈ S} d_r χ_r(g) exp(-c_r t)` satisfies `K_t(g) ≥ μ_min > 0` on ALL of `G`
    (including the antipode `g = -I`), consecutive `b^2`-decimated rungs contract uniformly across
    the entire group at rate `O(b^{-2m})` with constant `4 / μ_min`. -/
theorem compact_decimation_antipode_contraction {G ι : Type*}
    (S : Finset ι) (d c C : ι → ℝ) (χ : ι → G → ℝ) (lam : ι → ℕ → ℝ)
    {t μ_min : ℝ} (b m : ℕ)
    (hμ : 0 < μ_min) (hb : 2 ≤ b)
    (hd_nonneg : ∀ r ∈ S, 0 ≤ d r)
    (hC_nonneg : ∀ r ∈ S, 0 ≤ C r)
    (hχ_bdd : ∀ r ∈ S, ∀ g : G, |χ r g| ≤ d r)
    (hlam_conv : ∀ r ∈ S, ∀ k : ℕ,
      |lam r k - Real.exp (-c r * t)| ≤
        Real.exp (-c r * t) * C r / (((b : ℝ) ^ 2) ^ k))
    (hKt_floor : ∀ g : G,
      μ_min ≤ 1 + ∑ r ∈ S, d r * χ r g * Real.exp (-c r * t))
    (hsmall : (∑ r ∈ S, (d r) ^ 2 * Real.exp (-c r * t) * C r) / (((b : ℝ) ^ 2) ^ m) ≤
      μ_min / 2) :
    ∀ g : G,
      let W_m := 1 + ∑ r ∈ S, d r * χ r g * lam r m
      let W_m1 := 1 + ∑ r ∈ S, d r * χ r g * lam r (m + 1)
      0 < W_m ∧ 0 < W_m1 ∧
        |Real.log (W_m1 / W_m)| ≤
          (4 / μ_min) *
            (∑ r ∈ S, (d r) ^ 2 * Real.exp (-c r * t) * C r) / (((b : ℝ) ^ 2) ^ m) := by
  intro g W_m W_m1
  set Kt : ℝ := 1 + ∑ r ∈ S, d r * χ r g * Real.exp (-c r * t)
  set E : ℝ := ∑ r ∈ S, (d r) ^ 2 * Real.exp (-c r * t) * C r
  set Bm : ℝ := ((b : ℝ) ^ 2) ^ m
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb2_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hBm_pos : 0 < Bm := by
    dsimp only [Bm]
    positivity
  have hKt_pos : 0 < Kt := lt_of_lt_of_le hμ (hKt_floor g)
  have hE_nonneg : 0 ≤ E :=
    Finset.sum_nonneg fun r hr ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hC_nonneg r hr)
  have herr : ∀ k : ℕ,
      |(1 + ∑ r ∈ S, d r * χ r g * lam r k) - Kt| ≤ E / (((b : ℝ) ^ 2) ^ k) := by
    intro k
    have hdiff : (1 + ∑ r ∈ S, d r * χ r g * lam r k) - Kt =
        ∑ r ∈ S, d r * χ r g * (lam r k - Real.exp (-c r * t)) := by
      dsimp only [Kt]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdiff]
    calc |∑ r ∈ S, d r * χ r g * (lam r k - Real.exp (-c r * t))|
        ≤ ∑ r ∈ S, |d r * χ r g * (lam r k - Real.exp (-c r * t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ S, (d r) ^ 2 * (Real.exp (-c r * t) * C r / (((b : ℝ) ^ 2) ^ k)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hd_nonneg r hr)]
          have h1 : d r * |χ r g| ≤ (d r) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hχ_bdd r hr g) (hd_nonneg r hr)
          exact mul_le_mul h1 (hlam_conv r hr k) (abs_nonneg _) (sq_nonneg _)
      _ = E / (((b : ℝ) ^ 2) ^ k) := by
          dsimp only [E]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
  have herr_m : |W_m - Kt| ≤ E / Bm := herr m
  have hBm1_ge : Bm ≤ ((b : ℝ) ^ 2) ^ (m + 1) := by
    dsimp only [Bm]
    exact pow_le_pow_right₀ hb2_ge1 (Nat.le_succ m)
  have herr_m1 : |W_m1 - Kt| ≤ E / Bm := by
    calc |W_m1 - Kt|
        ≤ E / (((b : ℝ) ^ 2) ^ (m + 1)) := herr (m + 1)
      _ ≤ E / Bm := div_le_div_of_nonneg_left hE_nonneg hBm_pos hBm1_ge
  set δ : ℝ := (E / Bm) / μ_min
  have hδ0 : 0 ≤ δ := div_nonneg (div_nonneg hE_nonneg hBm_pos.le) hμ.le
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_iff₀ hμ]
    linarith [hsmall]
  have hE_le_δKt : E / Bm ≤ δ * Kt := by
    have hKt_ge : μ_min ≤ Kt := hKt_floor g
    calc E / Bm = δ * μ_min := by
          dsimp only [δ]
          exact (div_mul_cancel₀ _ hμ.ne').symm
      _ ≤ δ * Kt := mul_le_mul_of_nonneg_left hKt_ge hδ0
  have hrel1 : |W_m1 - 1 * Kt| ≤ δ * (1 * Kt) := by
    simpa only [one_mul] using le_trans herr_m1 hE_le_δKt
  have hrel0 : |W_m - 1 * Kt| ≤ δ * (1 * Kt) := by
    simpa only [one_mul] using le_trans herr_m hE_le_δKt
  have hcontr := r_op_collar_quotient_log_contraction hKt_pos hKt_pos zero_lt_one
    hδ0 hδ_le hδ0 hδ_le hrel1 hrel0
  have hKt_div : Kt / Kt = 1 := div_self hKt_pos.ne'
  have hlog_eq : (W_m1 / W_m) / (Kt / Kt) = W_m1 / W_m := by rw [hKt_div, div_one]
  have hWm_pos : 0 < W_m := by
    have hlo := (abs_sub_le_iff.mp hrel0).2
    have h1m : 0 < 1 - δ := by linarith
    have : (1 - δ) * Kt ≤ W_m := by linarith
    exact lt_of_lt_of_le (mul_pos h1m hKt_pos) this
  have hWm1_pos : 0 < W_m1 := by
    have hlo := (abs_sub_le_iff.mp hrel1).2
    have h1m : 0 < 1 - δ := by linarith
    have : (1 - δ) * Kt ≤ W_m1 := by linarith
    exact lt_of_lt_of_le (mul_pos h1m hKt_pos) this
  refine ⟨hWm_pos, hWm1_pos, ?_⟩
  have hbnd := hcontr.2
  rw [hlog_eq] at hbnd
  have hrhs : 2 * (δ + δ) = (4 / μ_min) * E / Bm := by
    dsimp only [δ]
    field_simp [hμ.ne', hBm_pos.ne']
    ring
  rwa [hrhs] at hbnd

/-- Smooth Chebyshev-II character polynomial `U_k(cos θ)` for spin `j = k / 2` on `SU(2) ≅ S³`,
    extending `su2ReducedChar k θ / sin θ` smoothly across both `θ = 0` and the antipode `θ = π`. -/
def su2CharSmooth : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun θ ↦ 2 * Real.cos θ
  | k + 2 => fun θ ↦ 2 * Real.cos θ * su2CharSmooth (k + 1) θ - su2CharSmooth k θ

/-- Exact factorization `su2ReducedChar k θ = su2CharSmooth k θ * sin θ` for all `k : ℕ, θ : ℝ`. -/
theorem su2ReducedChar_eq_smooth_mul_sin :
    ∀ (k : ℕ) (θ : ℝ), su2ReducedChar k θ = su2CharSmooth k θ * Real.sin θ
  | 0, θ => by
    simp [su2ReducedChar, su2CharSmooth]
  | 1, θ => by
    unfold su2ReducedChar su2CharSmooth
    have h2 : (((1 + 1 : ℕ) : ℝ) * θ) = 2 * θ := by norm_num
    rw [h2, Real.sin_two_mul]
    ring
  | k + 2, θ => by
    have ih1 := su2ReducedChar_eq_smooth_mul_sin (k + 1) θ
    have ih0 := su2ReducedChar_eq_smooth_mul_sin k θ
    simp only [su2CharSmooth]
    unfold su2ReducedChar at ih1 ih0 ⊢
    have hadd : (((k + 2 + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) + θ := by
      push_cast; ring
    have hsub : (((k + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) - θ := by
      push_cast; ring
    have hs1 := Real.sin_add (((k + 1 + 1 : ℕ) : ℝ) * θ) θ
    have hs2 := Real.sin_sub (((k + 1 + 1 : ℕ) : ℝ) * θ) θ
    rw [← hadd] at hs1
    rw [← hsub] at hs2
    have hrec : Real.sin (((k + 2 + 1 : ℕ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ) -
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
      linarith
    rw [hrec, ih1, ih0]
    ring

lemma su2CharSmooth_continuous : ∀ k : ℕ, Continuous (su2CharSmooth k)
  | 0 => continuous_const
  | 1 => continuous_const.mul Real.continuous_cos
  | k + 2 =>
    ((continuous_const.mul Real.continuous_cos).mul (su2CharSmooth_continuous (k + 1))).sub
      (su2CharSmooth_continuous k)

/-- **Exact `SU(2)` Spin-`k/2` Character Values at Identity & Antipode (`su2_char_antipode_val`):**
    At `θ = 0` (`U = +I_2`), `su2CharSmooth k 0 = k + 1`; at the maximal large-field antipode
    `θ = π` (`U = -I_2`), `su2CharSmooth k π = (-1)^k (k + 1)`, and `su2ReducedChar k θ / sin θ`
    converges to `(-1)^k (k + 1)` as `θ → π` (`sin θ ≠ 0`). -/
theorem su2_char_antipode_val (k : ℕ) :
    su2CharSmooth k 0 = ((k + 1 : ℕ) : ℝ) ∧
      su2CharSmooth k Real.pi = (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ∧
      Tendsto (fun θ : ℝ ↦ su2ReducedChar k θ / Real.sin θ)
        (𝓝[≠] Real.pi) (𝓝 ((-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ))) := by
  have hid : ∀ n : ℕ,
      su2CharSmooth n 0 = ((n + 1 : ℕ) : ℝ) ∧
        su2CharSmooth n Real.pi = (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · simp [su2CharSmooth]
      · simp [su2CharSmooth]
      · obtain ⟨h0_1, hpi_1⟩ := ih (m + 1) (by omega)
        obtain ⟨h0_0, hpi_0⟩ := ih m (by omega)
        simp only [su2CharSmooth, Real.cos_zero, Real.cos_pi, h0_1, h0_0, hpi_1, hpi_0]
        constructor
        · push_cast; ring
        · rw [pow_succ, pow_succ]
          push_cast; ring
  obtain ⟨hk0, hkpi⟩ := hid k
  refine ⟨hk0, hkpi, ?_⟩
  have hcont : Tendsto (su2CharSmooth k) (𝓝[≠] Real.pi)
      (𝓝 ((-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ))) := by
    rw [← hkpi]
    exact ((su2CharSmooth_continuous k).tendsto Real.pi).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hopen : IsOpen {θ : ℝ | θ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)} :=
    isOpen_Ioo
  have hmem_pi : Real.pi ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hopen.mem_nhds hmem_pi)] with θ (hθ_ne : θ ≠ Real.pi) hθ_ioo
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro hsin0
    rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨n, hn⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : (1 / 2 : ℝ) < (n : ℝ) := by
      have : Real.pi / 2 < (n : ℝ) * Real.pi := by linarith [hθ_ioo.1]
      nlinarith
    have h2 : (n : ℝ) < (3 / 2 : ℝ) := by
      have : (n : ℝ) * Real.pi < 3 * Real.pi / 2 := by linarith [hθ_ioo.2]
      nlinarith
    have hn1 : n = 1 := by
      have : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
      have : n < (2 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (2 : ℝ))
      omega
    subst hn1
    apply hθ_ne
    push_cast at hn
    linarith
  rw [su2ReducedChar_eq_smooth_mul_sin, mul_div_cancel_right₀ _ hsin_ne]

#print axioms theorem_EX_pushforward
#print axioms haar_exit_pushforward_integral
#print axioms haar_exit_pushforward_conj
#print axioms theorem_EX_chain
#print axioms blocking_defect_exact_cancel
#print axioms blocking_defect_regular_restricted
#print axioms theorem_EX_R_operation
#print axioms r_op_collar_quotient_scale_invariant
#print axioms r_op_collar_quotient_log_contraction
#print axioms compact_decimation_antipode_contraction
#print axioms su2ReducedChar_eq_smooth_mul_sin
#print axioms su2_char_antipode_val

end

end Aperanton
