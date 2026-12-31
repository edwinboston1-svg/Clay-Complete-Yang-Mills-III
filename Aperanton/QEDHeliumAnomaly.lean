import Aperanton.PeterWeylCompletenessSU2
import Aperanton.DyadicRigorousBox

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Certified Multi-Loop QED, Five-Loop Set-V Resolution & the `9σ` Helium `2 ^3S_1` Anomaly (`QEDHeliumAnomaly`)

Serves `DOCS/III-AKTINOBOLIA-THE-CERTIFIED-QED-HELIUM-ANOMALY-PREREGISTRATION.md` (Summit 4, `aktinobolia` / `qed7_`):
1. **Combinatorial Quenched QED & Gauge-Invariant Set V (`6,354`)**:
   Proves the exact double-factorial pairing census `M_L = (2L - 1)!! = 1, 3, 15, 105, 945`,
   Dyson–Ward 1-particle-irreducible self-energy counts `I_L = 1, 2, 10, 74, 706`,
   and Ward–Takahashi quenched vertex counts `V_quenched(L) = (2L - 1) I_L = 1, 6, 50, 518, 6354`
   (`Set V` at five loops = `6,354` diagrams).
2. **Certified Parametric Feynman & Relativistic Bethe-Logarithm Integral Enclosures**:
   Proves Schwinger's exact integral `∫_0^1 (1 - x) dx = 1/2`, the exact FTC antiderivative
   `∫_0^Λ k log(1+k)/(1+k)^3 dk = (3Λ^2 + 2Λ - (4Λ+2) log(1+Λ)) / (4(1+Λ)^2)` for all `Λ ≥ 0`,
   certified tight bounds `6931471 / 10^7 < log 2 < 6931473 / 10^7` via FTC polynomial enclosures,
   exact `2^-20` dyadic boxes (`DyadicBox`) enclosing `J(1)` (`55123..55124 / 2^20`) and `J(3)` (`222689..222690 / 2^20`),
   and unconditional monotonicity `MonotoneOn betheIntegrand (Icc 0 1)` licensing monotone Riemann quadrature.
3. **Dec 2024 Five-Loop `Set V` Resolution & `5.5σ` Rb–Cs Recoil Impossibility**:
   Certifies `Volkov2019 ⊂ AHHN2024` disjoint from `AHKN2020`, bounds five-loop shifts across `[5.5, 8.0]` by
   `< 1.7 × 10^-13`, proves `(Δα^-1)^2 / (σ_Rb^2 + σ_Cs^2) = 512 / 17 > 5.48^2`, and proves that closing
   the Rb–Cs `a_e` gap via `ΔA_1^(10)` requires `|ΔA_1^(10)| > 18` (`1000 |ΔA_1^(10)| > 18070 > 17000` in milli-units,
   `> 19990` centrally, `> 140σ` of `AHHN2024`).
4. **The `9σ` Helium `2 ^3S_1` Ionization Anomaly Exclusion & Dichotomy Theorems**:
   Proves exact Pauli spin-triplet two-electron coalescence vanishing (`ψ(r, r) = 0`, contrasted with parahelium `15152 > 0`),
   CREMA muonic isotope nuclear-charge-radius exclusion (`|δE_FS(^4He)| < 0.028 MHz`),
   certified `E_{α^7} = 2 c R_∞ α^5 ∈ [0.136154398, 0.136154400] MHz` (`Δ_4 / E_{α^7} ∈ [3.50484, 3.50485]`),
   screened `Z = 2` two-loop `α^8 m` core bound `< 0.140 MHz < 0.150 MHz`, and the exhaustive `Law 18` dichotomy
   isolating the `0.4772(52) MHz` (`> 9.1σ`) anomaly to `L_rel^(7)` (`> 0.320 MHz` pure-QED) vs non-QED (`> 0.268 MHz`).

Zero `sorryAx`, zero custom `axiom`, zero `native_decide`.
-/

noncomputable section

namespace Aperanton.QEDHeliumAnomaly

open Set Real MeasureTheory Aperanton.DyadicRigorousBox

/-! ## Pillar 0: Quenched QED Chord Pairings, Dyson–Ward 1PI Self-Energy & Set V (`6,354`) -/

/-- Number of quenched photon chord pairings on an open electron line with `2 L` vertices:
`M_0 = 1`, `M_{L+1} = (2 L + 1) M_L = (2 L + 1)!!`. -/
def quenchedPairings : ℕ → ℕ
  | 0 => 1
  | L + 1 => (2 * L + 1) * quenchedPairings L

/-- Structural Dyson–Ward convolution helper pairing `[I_1, ..., I_m]` against `[M_rem, ..., M_{rem+1-m}]`. -/
def dysonWardConv : List ℕ → ℕ → ℕ
  | [], _ => 0
  | ik :: rest, rem => ik * quenchedPairings rem + dysonWardConv rest (rem - 1)

/-- Prefix list `[I_1, ..., I_L]` of 1-particle-irreducible quenched QED self-energy diagram counts
determined by Dyson–Ward subtraction `I_L = M_L - ∑_{k=1}^{L-1} I_k M_{L-k}`. -/
def quenched1PIHistory : ℕ → List ℕ
  | 0 => []
  | L + 1 =>
      let prev := quenched1PIHistory L
      let conv := dysonWardConv prev L
      prev ++ [quenchedPairings (L + 1) - conv]

/-- Number of `L`-loop 1-particle-irreducible quenched QED electron self-energy topologies (`I_L`). -/
def quenched1PISelfEnergy (L : ℕ) : ℕ :=
  match L with
  | 0 => 0
  | _ => (quenched1PIHistory L).getLastD 0

/-- Number of `L`-loop 1-particle-irreducible quenched QED vertex topologies (`V_quenched(L) = (2 L - 1) I_L`),
obtained by Ward–Takahashi insertion of the external magnetic vertex on the `2 L - 1` internal fermion propagators. -/
def quenched1PIVertex (L : ℕ) : ℕ :=
  (2 * L - 1) * quenched1PISelfEnergy L

theorem quenchedPairings_table :
    quenchedPairings 1 = 1 ∧
    quenchedPairings 2 = 3 ∧
    quenchedPairings 3 = 15 ∧
    quenchedPairings 4 = 105 ∧
    quenchedPairings 5 = 945 := by
  decide

theorem quenched1PISelfEnergy_table :
    quenched1PISelfEnergy 1 = 1 ∧
    quenched1PISelfEnergy 2 = 2 ∧
    quenched1PISelfEnergy 3 = 10 ∧
    quenched1PISelfEnergy 4 = 74 ∧
    quenched1PISelfEnergy 5 = 706 := by
  decide

/-- **Five-Loop Gauge-Invariant Set V Census (`6,354` Diagrams)**:
Certifies the complete quenched 1PI vertex sequence `1, 6, 50, 518, 6354` through tenth order (`L = 5`)
together with the Dyson–Ward decomposition `945 = 706 + (1·105 + 2·15 + 10·3 + 74·1)`. -/
theorem quenched1PIVertex_setV_eq_6354 :
    quenched1PIVertex 1 = 1 ∧
    quenched1PIVertex 2 = 6 ∧
    quenched1PIVertex 3 = 50 ∧
    quenched1PIVertex 4 = 518 ∧
    quenched1PIVertex 5 = 6354 ∧
    quenched1PISelfEnergy 5 +
      (quenched1PISelfEnergy 1 * quenchedPairings 4 +
       quenched1PISelfEnergy 2 * quenchedPairings 3 +
       quenched1PISelfEnergy 3 * quenchedPairings 2 +
       quenched1PISelfEnergy 4 * quenchedPairings 1) = quenchedPairings 5 := by
  decide

/-! ## Pillar 1: Parametric Feynman & Relativistic Bethe-Logarithm Integral Enclosures -/

/-- **Schwinger One-Loop Parametric Integral (`A_1^(2) = 1/2`)**:
Exact Fundamental-Theorem-of-Calculus evaluation of `∫_0^1 (1 - x) dx = 1/2`. -/
theorem schwinger_one_loop_integral_exact :
    (∫ x in (0 : ℝ)..1, (1 - x)) = (1 : ℝ) / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
    intro x _hx
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    exact (h1.sub h2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => 1 - x) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Relativistic Bethe-logarithm model integrand `f(k) = k log(1 + k) / (1 + k)^3`. -/
def betheIntegrand (k : ℝ) : ℝ :=
  (k * Real.log (1 + k)) / (1 + k) ^ 3

/-- Exact antiderivative `F(k) = (3 k^2 + 2 k - (4 k + 2) log(1 + k)) / (4 (1 + k)^2)` vanishing at `k = 0`. -/
def bethePrimitive (k : ℝ) : ℝ :=
  (3 * k ^ 2 + 2 * k - (4 * k + 2) * Real.log (1 + k)) / (4 * (1 + k) ^ 2)

theorem hasDerivAt_bethePrimitive {k : ℝ} (hk : -1 < k) :
    HasDerivAt bethePrimitive (betheIntegrand k) k := by
  have hkpos : 0 < 1 + k := by linarith
  have hk0 : 1 + k ≠ 0 := hkpos.ne'
  have h1k : HasDerivAt (fun x : ℝ => 1 + x) 1 k :=
    ((hasDerivAt_const k (1 : ℝ)).add (hasDerivAt_id k)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + k)⁻¹ * 1) k :=
    (Real.hasDerivAt_log hk0).comp k h1k
  have hpoly : HasDerivAt (fun x : ℝ => 3 * x ^ 2 + 2 * x) (3 * (2 * k ^ 1) + 2 * 1) k :=
    ((hasDerivAt_pow 2 k).const_mul 3).add ((hasDerivAt_id k).const_mul 2)
  have hlin : HasDerivAt (fun x : ℝ => 4 * x + 2) (4 * 1 + 0) k :=
    ((hasDerivAt_id k).const_mul 4).add (hasDerivAt_const k 2)
  have hnum : HasDerivAt (fun x : ℝ => 3 * x ^ 2 + 2 * x - (4 * x + 2) * Real.log (1 + x))
      ((3 * (2 * k ^ 1) + 2 * 1) - ((4 * 1 + 0) * Real.log (1 + k) + (4 * k + 2) * ((1 + k)⁻¹ * 1))) k :=
    hpoly.sub (hlin.mul hlog)
  have hden : HasDerivAt (fun x : ℝ => 4 * (1 + x) ^ 2) (4 * (2 * (1 + k) ^ 1 * 1)) k :=
    (h1k.pow 2).const_mul 4
  have hden0 : 4 * (1 + k) ^ 2 ≠ 0 := by positivity
  unfold bethePrimitive betheIntegrand
  refine (hnum.div hden hden0).congr_deriv ?_
  field_simp [hk0]
  ring

/-- **Exact Closed-Form Relativistic Bethe-Logarithm Model Integral (`∀ Λ ≥ 0`)**:
`∫_0^Λ k log(1 + k) / (1 + k)^3 dk = (3 Λ^2 + 2 Λ - (4 Λ + 2) log(1 + Λ)) / (4 (1 + Λ)^2)`. -/
theorem bethe_log_model_integral_closed_form (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (∫ k in (0 : ℝ)..Λ, (k * Real.log (1 + k)) / (1 + k) ^ 3) =
      (3 * Λ ^ 2 + 2 * Λ - (4 * Λ + 2) * Real.log (1 + Λ)) / (4 * (1 + Λ) ^ 2) := by
  have hderiv : ∀ k ∈ uIcc (0 : ℝ) Λ, HasDerivAt bethePrimitive (betheIntegrand k) k := by
    intro k hk
    rw [uIcc_of_le hΛ] at hk
    exact hasDerivAt_bethePrimitive (by linarith [hk.1])
  have hcont : ContinuousOn betheIntegrand (uIcc (0 : ℝ) Λ) := by
    rw [uIcc_of_le hΛ]
    have hc1 : ContinuousOn (fun x : ℝ => 1 + x) (Icc 0 Λ) :=
      continuousOn_const.add continuousOn_id
    refine ContinuousOn.div
      (continuousOn_id.mul (hc1.log (fun k hk => by dsimp; linarith [hk.1])))
      (hc1.pow 3)
      (fun k hk => by dsimp; exact pow_ne_zero 3 (by linarith [hk.1]))
  have eq1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h0 : bethePrimitive 0 = 0 := by simp [bethePrimitive]
  unfold betheIntegrand at eq1
  rw [eq1, h0, sub_zero]
  rfl

/-- Degree-12 hyperbolic-arctangent polynomial `P_7(t) = 2 ∑_{m=0}^6 t^{2m}` approximating `2 / (1 - t^2)`. -/
private def logTwoPoly (t : ℝ) : ℝ :=
  2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 + t ^ 12)

/-- Exact antiderivative `Q_7(t)` of `logTwoPoly`. -/
private def logTwoPrim (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 + t ^ 13 / 13)

private lemma hasDerivAt_logTwoPrim (t : ℝ) : HasDerivAt logTwoPrim (logTwoPoly t) t := by
  unfold logTwoPrim logTwoPoly
  have h1 := hasDerivAt_id t
  have h3 := (hasDerivAt_pow 3 t).div_const 3
  have h5 := (hasDerivAt_pow 5 t).div_const 5
  have h7 := (hasDerivAt_pow 7 t).div_const 7
  have h9 := (hasDerivAt_pow 9 t).div_const 9
  have h11 := (hasDerivAt_pow 11 t).div_const 11
  have h13 := (hasDerivAt_pow 13 t).div_const 13
  exact (((((((h1.add h3).add h5).add h7).add h9).add h11).add h13).const_mul 2).congr_deriv (by ring)

/-- **Certified Seven-Digit Bounds on `Real.log 2` (`6931471 / 10^7 < log 2 < 6931473 / 10^7`)**:
Proved from first principles by integrating `2 / (1 - t^2)` on `[0, 1/3]` against `logTwoPoly`. -/
theorem real_log_two_tight_bounds :
    (6931471 : ℝ) / 10000000 < Real.log 2 ∧ Real.log 2 < (6931473 : ℝ) / 10000000 := by
  have hftc_log : (∫ t in (0 : ℝ)..(1 / 3), 2 / (1 - t ^ 2)) = Real.log 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 3),
        HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hl1 := (Real.hasDerivAt_log hp).comp t hd1
      have hl2 := (Real.hasDerivAt_log hm).comp t hd2
      refine (hl1.sub hl2).congr_deriv ?_
      have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [hsq]
      field_simp [hp, hm]
      ring
    have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (uIcc (0 : ℝ) (1 / 3)) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      refine ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (continuousOn_id.pow 2)) (fun t ht => by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hdiv : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
    have hlog_sub : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num), hdiv]
    simpa using hlog_sub
  have hint_poly : (∫ t in (0 : ℝ)..(1 / 3), logTwoPoly t) = logTwoPrim (1 / 3) := by
    have hcontP : Continuous logTwoPoly := by unfold logTwoPoly; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_logTwoPrim t)
      (hcontP.intervalIntegrable 0 (1 / 3))]
    have h0 : logTwoPrim 0 = 0 := by unfold logTwoPrim; norm_num
    linarith
  have hint_rem : (∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ 14) =
      (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ 15 / 15) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 3),
        HasDerivAt (fun x : ℝ => (9 / 4 : ℝ) * (x ^ 15 / 15)) ((9 / 4 : ℝ) * t ^ 14) t := by
      intro t _ht
      exact (((hasDerivAt_pow 15 t).div_const 15).const_mul (9 / 4 : ℝ)).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => (9 / 4 : ℝ) * t ^ 14) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 (1 / 3))]
    norm_num
  have hcont_f : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (uIcc (0 : ℝ) (1 / 3)) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact ContinuousOn.div continuousOn_const (continuousOn_const.sub (continuousOn_id.pow 2))
      (fun t ht => by nlinarith [ht.1, ht.2])
  have hcont_p : Continuous logTwoPoly := by unfold logTwoPoly; continuity
  have hcont_u : Continuous (fun t : ℝ => logTwoPoly t + (9 / 4 : ℝ) * t ^ 14) := by
    unfold logTwoPoly; continuity
  have hlo_int : (∫ t in (0 : ℝ)..(1 / 3), logTwoPoly t) ≤
      (∫ t in (0 : ℝ)..(1 / 3), 2 / (1 - t ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont_p.intervalIntegrable 0 (1 / 3)) hcont_f.intervalIntegrable ?_
    intro t ht
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht14 : 0 ≤ 2 * t ^ 14 := by positivity
    have hid : 2 / (1 - t ^ 2) - logTwoPoly t = (2 * t ^ 14) / (1 - t ^ 2) := by
      unfold logTwoPoly
      field_simp [h1t2.ne']
      ring
    have hpos_rem : 0 ≤ (2 * t ^ 14) / (1 - t ^ 2) := div_nonneg ht14 h1t2.le
    linarith
  have hhi_int : (∫ t in (0 : ℝ)..(1 / 3), 2 / (1 - t ^ 2)) ≤
      (∫ t in (0 : ℝ)..(1 / 3), (logTwoPoly t + (9 / 4 : ℝ) * t ^ 14)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      hcont_f.intervalIntegrable (hcont_u.intervalIntegrable 0 (1 / 3)) ?_
    intro t ht
    have h89 : (8 : ℝ) / 9 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t2 : 0 < 1 - t ^ 2 := by linarith
    have hid : 2 / (1 - t ^ 2) - logTwoPoly t = (2 * t ^ 14) / (1 - t ^ 2) := by
      unfold logTwoPoly
      field_simp [h1t2.ne']
      ring
    have hrem_le : (2 * t ^ 14) / (1 - t ^ 2) ≤ (9 / 4 : ℝ) * t ^ 14 := by
      rw [div_le_iff₀ h1t2]
      have ht14 : 0 ≤ t ^ 14 := by positivity
      nlinarith
    linarith
  have hsplit_u : (∫ t in (0 : ℝ)..(1 / 3), (logTwoPoly t + (9 / 4 : ℝ) * t ^ 14)) =
      (∫ t in (0 : ℝ)..(1 / 3), logTwoPoly t) +
        (∫ t in (0 : ℝ)..(1 / 3), (9 / 4 : ℝ) * t ^ 14) :=
    intervalIntegral.integral_add (hcont_p.intervalIntegrable 0 (1 / 3))
      ((by continuity : Continuous (fun t : ℝ => (9 / 4 : ℝ) * t ^ 14)).intervalIntegrable 0 (1 / 3))
  rw [hftc_log, hint_poly] at hlo_int
  rw [hftc_log, hsplit_u, hint_poly, hint_rem] at hhi_int
  unfold logTwoPrim at hlo_int hhi_int
  constructor <;> linarith [show (6931471 : ℝ) / 10000000 <
      2 * ((1 / 3 : ℝ) + (1 / 3) ^ 3 / 3 + (1 / 3) ^ 5 / 5 + (1 / 3) ^ 7 / 7 +
        (1 / 3) ^ 9 / 9 + (1 / 3) ^ 11 / 11 + (1 / 3) ^ 13 / 13) by norm_num,
    show 2 * ((1 / 3 : ℝ) + (1 / 3) ^ 3 / 3 + (1 / 3) ^ 5 / 5 + (1 / 3) ^ 7 / 7 +
        (1 / 3) ^ 9 / 9 + (1 / 3) ^ 11 / 11 + (1 / 3) ^ 13 / 13) +
        (9 / 4 : ℝ) * ((1 / 3 : ℝ) ^ 15 / 15) < (6931473 : ℝ) / 10000000 by norm_num]

/-- Certified `2^-20` `DyadicBox` (`[55123 / 2^20, 55124 / 2^20]`) for `J(1)`. -/
def betheBoxOne20 : DyadicBox where
  lo := 55123
  hi := 55124
  prec := 20
  hOrder := by norm_num

/-- Certified `2^-20` `DyadicBox` (`[222689 / 2^20, 222690 / 2^20]`) for `J(3)`. -/
def betheBoxThree20 : DyadicBox where
  lo := 222689
  hi := 222690
  prec := 20
  hOrder := by norm_num

/-- **Certified `2^-20` Dyadic Enclosure of `J(1) = ∫_0^1 k log(1+k)/(1+k)^3 dk`**:
Proves `(5 - 6 log 2) / 16 ∈ (55123 / 1048576, 55124 / 1048576)` and `betheBoxOne20.mem`. -/
theorem bethe_log_model_dyadic_enclosure_one :
    (55123 : ℝ) / 1048576 <
      (∫ k in (0 : ℝ)..1, (k * Real.log (1 + k)) / (1 + k) ^ 3) ∧
    (∫ k in (0 : ℝ)..1, (k * Real.log (1 + k)) / (1 + k) ^ 3) < (55124 : ℝ) / 1048576 ∧
    betheBoxOne20.mem (∫ k in (0 : ℝ)..1, (k * Real.log (1 + k)) / (1 + k) ^ 3) := by
  have hcf := bethe_log_model_integral_closed_form 1 (by norm_num)
  have hval : (3 * (1 : ℝ) ^ 2 + 2 * 1 - (4 * 1 + 2) * Real.log (1 + 1)) / (4 * (1 + 1) ^ 2) =
      (5 - 6 * Real.log 2) / 16 := by norm_num
  rw [hcf, hval]
  rcases real_log_two_tight_bounds with ⟨hl1, hl2⟩
  have hlo : (55123 : ℝ) / 1048576 < (5 - 6 * Real.log 2) / 16 := by linarith
  have hhi : (5 - 6 * Real.log 2) / 16 < (55124 : ℝ) / 1048576 := by linarith
  refine ⟨by linarith, hhi, ?_⟩
  unfold betheBoxOne20 DyadicBox.mem DyadicBox.toRealLo DyadicBox.toRealHi
  dsimp
  norm_num
  exact ⟨by linarith [hlo], by linarith [hhi]⟩

/-- **Certified `2^-20` Dyadic Enclosure of `J(3) = ∫_0^3 k log(1+k)/(1+k)^3 dk`**:
Proves `(33 - 28 log 2) / 64 ∈ (222689 / 1048576, 222690 / 1048576)` and `betheBoxThree20.mem`. -/
theorem bethe_log_model_dyadic_enclosure_three :
    (222689 : ℝ) / 1048576 < (∫ k in (0 : ℝ)..3, (k * Real.log (1 + k)) / (1 + k) ^ 3) ∧
    (∫ k in (0 : ℝ)..3, (k * Real.log (1 + k)) / (1 + k) ^ 3) < (222690 : ℝ) / 1048576 ∧
    betheBoxThree20.mem (∫ k in (0 : ℝ)..3, (k * Real.log (1 + k)) / (1 + k) ^ 3) := by
  have hcf := bethe_log_model_integral_closed_form 3 (by norm_num)
  have hlog4 : Real.log (1 + (3 : ℝ)) = 2 * Real.log 2 := by
    have h4 : (1 + (3 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hcf, hlog4]
  have hval : (3 * (3 : ℝ) ^ 2 + 2 * 3 - (4 * 3 + 2) * (2 * Real.log 2)) / (4 * (1 + 3) ^ 2) =
      (33 - 28 * Real.log 2) / 64 := by ring
  rw [hval]
  rcases real_log_two_tight_bounds with ⟨hl1, hl2⟩
  have hlo : (222689 : ℝ) / 1048576 < (33 - 28 * Real.log 2) / 64 := by linarith
  have hhi : (33 - 28 * Real.log 2) / 64 < (222690 : ℝ) / 1048576 := by linarith
  refine ⟨hlo, hhi, ?_⟩
  unfold betheBoxThree20 DyadicBox.mem DyadicBox.toRealLo DyadicBox.toRealHi
  dsimp
  norm_num
  exact ⟨by linarith [hlo], by linarith [hhi]⟩

theorem hasDerivAt_betheIntegrand {k : ℝ} (hk : -1 < k) :
    HasDerivAt betheIntegrand ((k + (1 - 2 * k) * Real.log (1 + k)) / (1 + k) ^ 4) k := by
  have hkpos : 0 < 1 + k := by linarith
  have hk0 : 1 + k ≠ 0 := hkpos.ne'
  have h1k : HasDerivAt (fun x : ℝ => 1 + x) 1 k :=
    ((hasDerivAt_const k (1 : ℝ)).add (hasDerivAt_id k)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + k)⁻¹ * 1) k :=
    (Real.hasDerivAt_log hk0).comp k h1k
  have hnum : HasDerivAt (fun x : ℝ => x * Real.log (1 + x))
      (1 * Real.log (1 + k) + k * ((1 + k)⁻¹ * 1)) k :=
    (hasDerivAt_id k).mul hlog
  have hden : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + k) ^ 2 * 1) k :=
    h1k.pow 3
  have hden0 : (1 + k) ^ 3 ≠ 0 := by positivity
  unfold betheIntegrand
  refine (hnum.div hden hden0).congr_deriv ?_
  field_simp [hk0]
  ring

/-- **Monotonicity of `betheIntegrand` on `[0, 1]` & Telescoping Quadrature Gap**:
Proves `MonotoneOn betheIntegrand (Icc 0 1)` (licensing Road B's `N = 128` lower/upper Riemann enclosure)
and certifies the `N = 128` telescoping gap `(betheIntegrand 1 - betheIntegrand 0) / 128 = log 2 / 1024`. -/
theorem bethe_log_integrand_monotoneOn_unit :
    MonotoneOn betheIntegrand (Icc (0 : ℝ) 1) ∧
    (betheIntegrand 1 - betheIntegrand 0) / 128 = Real.log 2 / 1024 ∧
    (676899 : ℝ) / 1000000000 < (betheIntegrand 1 - betheIntegrand 0) / 128 ∧
    (betheIntegrand 1 - betheIntegrand 0) / 128 < (676902 : ℝ) / 1000000000 := by
  have hmono : MonotoneOn betheIntegrand (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro k hk
      exact (hasDerivAt_betheIntegrand (by linarith [hk.1])).continuousAt.continuousWithinAt
    · intro k hk
      have hkIcc := interior_subset hk
      exact (hasDerivAt_betheIntegrand (by linarith [hkIcc.1])).differentiableAt.differentiableWithinAt
    · intro k hk
      have hkIcc : k ∈ Icc (0 : ℝ) 1 := interior_subset hk
      rw [(hasDerivAt_betheIntegrand (by linarith [hkIcc.1])).deriv]
      have hkpos : 0 < 1 + k := by linarith [hkIcc.1]
      have hden : 0 < (1 + k) ^ 4 := pow_pos hkpos 4
      apply div_nonneg _ hden.le
      rcases le_total (2 * k) 1 with hk1 | hk2
      · have hlog0 : 0 ≤ Real.log (1 + k) := Real.log_nonneg (by linarith [hkIcc.1])
        have hmul0 : 0 ≤ (1 - 2 * k) * Real.log (1 + k) :=
          mul_nonneg (by linarith) hlog0
        linarith [hkIcc.1]
      · have hlog_le : Real.log (1 + k) ≤ k := log_one_add_le (by linarith [hkIcc.1])
        have hmul_ge : (1 - 2 * k) * k ≤ (1 - 2 * k) * Real.log (1 + k) :=
          mul_le_mul_of_nonpos_left hlog_le (by linarith)
        nlinarith [hkIcc.1, hkIcc.2]
  have hgap : (betheIntegrand 1 - betheIntegrand 0) / 128 = Real.log 2 / 1024 := by
    unfold betheIntegrand
    norm_num
    ring
  rcases real_log_two_tight_bounds with ⟨hl1, hl2⟩
  refine ⟨hmono, hgap, ?_, ?_⟩ <;> rw [hgap] <;> linarith

/-! ## Pillar 2: Dec 2024 Five-Loop `Set V` Resolution & `5.5σ` Rb–Cs Impossibility -/

/-- **Dec 2024 Five-Loop `Set V` Resolution (`AHHN2024` vs `Volkov2019` vs `AHKN2020`)**:
Certifies `[6.703, 6.883] ⊆ [6.672, 6.928]`, strict disjointness from `[7.464, 7.744]`,
and exact milli-unit separation gaps `581` and `536`. -/
theorem setV_ahhn2024_resolves_volkov_tension :
    Icc ((6703 : ℝ) / 1000) (6883 / 1000) ⊆ Icc (6672 / 1000) (6928 / 1000) ∧
    Disjoint (Icc ((6672 : ℝ) / 1000) (6928 / 1000)) (Icc (7464 / 1000) (7744 / 1000)) ∧
    (7464 - 6883 : ℕ) = 581 ∧
    (7464 - 6928 : ℕ) = 536 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    linarith [hx1.2, hx2.1]

/-- **Certified Five-Loop Shift Bound Across `[5.5, 8.0]`**:
For every `α⁻¹ ∈ [137.0359990, 137.0359993]` and `A10, B10 ∈ [5.5, 8.0]`,
`|(A10 - B10) (α / π)^5| < 1.7 × 10^-13` (`= 17 / 10^14`). -/
theorem fifth_loop_shift_bound_on_box
    {αInv A10 B10 : ℝ}
    (hα : αInv ∈ Icc ((1370359990 : ℝ) / 10000000) (1370359993 / 10000000))
    (hA : A10 ∈ Icc ((11 : ℝ) / 2) 8)
    (hB : B10 ∈ Icc ((11 : ℝ) / 2) 8) :
    |(A10 - B10) * (1 / (αInv * Real.pi)) ^ 5| < (17 : ℝ) / 10 ^ 14 := by
  rcases pi_enclosure_d6 with ⟨hpi1, _hpi2⟩
  have hprod_gt : (430511 : ℝ) / 1000 < αInv * Real.pi := by
    have hαpos : 0 < αInv := by linarith [hα.1]
    have h1 : (1370359990 : ℝ) / 10000000 * ((3141592 : ℝ) / 1000000) ≤ αInv * Real.pi :=
      mul_le_mul hα.1 hpi1 (by norm_num) hαpos.le
    linarith [show (430511 : ℝ) / 1000 < (1370359990 : ℝ) / 10000000 * ((3141592 : ℝ) / 1000000) by norm_num]
  have hx_pos : 0 < 1 / (αInv * Real.pi) := one_div_pos.mpr (by linarith)
  have hx_lt : 1 / (αInv * Real.pi) < (1000 : ℝ) / 430511 :=
    one_div_lt_one_div_of_lt (by norm_num) hprod_gt |> fun h => by simpa using h
  have hx5_le : (1 / (αInv * Real.pi)) ^ 5 ≤ ((1000 : ℝ) / 430511) ^ 5 :=
    pow_le_pow_left₀ hx_pos.le hx_lt.le 5
  have hx5_bound : ((1000 : ℝ) / 430511) ^ 5 < (67621 : ℝ) / 10 ^ 18 := by norm_num
  have hspan : |A10 - B10| ≤ (5 : ℝ) / 2 := by
    rw [abs_le]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  rw [abs_mul, abs_of_pos (pow_pos hx_pos 5)]
  calc
    |A10 - B10| * (1 / (αInv * Real.pi)) ^ 5
      ≤ ((5 : ℝ) / 2) * ((1000 : ℝ) / 430511) ^ 5 :=
        mul_le_mul hspan hx5_le (pow_nonneg hx_pos.le 5) (by norm_num)
    _ < ((5 : ℝ) / 2) * ((67621 : ℝ) / 10 ^ 18) := by nlinarith
    _ < (17 : ℝ) / 10 ^ 14 := by norm_num

/-- **Rb–Cs `5.5σ` Recoil Tension & Five-Loop QED Impossibility Theorem**:
Certifies `(α_Rb⁻¹ - α_Cs⁻¹)^2 / (σ_Rb^2 + σ_Cs^2) = 512 / 17 > 5.48^2` and proves that any fifth-loop
coefficient shift `ΔA10` shifting `|ΔA10| (α_Rb / π)^5` across the Rb–Cs `Δa_e` gap (`≥ 1.351945 × 10^-12`
centrally, `≥ 1.221945 × 10^-12` after subtracting Fan 2023's `0.13 × 10^-12` uncertainty) must satisfy
`1000 * |ΔA10| > 18070 > 17000` (`|ΔA10| > 18 > 17`, and `1000 * |ΔA10| > 19990` centrally — `> 140σ` of `AHHN2024`). -/
theorem rb_cs_five_point_five_sigma_and_loop5_impossibility :
    (((137035999206 : ℝ) - 137035999046) ^ 2) / (11 ^ 2 + 27 ^ 2) = (512 : ℝ) / 17 ∧
    ((548 : ℝ) / 100) ^ 2 < (512 : ℝ) / 17 ∧
    (∀ ΔA10 : ℝ,
      (1221945 : ℝ) / 10 ^ 18 ≤ |ΔA10| * (1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi)) ^ 5 →
      (18070 : ℝ) < 1000 * |ΔA10| ∧ (18 : ℝ) < |ΔA10| ∧ 140 * ((1281 : ℝ) / 10000) < |ΔA10|) ∧
    (∀ ΔA10 : ℝ,
      (1351945 : ℝ) / 10 ^ 18 ≤ |ΔA10| * (1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi)) ^ 5 →
      (19990 : ℝ) <
        1000 * |ΔA10|) := by
  rcases pi_enclosure_d6 with ⟨hpi1, _hpi2⟩
  have hprod_gt : (430511 : ℝ) / 1000 < ((137035999206 : ℝ) / 10 ^ 9) * Real.pi := by
    have h1 : ((137035999206 : ℝ) / 10 ^ 9) * ((3141592 : ℝ) / 1000000) ≤
        ((137035999206 : ℝ) / 10 ^ 9) * Real.pi :=
      mul_le_mul_of_nonneg_left hpi1 (by norm_num)
    linarith [show (430511 : ℝ) / 1000 < ((137035999206 : ℝ) / 10 ^ 9) * ((3141592 : ℝ) / 1000000) by norm_num]
  have hx_pos : 0 < 1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi) :=
    one_div_pos.mpr (by linarith)
  have hx_lt : 1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi) < (1000 : ℝ) / 430511 :=
    one_div_lt_one_div_of_lt (by norm_num) hprod_gt |> fun h => by simpa using h
  have hx5_lt : (1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi)) ^ 5 < (67621 : ℝ) / 10 ^ 18 := by
    have hle := pow_le_pow_left₀ hx_pos.le hx_lt.le 5
    have hnum : ((1000 : ℝ) / 430511) ^ 5 < (67621 : ℝ) / 10 ^ 18 := by norm_num
    exact lt_of_le_of_lt hle hnum
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro ΔA10 hgap
    have habs_pos : 0 < |ΔA10| := by
      by_contra hle0
      rw [not_lt] at hle0
      have h0 : |ΔA10| = 0 := le_antisymm hle0 (abs_nonneg ΔA10)
      rw [h0, zero_mul] at hgap
      norm_num at hgap
    have hmul_lt : |ΔA10| * (1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi)) ^ 5 <
        |ΔA10| * ((67621 : ℝ) / 10 ^ 18) :=
      mul_lt_mul_of_pos_left hx5_lt habs_pos
    have hcomb : (1221945 : ℝ) / 10 ^ 18 < |ΔA10| * ((67621 : ℝ) / 10 ^ 18) :=
      lt_of_le_of_lt hgap hmul_lt
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro ΔA10 hgap
    have habs_pos : 0 < |ΔA10| := by
      by_contra hle0
      rw [not_lt] at hle0
      have h0 : |ΔA10| = 0 := le_antisymm hle0 (abs_nonneg ΔA10)
      rw [h0, zero_mul] at hgap
      norm_num at hgap
    have hmul_lt : |ΔA10| * (1 / (((137035999206 : ℝ) / 10 ^ 9) * Real.pi)) ^ 5 <
        |ΔA10| * ((67621 : ℝ) / 10 ^ 18) :=
      mul_lt_mul_of_pos_left hx5_lt habs_pos
    have hcomb : (1351945 : ℝ) / 10 ^ 18 < |ΔA10| * ((67621 : ℝ) / 10 ^ 18) :=
      lt_of_le_of_lt hgap hmul_lt
    linarith

/-! ## Pillar 3: The `9σ` Helium `2 ^3S_1` Anomaly Exclusion & Dichotomy Theorems -/

/-- Discrete Hylleraas coalescence control sum (`0` for spin-triplet orthohelium, `15152` for spin-singlet parahelium). -/
def pauliCoalescenceGridSum (symMode : Bool) : ℕ :=
  (List.range 8).foldl (fun acc idx =>
    let r : ℤ := (idx : ℤ) + 1
    let phi1 : ℤ := 10 - r
    let phi2 : ℤ := 2 * r - 5
    let amp : ℤ := if symMode then phi1 * phi2 + phi1 * phi2 else phi1 * phi2 - phi1 * phi2
    acc + amp.natAbs ^ 2) 0

/-- **Exact Pauli Spin-Triplet Two-Electron Coalescence Vanishing**:
Every spatially antisymmetric `2 ^3S_1` wavefunction `ψ(r_1, r_2) = -ψ(r_2, r_1)` vanishes identically
on the electron–electron coalescence diagonal `r_1 = r_2` (`ψ(r, r) = 0` and `∫ (ψ(r, r))^2 dμ = 0`),
whereas the sighted spatially symmetric `2 ^1S_0` parahelium grid control evaluates to `15152 > 0`. -/
theorem pauli_triplet_coalescence_vanishing
    {R : Type*} [MeasurableSpace R] (μ : Measure R)
    (ψ : R → R → ℝ)
    (hAnti : ∀ r1 r2 : R, ψ r1 r2 = -ψ r2 r1) :
    (∀ r : R, ψ r r = 0) ∧
    (∫ r : R, (ψ r r) ^ 2 ∂μ = 0) ∧
    pauliCoalescenceGridSum false = 0 ∧
    pauliCoalescenceGridSum true = 15152 := by
  have hdiag : ∀ r : R, ψ r r = 0 := by
    intro r
    have h := hAnti r r
    linarith
  refine ⟨hdiag, ?_, by decide, by decide⟩
  simp [hdiag]

/-- **Isotope Nuclear-Charge-Radius Exclusion (`^3He` vs `^4He` + CREMA Muonic Radii)**:
Certifies both `> 9.1σ` pulls (`4.772^2 / 0.520^2 > 83`, `4.820^2 / (0.520^2 + 0.081^2) > 83`),
the CREMA fractional nuclear-charge-radius jump `(r_h^2 - r_α^2) / r_α^2 ≥ 37 / 100`,
and proves that any finite-size shift `δE_FS(A) = κ_FS r_A^2` respecting `|δE_FS(^3He) - δE_FS(^4He)| ≤ δ_iso`
(`δ_iso = 0.0048 MHz ≤ 0.0100 MHz`) satisfies `|δE_FS(^4He)| < 0.013 MHz` centrally and `< 0.028 MHz` at the `10 kHz` ceiling. -/
theorem helium_isotope_nuclear_radius_exclusion :
    (83 : ℝ) * (520 ^ 2) < 4772 ^ 2 ∧
    (83 : ℝ) * (520 ^ 2 + 81 ^ 2) < 4820 ^ 2 ∧
    ((37 : ℝ) / 100) * ((167907 : ℝ) / 100000) ^ 2 < (10605 : ℝ) / 10000 ∧
    (∀ κ r4Sq r3Sq : ℝ,
      0 < r4Sq →
      (37 : ℝ) / 100 ≤ (r3Sq - r4Sq) / r4Sq →
      |κ * r3Sq - κ * r4Sq| ≤ (48 : ℝ) / 10000 →
      |κ * r4Sq| < (13 : ℝ) / 1000) ∧
    (∀ κ r4Sq r3Sq : ℝ,
      0 < r4Sq →
      (37 : ℝ) / 100 ≤ (r3Sq - r4Sq) / r4Sq →
      |κ * r3Sq - κ * r4Sq| ≤ (100 : ℝ) / 10000 →
      |κ * r4Sq| < (28 : ℝ) / 1000 ∧ |κ * r4Sq| < (4772 : ℝ) / 10000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro κ r4Sq r3Sq hr4 hcrema hiso
    have hdiff_ge : ((37 : ℝ) / 100) * r4Sq ≤ r3Sq - r4Sq := (le_div_iff₀ hr4).mp hcrema
    have hdiff_pos : 0 < r3Sq - r4Sq := by linarith [ show (0 : ℝ) < (37 / 100) * r4Sq by positivity ]
    have hfac : |κ * r3Sq - κ * r4Sq| = |κ| * (r3Sq - r4Sq) := by
      have : κ * r3Sq - κ * r4Sq = κ * (r3Sq - r4Sq) := by ring
      rw [this, abs_mul, abs_of_pos hdiff_pos]
    rw [hfac] at hiso
    have hle1 : |κ| * (((37 : ℝ) / 100) * r4Sq) ≤ |κ| * (r3Sq - r4Sq) :=
      mul_le_mul_of_nonneg_left hdiff_ge (abs_nonneg κ)
    have hkr4 : |κ * r4Sq| = |κ| * r4Sq := by rw [abs_mul, abs_of_pos hr4]
    rw [hkr4]
    linarith
  · intro κ r4Sq r3Sq hr4 hcrema hiso
    have hdiff_ge : ((37 : ℝ) / 100) * r4Sq ≤ r3Sq - r4Sq := (le_div_iff₀ hr4).mp hcrema
    have hdiff_pos : 0 < r3Sq - r4Sq := by linarith [ show (0 : ℝ) < (37 / 100) * r4Sq by positivity ]
    have hfac : |κ * r3Sq - κ * r4Sq| = |κ| * (r3Sq - r4Sq) := by
      have : κ * r3Sq - κ * r4Sq = κ * (r3Sq - r4Sq) := by ring
      rw [this, abs_mul, abs_of_pos hdiff_pos]
    rw [hfac] at hiso
    have hle1 : |κ| * (((37 : ℝ) / 100) * r4Sq) ≤ |κ| * (r3Sq - r4Sq) :=
      mul_le_mul_of_nonneg_left hdiff_ge (abs_nonneg κ)
    have hkr4 : |κ * r4Sq| = |κ| * r4Sq := by rw [abs_mul, abs_of_pos hr4]
    rw [hkr4]
    constructor <;> linarith

/-- Characteristic atomic `α^7 m_e c^2 / h = 2 c R_∞ α^5` frequency scale (in MHz). -/
def heliumAlpha7Scale (cRyd αInv : ℝ) : ℝ :=
  2 * cRyd * (1 / αInv) ^ 5

/-- Screened `Z = 2` two-loop radiative `α^8 m` hydrogenic `1s`-core ceiling
`20 * (64 α / π^2) * E_{α^7} = 1280 * E_{α^7} / (α⁻¹ π^2)` (in MHz). -/
def heliumAlpha8CoreBound (cRyd αInv : ℝ) : ℝ :=
  1280 * heliumAlpha7Scale cRyd αInv * (1 / (αInv * Real.pi ^ 2))

/-- **Helium `2 ^3S_1` `E_{α^7}` Scale, `α^8 m` Core Screening Exclusion & Exhaustive `Law 18` Dichotomy**:
Across the full CODATA/Rb/Cs `c R_∞` and `α⁻¹` boxes:
1. `E_{α^7} ∈ (0.136154398, 0.136154400) MHz ⊂ [0.136154, 0.136155] MHz`,
2. `0.4772 / E_{α^7} ∈ (3.50484, 3.50485) ⊂ [3.504, 3.505]`,
3. `heliumAlpha8CoreBound cRyd αInv < 0.140 MHz < 0.150 MHz`,
4. For every decomposition `0.4772 = δE_core8 + δE_Bethe7 + δE_nonQED` with `|δE_core8| ≤ heliumAlpha8CoreBound cRyd αInv`,
   `0.320 < |δE_Bethe7| + |δE_nonQED|`, so `δE_nonQED = 0 → 0.320 < |δE_Bethe7|`, and unconditionally
   **either** `0.052 < |δE_Bethe7|` **or** `0.268 < |δE_nonQED|`. -/
theorem helium_alpha7_scale_and_alpha8_impossibility_dichotomy
    {cRyd αInv : ℝ}
    (hc : cRyd ∈ Icc (((32898419602500 : ℝ) - 36) / 10000) (((32898419602500 : ℝ) + 36) / 10000))
    (hα : αInv ∈ Icc ((137035999046 : ℝ) / 10 ^ 9) (137035999206 / 10 ^ 9)) :
    (136154398 : ℝ) / 10 ^ 9 < heliumAlpha7Scale cRyd αInv ∧
    heliumAlpha7Scale cRyd αInv < (136154400 : ℝ) / 10 ^ 9 ∧
    (350484 : ℝ) / 100000 < ((4772 : ℝ) / 10000) / heliumAlpha7Scale cRyd αInv ∧
    ((4772 : ℝ) / 10000) / heliumAlpha7Scale cRyd αInv < (350485 : ℝ) / 100000 ∧
    heliumAlpha8CoreBound cRyd αInv < (140 : ℝ) / 1000 ∧
    (∀ δE_core8 δE_Bethe7 δE_nonQED : ℝ,
      |δE_core8| ≤ heliumAlpha8CoreBound cRyd αInv →
      δE_core8 + δE_Bethe7 + δE_nonQED = (4772 : ℝ) / 10000 →
      (320 : ℝ) / 1000 < |δE_Bethe7| + |δE_nonQED| ∧
      (δE_nonQED = 0 → (320 : ℝ) / 1000 < |δE_Bethe7|) ∧
      ((52 : ℝ) / 1000 < |δE_Bethe7| ∨ (268 : ℝ) / 1000 < |δE_nonQED|)) := by
  have hαpos : 0 < αInv := by linarith [hα.1]
  have hcpos : 0 < cRyd := by linarith [hc.1]
  have hinv_lo : (10 ^ 9 : ℝ) / 137035999206 ≤ 1 / αInv := by
    have := one_div_le_one_div_of_le hαpos hα.2
    simpa using this
  have hinv_hi : 1 / αInv ≤ (10 ^ 9 : ℝ) / 137035999046 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (137035999046 : ℝ) / 10 ^ 9) hα.1
    simpa using this
  have hpow_lo : ((10 ^ 9 : ℝ) / 137035999206) ^ 5 ≤ (1 / αInv) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hinv_lo 5
  have hpow_hi : (1 / αInv) ^ 5 ≤ ((10 ^ 9 : ℝ) / 137035999046) ^ 5 :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hαpos.le) hinv_hi 5
  have hea7_lo : (136154398 : ℝ) / 10 ^ 9 < heliumAlpha7Scale cRyd αInv := by
    unfold heliumAlpha7Scale
    have hm1 : 2 * (((32898419602500 : ℝ) - 36) / 10000) ≤ 2 * cRyd := by linarith [hc.1]
    have hm2 : 2 * (((32898419602500 : ℝ) - 36) / 10000) * ((10 ^ 9 : ℝ) / 137035999206) ^ 5 ≤
        (2 * cRyd) * (1 / αInv) ^ 5 :=
      mul_le_mul hm1 hpow_lo (by positivity) (by linarith)
    have hnum : (136154398 : ℝ) / 10 ^ 9 <
        2 * (((32898419602500 : ℝ) - 36) / 10000) * ((10 ^ 9 : ℝ) / 137035999206) ^ 5 := by norm_num
    exact lt_of_lt_of_le hnum hm2
  have hea7_hi : heliumAlpha7Scale cRyd αInv < (136154400 : ℝ) / 10 ^ 9 := by
    unfold heliumAlpha7Scale
    have hm1 : 2 * cRyd ≤ 2 * (((32898419602500 : ℝ) + 36) / 10000) := by linarith [hc.2]
    have hm2 : (2 * cRyd) * (1 / αInv) ^ 5 ≤
        2 * (((32898419602500 : ℝ) + 36) / 10000) * ((10 ^ 9 : ℝ) / 137035999046) ^ 5 :=
      mul_le_mul hm1 hpow_hi (pow_nonneg (one_div_nonneg.mpr hαpos.le) 5) (by norm_num)
    have hnum : 2 * (((32898419602500 : ℝ) + 36) / 10000) * ((10 ^ 9 : ℝ) / 137035999046) ^ 5 <
        (136154400 : ℝ) / 10 ^ 9 := by norm_num
    exact lt_of_le_of_lt hm2 hnum
  have hea7_pos : 0 < heliumAlpha7Scale cRyd αInv := by linarith
  have hrat_lo : (350484 : ℝ) / 100000 < ((4772 : ℝ) / 10000) / heliumAlpha7Scale cRyd αInv := by
    rw [lt_div_iff₀ hea7_pos]
    linarith [show ((350484 : ℝ) / 100000) * ((136154400 : ℝ) / 10 ^ 9) < (4772 : ℝ) / 10000 by norm_num,
      mul_lt_mul_of_pos_left hea7_hi (by norm_num : (0 : ℝ) < (350484 : ℝ) / 100000)]
  have hrat_hi : ((4772 : ℝ) / 10000) / heliumAlpha7Scale cRyd αInv < (350485 : ℝ) / 100000 := by
    rw [div_lt_iff₀ hea7_pos]
    linarith [show (4772 : ℝ) / 10000 < ((350485 : ℝ) / 100000) * ((136154398 : ℝ) / 10 ^ 9) by norm_num,
      mul_lt_mul_of_pos_left hea7_lo (by norm_num : (0 : ℝ) < (350485 : ℝ) / 100000)]
  rcases pi_enclosure_d6 with ⟨hpi1, _hpi2⟩
  have hcore_lt : heliumAlpha8CoreBound cRyd αInv < (140 : ℝ) / 1000 := by
    unfold heliumAlpha8CoreBound
    have hpi2_ge : ((3141592 : ℝ) / 1000000) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpi1 2
    have hden_gt : (135249 : ℝ) / 100 < αInv * Real.pi ^ 2 := by
      have hm := mul_le_mul hα.1 hpi2_ge (by norm_num) hαpos.le
      linarith [show (135249 : ℝ) / 100 < ((137035999046 : ℝ) / 10 ^ 9) * ((3141592 : ℝ) / 1000000) ^ 2 by norm_num]
    have hrec_lt : 1 / (αInv * Real.pi ^ 2) < (100 : ℝ) / 135249 :=
      one_div_lt_one_div_of_lt (by norm_num) hden_gt |> fun h => by simpa using h
    have hm1 : 1280 * heliumAlpha7Scale cRyd αInv < 1280 * ((136154400 : ℝ) / 10 ^ 9) := by linarith
    have hm2 : (1280 * heliumAlpha7Scale cRyd αInv) * (1 / (αInv * Real.pi ^ 2)) ≤
        (1280 * ((136154400 : ℝ) / 10 ^ 9)) * ((100 : ℝ) / 135249) :=
      mul_le_mul hm1.le hrec_lt.le (one_div_nonneg.mpr (by linarith)) (by norm_num)
    linarith [show (1280 * ((136154400 : ℝ) / 10 ^ 9)) * ((100 : ℝ) / 135249) < (140 : ℝ) / 1000 by norm_num]
  refine ⟨hea7_lo, hea7_hi, hrat_lo, hrat_hi, hcore_lt, ?_⟩
  intro δE_core8 δE_Bethe7 δE_nonQED hcore hsum
  have hcore_le : δE_core8 ≤ |δE_core8| := le_abs_self δE_core8
  have hrem_ge : (4772 : ℝ) / 10000 - (140 : ℝ) / 1000 < δE_Bethe7 + δE_nonQED := by linarith
  have htri : δE_Bethe7 + δE_nonQED ≤ |δE_Bethe7| + |δE_nonQED| :=
    add_le_add (le_abs_self δE_Bethe7) (le_abs_self δE_nonQED)
  have hsum_gt : (320 : ℝ) / 1000 < |δE_Bethe7| + |δE_nonQED| := by linarith
  refine ⟨hsum_gt, ?_, ?_⟩
  · intro h0
    rw [h0, abs_zero, add_zero] at hsum_gt
    exact hsum_gt
  · by_cases hB : (52 : ℝ) / 1000 < |δE_Bethe7|
    · exact Or.inl hB
    · rw [not_lt] at hB
      exact Or.inr (by linarith)

-- Explicit `#print axioms` audit across all 15 exported theorems of `QEDHeliumAnomaly`
#print axioms Aperanton.QEDHeliumAnomaly.quenchedPairings_table
#print axioms Aperanton.QEDHeliumAnomaly.quenched1PISelfEnergy_table
#print axioms Aperanton.QEDHeliumAnomaly.quenched1PIVertex_setV_eq_6354
#print axioms Aperanton.QEDHeliumAnomaly.schwinger_one_loop_integral_exact
#print axioms Aperanton.QEDHeliumAnomaly.bethe_log_model_integral_closed_form
#print axioms Aperanton.QEDHeliumAnomaly.real_log_two_tight_bounds
#print axioms Aperanton.QEDHeliumAnomaly.bethe_log_model_dyadic_enclosure_one
#print axioms Aperanton.QEDHeliumAnomaly.bethe_log_model_dyadic_enclosure_three
#print axioms Aperanton.QEDHeliumAnomaly.bethe_log_integrand_monotoneOn_unit
#print axioms Aperanton.QEDHeliumAnomaly.setV_ahhn2024_resolves_volkov_tension
#print axioms Aperanton.QEDHeliumAnomaly.fifth_loop_shift_bound_on_box
#print axioms Aperanton.QEDHeliumAnomaly.rb_cs_five_point_five_sigma_and_loop5_impossibility
#print axioms Aperanton.QEDHeliumAnomaly.pauli_triplet_coalescence_vanishing
#print axioms Aperanton.QEDHeliumAnomaly.helium_isotope_nuclear_radius_exclusion
#print axioms Aperanton.QEDHeliumAnomaly.helium_alpha7_scale_and_alpha8_impossibility_dichotomy

end Aperanton.QEDHeliumAnomaly
