/-
  Aperanton/SwapDefectSpine.lean — ΙΣΟΤΡΟΠΙΑ (`isotropia` / `istr_`):
    Zero-Sorry Lean 4 Formalization of the Abstract §69 Swap-Defect Spine:
      (H1), (H2) ⟹ Theorem A, Theorem B, Theorem B♯, Lemma 1, Lemma 2, Lemma 3,
      the 4D 7-Line Doubling Recursion, Theorem G' Remainder Assembly,
      exact real rate bound 13/80 ≤ log(80/68), and Uniform Physical Mass Gap Transfer
      into `Aperanton.Scaling` / `Aperanton.PhysicalGapAlong` along a_m = 13^(-m) a_UV.

  Serves: `DOCS/III-ISOTROPIA-THE-CONTINUUM-ISOTROPY.md`, `STDLIB/scripts/isotropia_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Mathlib
import Aperanton.Scaling

open Finset Filter Topology

namespace SwapDefectSpine

/-! ## Section 1. Spectral Positivity `(H1)` and `Theorem A` (`69.3`) -/

/-- Finite nonnegative spectral ratios satisfy `∑ x_k^2 ≤ (∑ x_k)^2`, supplying `(H1)`'s Cauchy step. -/
theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ k ∈ s, 0 ≤ x k) :
    (∑ k ∈ s, (x k) ^ 2) ≤ (∑ k ∈ s, x k) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [sum_cons, sum_cons]
    have ha : 0 ≤ x a := hx a (mem_cons_self a t)
    have ht : ∀ k ∈ t, 0 ≤ x k := fun k hk => hx k (mem_cons_of_mem hk)
    have hsum_nonneg : 0 ≤ ∑ k ∈ t, x k := sum_nonneg ht
    have hmul : 0 ≤ 2 * x a * (∑ k ∈ t, x k) := by positivity
    have hih := ih ht
    nlinarith

/-- Finite spectral ratios in `[0, 1]` satisfy `∑ x_k^2 ≤ ∑ x_k`, supplying `(H1)`'s monotonicity step. -/
theorem sum_sq_le_sum_of_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ k ∈ s, 0 ≤ x k) (hx1 : ∀ k ∈ s, x k ≤ 1) :
    (∑ k ∈ s, (x k) ^ 2) ≤ ∑ k ∈ s, x k := by
  refine sum_le_sum fun k hk => ?_
  have h0 := hx0 k hk
  have h1 := hx1 k hk
  nlinarith

/-- Normalized swap defect `D(t) = 2 log(1 + r_t) - log(1 + r_{2t})`. -/
noncomputable def swapDefect (r_t r_2t : ℝ) : ℝ :=
  2 * Real.log (1 + r_t) - Real.log (1 + r_2t)

/-- Vacuum eigenvalue `λ_0 > 0` cancels identically out of `2 log Z(t) - log Z(2t)`. -/
theorem swapDefect_vacuum_cancel (lam0 : ℝ) (hlam0 : 0 < lam0) (t : ℕ)
    (r_t r_2t : ℝ) (hr_t : 0 ≤ r_t) (hr_2t : 0 ≤ r_2t) :
    2 * Real.log (lam0 ^ t * (1 + r_t)) - Real.log (lam0 ^ (2 * t) * (1 + r_2t)) =
      swapDefect r_t r_2t := by
  have h1 : 0 < lam0 ^ t := pow_pos hlam0 t
  have h2 : 0 < lam0 ^ (2 * t) := pow_pos hlam0 (2 * t)
  have h3 : 0 < 1 + r_t := by linarith
  have h4 : 0 < 1 + r_2t := by linarith
  rw [Real.log_mul h1.ne' h3.ne', Real.log_mul h2.ne' h4.ne',
      Real.log_pow, Real.log_pow, swapDefect]
  push_cast
  ring

/-- Exact exponential form `exp(D(t)) = (1 + r_t)^2 / (1 + r_{2t})`. -/
theorem exp_swapDefect (r_t r_2t : ℝ) (hr_t : 0 ≤ r_t) (hr_2t : 0 ≤ r_2t) :
    Real.exp (swapDefect r_t r_2t) = (1 + r_t) ^ 2 / (1 + r_2t) := by
  have h1 : 0 < 1 + r_t := by linarith
  have h2 : 0 < 1 + r_2t := by linarith
  unfold swapDefect
  rw [Real.exp_sub, Real.exp_log h2]
  have hexp2 : Real.exp (2 * Real.log (1 + r_t)) = (1 + r_t) ^ 2 := by
    have hmul : 2 * Real.log (1 + r_t) = Real.log (1 + r_t) + Real.log (1 + r_t) := by ring
    rw [hmul, Real.exp_add, Real.exp_log h1]
    ring
  rw [hexp2]

/-- `(H1)` spectral doubling data at a scale `t`. -/
structure H1Data where
  r_t : ℝ
  r_2t : ℝ
  r_4t : ℝ
  hr_t : 0 ≤ r_t
  hr_2t : 0 ≤ r_2t
  hr_4t : 0 ≤ r_4t
  hle_mono : r_2t ≤ r_t
  hle_sq : r_2t ≤ r_t ^ 2

/-- `Theorem A` (`69.3`): Under `(H1)`, `0 ≤ D(t)`, `1 + r_t ≤ exp(D(t)) ≤ (1 + r_t)^2`, and `r_t ≤ exp(D(t)) - 1`. -/
theorem theorem_A (h : H1Data) :
    0 ≤ swapDefect h.r_t h.r_2t ∧
    1 + h.r_t ≤ Real.exp (swapDefect h.r_t h.r_2t) ∧
    Real.exp (swapDefect h.r_t h.r_2t) ≤ (1 + h.r_t) ^ 2 ∧
    h.r_t ≤ Real.exp (swapDefect h.r_t h.r_2t) - 1 := by
  have h1 : 0 < 1 + h.r_t := by linarith [h.hr_t]
  have h2 : 0 < 1 + h.r_2t := by linarith [h.hr_2t]
  have hexp := exp_swapDefect h.r_t h.r_2t h.hr_t h.hr_2t
  have hlow : 1 + h.r_t ≤ (1 + h.r_t) ^ 2 / (1 + h.r_2t) := by
    rw [le_div_iff₀ h2]
    nlinarith [h.hle_mono, h.hr_t]
  have hhigh : (1 + h.r_t) ^ 2 / (1 + h.r_2t) ≤ (1 + h.r_t) ^ 2 := by
    rw [div_le_iff₀ h2]
    nlinarith [h.hr_2t, sq_nonneg (1 + h.r_t)]
  have hD_nonneg : 0 ≤ swapDefect h.r_t h.r_2t := by
    have hone : (1 : ℝ) ≤ Real.exp (swapDefect h.r_t h.r_2t) := by
      linarith [h.hr_t, hexp]
    exact Real.log_nonneg hone |>.trans_eq (Real.log_exp _)
  refine ⟨hD_nonneg, ?_, ?_, ?_⟩
  · linarith [hexp]
  · linarith [hexp]
  · linarith [hexp]

/-- `Theorem A` Spectral Gap Lower Bound (`69.3`): If `q^t ≤ r_t` (`0 < q`) and `D(t) < log 2`,
    then `-log(exp(D(t)) - 1) / t ≤ -log q`. -/
theorem theorem_A_gap (h : H1Data) {q : ℝ} {t : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hqt : q ^ t ≤ h.r_t) :
    -Real.log (Real.exp (swapDefect h.r_t h.r_2t) - 1) / (t : ℝ) ≤ -Real.log q := by
  have hA := (theorem_A h).2.2.2
  have hqt_pos : 0 < q ^ t := pow_pos hq t
  have heta_ge : q ^ t ≤ Real.exp (swapDefect h.r_t h.r_2t) - 1 := le_trans hqt hA
  have hlog : Real.log (q ^ t) ≤ Real.log (Real.exp (swapDefect h.r_t h.r_2t) - 1) :=
    Real.log_le_log hqt_pos heta_ge
  rw [Real.log_pow] at hlog
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [div_le_iff₀ htR]
  linarith

/-! ## Section 2. `Theorem B` and `Theorem B♯` (`69.3`) -/

/-- Coarse quadratic doubling map `B(x) = 2 log(1 + (e^x - 1)^2)`. -/
noncomputable def B_map (x : ℝ) : ℝ :=
  2 * Real.log (1 + (Real.exp x - 1) ^ 2)

/-- Sharp inverse-rational map `ψ(y) = y / (1 + √(1 - y^2))`. -/
noncomputable def psi (y : ℝ) : ℝ :=
  y / (1 + Real.sqrt (1 - y ^ 2))

/-- Sharp doubling map `B♯(x) = 2 log(1 + ψ(e^x - 1)^2)`. -/
noncomputable def B_sharp (x : ℝ) : ℝ :=
  2 * Real.log (1 + (psi (Real.exp x - 1)) ^ 2)

theorem B_sharp_nonneg (x : ℝ) : 0 ≤ B_sharp x := by
  unfold B_sharp
  have h1 : (1 : ℝ) ≤ 1 + (psi (Real.exp x - 1)) ^ 2 := by
    linarith [sq_nonneg (psi (Real.exp x - 1))]
  have hlog : 0 ≤ Real.log (1 + (psi (Real.exp x - 1)) ^ 2) := Real.log_nonneg h1
  linarith

/-- `Theorem B` (`69.3`): `D(2t) ≤ B(D(t))` unconditionally under `(H1)`. -/
theorem theorem_B (h : H1Data) :
    swapDefect h.r_2t h.r_4t ≤ B_map (swapDefect h.r_t h.r_2t) := by
  have hA := (theorem_A h).2.2.2
  have hsq : h.r_2t ≤ (Real.exp (swapDefect h.r_t h.r_2t) - 1) ^ 2 := by
    have hrt2 : h.r_t ^ 2 ≤ (Real.exp (swapDefect h.r_t h.r_2t) - 1) ^ 2 :=
      pow_le_pow_left₀ h.hr_t hA 2
    exact le_trans h.hle_sq hrt2
  have hlog1 : 0 ≤ Real.log (1 + h.r_4t) :=
    Real.log_nonneg (by linarith [h.hr_4t])
  have hlog2 : Real.log (1 + h.r_2t) ≤ Real.log (1 + (Real.exp (swapDefect h.r_t h.r_2t) - 1) ^ 2) :=
    Real.log_le_log (by linarith [h.hr_2t]) (by linarith)
  change 2 * Real.log (1 + h.r_2t) - Real.log (1 + h.r_4t) ≤
    2 * Real.log (1 + (Real.exp (swapDefect h.r_t h.r_2t) - 1) ^ 2)
  linarith

theorem psi_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ psi y := by
  unfold psi
  exact div_nonneg hy (by positivity)

theorem psi_le_self {y : ℝ} (hy : 0 ≤ y) : psi y ≤ y := by
  unfold psi
  have hden : (1 : ℝ) ≤ 1 + Real.sqrt (1 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  exact div_le_self hy hden

theorem psi_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : psi y ≤ 1 :=
  le_trans (psi_le_self hy0) hy1

/-- Exact algebraic inversion `2 ψ(y) / (1 + ψ(y)^2) = y` for `y ∈ [0, 1]`. -/
theorem psi_quad_inv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (2 * psi y) / (1 + (psi y) ^ 2) = y := by
  unfold psi
  set s := Real.sqrt (1 - y ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos : 0 < 1 + s := by linarith
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden : (1 + s) ^ 2 + y ^ 2 = 2 * (1 + s) := by linear_combination hs_sq
  have hden_ne : 1 + (y / (1 + s)) ^ 2 ≠ 0 := by positivity
  field_simp [hs_pos.ne']
  linear_combination -y * hs_sq

/-- Strict order reflection of `r ↦ 2r / (1 + r^2)` on `[0, 1)` vs `[0, 1]`. -/
theorem le_of_quad_frac_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : (2 * a) / (1 + a ^ 2) ≤ (2 * b) / (1 + b ^ 2)) : a ≤ b := by
  have hda : 0 < 1 + a ^ 2 := by positivity
  have hdb : 0 < 1 + b ^ 2 := by positivity
  rw [div_le_div_iff₀ hda hdb] at h
  have hprod : 0 < 1 - a * b := by nlinarith
  have hdiff : 0 ≤ 2 * (b - a) * (1 - a * b) := by linarith
  nlinarith

/-- `Theorem B♯` (`69.3`): Under `(H1)` and `D(t) < log 2`, `r_t ≤ ψ(exp(D(t)) - 1)`,
    `D(2t) ≤ B♯(D(t))`, and `B♯(D(t)) ≤ B(D(t))`. -/
theorem theorem_B_sharp (h : H1Data) (hD : swapDefect h.r_t h.r_2t < Real.log 2) :
    h.r_t ≤ psi (Real.exp (swapDefect h.r_t h.r_2t) - 1) ∧
    swapDefect h.r_2t h.r_4t ≤ B_sharp (swapDefect h.r_t h.r_2t) ∧
    B_sharp (swapDefect h.r_t h.r_2t) ≤ B_map (swapDefect h.r_t h.r_2t) := by
  obtain ⟨hD0, h1r, _, _⟩ := theorem_A h
  set D := swapDefect h.r_t h.r_2t
  set η := Real.exp D - 1
  have hexp_lt2 : Real.exp D < 2 := by
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    linarith [Real.exp_lt_exp.mpr hD]
  have heta0 : 0 ≤ η := by linarith [Real.one_le_exp hD0]
  have heta1 : η < 1 := by linarith
  have hrt_lt1 : h.r_t < 1 := by linarith
  have hexp_eq := exp_swapDefect h.r_t h.r_2t h.hr_t h.hr_2t
  have hfrac_le_eta : (2 * h.r_t) / (1 + h.r_t ^ 2) ≤ η := by
    have hd1 : 0 < 1 + h.r_2t := by linarith [h.hr_2t]
    have hd2 : 0 < 1 + h.r_t ^ 2 := by positivity
    have hdiv : (1 + h.r_t) ^ 2 / (1 + h.r_t ^ 2) ≤ (1 + h.r_t) ^ 2 / (1 + h.r_2t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hd1 (by linarith [h.hle_sq])
    have hid : (1 + h.r_t) ^ 2 / (1 + h.r_t ^ 2) - 1 = (2 * h.r_t) / (1 + h.r_t ^ 2) := by
      field_simp [hd2.ne']
      ring
    have heta_def : η = (1 + h.r_t) ^ 2 / (1 + h.r_2t) - 1 := by
      change Real.exp D - 1 = _
      rw [hexp_eq]
    linarith
  have hpsi_inv := psi_quad_inv heta0 heta1.le
  have hrt_le_psi : h.r_t ≤ psi η := by
    apply le_of_quad_frac_le h.hr_t hrt_lt1 (psi_nonneg heta0) (psi_le_one heta0 heta1.le)
    rw [hpsi_inv]
    exact hfrac_le_eta
  have hr2t_le : h.r_2t ≤ (psi η) ^ 2 :=
    le_trans h.hle_sq (pow_le_pow_left₀ h.hr_t hrt_le_psi 2)
  have hlog_r4t : 0 ≤ Real.log (1 + h.r_4t) := Real.log_nonneg (by linarith [h.hr_4t])
  have hlog_bsharp : Real.log (1 + h.r_2t) ≤ Real.log (1 + (psi η) ^ 2) :=
    Real.log_le_log (by linarith [h.hr_2t]) (by linarith)
  have hpsi_sq_le : (psi η) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (psi_nonneg heta0) (psi_le_self heta0) 2
  have hlog_bmap : Real.log (1 + (psi η) ^ 2) ≤ Real.log (1 + η ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨hrt_le_psi, ?_, ?_⟩
  · unfold swapDefect B_sharp
    change 2 * Real.log (1 + h.r_2t) - Real.log (1 + h.r_4t) ≤ 2 * Real.log (1 + (psi η) ^ 2)
    linarith
  · unfold B_sharp B_map
    change 2 * Real.log (1 + (psi η) ^ 2) ≤ 2 * Real.log (1 + η ^ 2)
    linarith

/-- Monotonicity of `psi` on `[0, 1]`. -/
theorem psi_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) : psi a ≤ psi b := by
  by_cases ha1 : a = 1
  · have hb_eq : b = 1 := le_antisymm hb1 (ha1 ▸ hab)
    rw [ha1, hb_eq]
  · have ha_lt1 : a < 1 := lt_of_le_of_ne (le_trans hab hb1) ha1
    have hb0 : 0 ≤ b := le_trans ha0 hab
    apply le_of_quad_frac_le (psi_nonneg ha0) (lt_of_le_of_lt (psi_le_self ha0) ha_lt1)
      (psi_nonneg hb0) (psi_le_one hb0 hb1)
    rw [psi_quad_inv ha0 ha_lt1.le, psi_quad_inv hb0 hb1]
    exact hab

/-- Monotonicity of `B_sharp` on `[0, log 2]`. -/
theorem B_sharp_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ Real.log 2) :
    B_sharp x ≤ B_sharp y := by
  have hx_eta0 : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
  have hxy_eta : Real.exp x - 1 ≤ Real.exp y - 1 := by linarith [Real.exp_le_exp.mpr hxy]
  have hy_eta1 : Real.exp y - 1 ≤ 1 := by
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    linarith [Real.exp_le_exp.mpr hy2]
  have hpsi := psi_mono hx_eta0 hxy_eta hy_eta1
  have hsq : (psi (Real.exp x - 1)) ^ 2 ≤ (psi (Real.exp y - 1)) ^ 2 :=
    pow_le_pow_left₀ (psi_nonneg hx_eta0) hpsi 2
  unfold B_sharp
  have hpos_x : 0 < 1 + (psi (Real.exp x - 1)) ^ 2 := by positivity
  have hle_xy : 1 + (psi (Real.exp x - 1)) ^ 2 ≤ 1 + (psi (Real.exp y - 1)) ^ 2 := by linarith
  have hlog := Real.log_le_log hpos_x hle_xy
  linarith

/-! ## Section 3. `Lemma 1`, `Lemma 2`, `Lemma 3`, and the 4D 7-Line Recursion (`69.4`) -/

abbrev Box (d : ℕ) := Fin d → ℕ

def bump {d : ℕ} (s : Box d) (i : Fin d) (δ : ℕ) : Box d :=
  Function.update s i (s i + δ)

def dec {d : ℕ} (s : Box d) (i : Fin d) : Box d :=
  Function.update s i (s i - 1)

def boxDefect {d : ℕ} (g : Box d → ℝ) (i : Fin d) (s : Box d) : ℝ :=
  2 * g s - g (bump s i 1)

/-- `(H2)` Permutation Symmetry of Box Partition Functions (`69.4`). -/
def SymBox {d : ℕ} (g : Box d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (s : Box d), g (s ∘ σ) = g s

theorem bump_comm {d : ℕ} (s : Box d) {i j : Fin d} (hij : i ≠ j) (a b : ℕ) :
    bump (bump s i a) j b = bump (bump s j b) i a := by
  ext k
  unfold bump
  by_cases hki : k = i
  · subst hki
    simp [hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

theorem bump_dec_cancel {d : ℕ} (s : Box d) (i : Fin d) (hsi : 1 ≤ s i) :
    bump (dec s i) i 1 = s := by
  ext k
  unfold bump dec
  by_cases hki : k = i
  · subst hki
    simp
    omega
  · simp [hki]

theorem boxDefect_perm {d : ℕ} {g : Box d → ℝ} (hsym : SymBox g)
    (σ : Equiv.Perm (Fin d)) (i : Fin d) (s : Box d) :
    boxDefect g i (s ∘ σ) = boxDefect g (σ i) s := by
  unfold boxDefect
  have h1 : g (s ∘ σ) = g s := hsym σ s
  have h2 : bump (s ∘ σ) i 1 = (bump s (σ i) 1) ∘ σ := by
    ext k
    unfold bump Function.comp
    by_cases hk : k = i
    · subst hk; simp
    · have hσk : σ k ≠ σ i := fun heq => hk (σ.injective heq)
      simp [hk, hσk]
  rw [h1, h2, hsym σ (bump s (σ i) 1)]

/-- `Lemma 1` (`69.4` Exact Mixed Doubling Identity):
    For `i ≠ j`, `D^j(s + e_i) = 2 D^j(s) - 2 D^i(s) + D^i(s + e_j)`. -/
theorem lemma_1_mixed_identity {d : ℕ} (g : Box d → ℝ) (s : Box d) {i j : Fin d} (hij : i ≠ j) :
    boxDefect g j (bump s i 1) =
      2 * boxDefect g j s - 2 * boxDefect g i s + boxDefect g i (bump s j 1) := by
  unfold boxDefect
  rw [bump_comm s hij 1 1]
  ring

/-- `Lemma 2` (`69.4` Mixed Doubling Upper Bound):
    If `0 ≤ D^i(s)`, then `D^j(s + e_i) ≤ 2 D^j(s) + D^i(s + e_j)`. -/
theorem lemma_2_mixed_upper {d : ℕ} (g : Box d → ℝ) (s : Box d) {i j : Fin d} (hij : i ≠ j)
    (hpos : 0 ≤ boxDefect g i s) :
    boxDefect g j (bump s i 1) ≤ 2 * boxDefect g j s + boxDefect g i (bump s j 1) := by
  have hid := lemma_1_mixed_identity g s hij
  linarith

/-- `Lemma 3` (`69.4` Second-Order Doubling Bound under `B♯`):
    If `1 ≤ s_i`, `0 ≤ D^i(s)`, and `D^i` obeys `B♯` doubling at `s + e_j - e_i`, then
    `D^j(s + e_i) ≤ 2 D^j(s) + B♯(D^i(s + e_j - e_i))`. -/
theorem lemma_3_second_order_sharp {d : ℕ} (g : Box d → ℝ) (s : Box d) {i j : Fin d} (hij : i ≠ j)
    (hsi : 1 ≤ s i) (hpos : 0 ≤ boxDefect g i s)
    (hdoub : boxDefect g i (bump (dec (bump s j 1) i) i 1) ≤
      B_sharp (boxDefect g i (dec (bump s j 1) i))) :
    boxDefect g j (bump s i 1) ≤
      2 * boxDefect g j s + B_sharp (boxDefect g i (dec (bump s j 1) i)) := by
  have hsi' : 1 ≤ (bump s j 1) i := by
    unfold bump
    simp [hij]
    exact hsi
  rw [bump_dec_cancel (bump s j 1) i hsi'] at hdoub
  have hl2 := lemma_2_mixed_upper g s hij hpos
  linarith

/-- The 7-line 4D doubling map `F_4d_sharp` of `69.4` (`THEOREM E♯`). -/
noncomputable def F_4d_sharp (A : ℝ) : ℝ :=
  let u  := B_sharp A
  let q2 := 2 * A + u
  let c1 := 2 * u + B_sharp q2
  let q1 := 2 * q2 + c1
  let c2 := 2 * c1 + B_sharp q1
  let q0 := 2 * q1 + c2
  2 * c2 + B_sharp q0

/-- Explicit 4D box constructor `box4 a b c d : Box 4`. -/
def box4 (n0 n1 n2 n3 : ℕ) : Box 4 := ![n0, n1, n2, n3]

/-- The 4D 7-Line Recursion (`69.4`): Under `(H1)` box positivity & `B♯` doubling and `(H2)` `SymBox g`,
    `D^3(k+2, k+2, k+2, k+1) ≤ F_4d_sharp(D^3(k+1, k+1, k+1, k))` whenever the `q_0` envelope stays `≤ log 2`. -/
theorem seven_step_4d_bound (g : Box 4 → ℝ) (hsym : SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hq0_lt :
      let A  := boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)
      let u  := B_sharp A
      let q2 := 2 * A + u
      let c1 := 2 * u + B_sharp q2
      let q1 := 2 * q2 + c1
      let c2 := 2 * c1 + B_sharp q1
      2 * q1 + c2 ≤ Real.log 2) :
    boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) (k + 1)) ≤
      F_4d_sharp (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) := by
  set A  := boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)
  set u  := B_sharp A
  set q2 := 2 * A + u
  set c1 := 2 * u + B_sharp q2
  set q1 := 2 * q2 + c1
  set c2 := 2 * c1 + B_sharp q1
  set q0 := 2 * q1 + c2
  have hA0 : 0 ≤ A := hpos 3 _
  have hu0 : 0 ≤ u := B_sharp_nonneg A
  have hq2_0 : 0 ≤ q2 := by positivity
  have hc1_0 : 0 ≤ c1 := by
    change 0 ≤ 2 * u + B_sharp q2
    linarith [B_sharp_nonneg q2]
  have hq1_0 : 0 ≤ q1 := by positivity
  have hc2_0 : 0 ≤ c2 := by
    change 0 ≤ 2 * c1 + B_sharp q1
    linarith [B_sharp_nonneg q1]
  have hq1_le : q1 ≤ q0 := by change q1 ≤ 2 * q1 + c2; linarith
  have hq2_le : q2 ≤ q1 := by change q2 ≤ 2 * q2 + c1; linarith
  have hA_le  : A  ≤ q2 := by change A ≤ 2 * A + u; linarith
  have hq1_lt : q1 ≤ Real.log 2 := le_trans hq1_le hq0_lt
  have hq2_lt : q2 ≤ Real.log 2 := le_trans hq2_le hq1_lt
  have hA_lt  : A  ≤ Real.log 2 := le_trans hA_le hq2_lt

  -- Line 1: D^3(k+1, k+1, k+1, k+1) ≤ u = B_sharp A
  have hb1 : bump (box4 (k + 1) (k + 1) (k + 1) k) 3 1 = box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hL1 : boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ≤ u := by
    rw [← hb1]; exact hdoub 3 _ hA_lt

  -- Line 2: D^3(k+2, k+1, k+1, k) ≤ q2 = 2A + u (Lemma 2 + swap 0 ↔ 3)
  have hb2 : bump (box4 (k + 1) (k + 1) (k + 1) k) 0 1 = box4 (k + 2) (k + 1) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw03_a : (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (0 : Fin 4) 3 =
      box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym03_a : boxDefect g 0 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 (k + 1) (k + 1) (k + 1) (k + 1))
    simpa [hsw03_a] using this
  have hL2 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) ≤ q2 := by
    have hl := lemma_2_mixed_upper g (box4 (k + 1) (k + 1) (k + 1) k) (by decide : (0 : Fin 4) ≠ 3) (hpos 0 _)
    rw [hb2, hb1, hsym03_a] at hl
    change boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) ≤ 2 * A + u
    linarith

  -- Line 3: D^3(k+2, k+1, k+1, k+1) ≤ c1 = 2u + B_sharp q2 (Lemma 3 + swap 0 ↔ 3)
  have hb3 : bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 0 1 = box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hdec3 : dec (bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 3 1) 0 = box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw03_b : (box4 (k + 2) (k + 1) (k + 1) k) ∘ Equiv.swap (0 : Fin 4) 3 = box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym03_b : boxDefect g 0 (box4 k (k + 1) (k + 1) (k + 2)) =
      boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) := by
    have := boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 (k + 2) (k + 1) (k + 1) k)
    simpa [hsw03_b] using this
  have hL3 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ c1 := by
    have hd_arg : boxDefect g 0 (dec (bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 3 1) 0) ≤ Real.log 2 := by
      rw [hdec3, hsym03_b]; exact le_trans hL2 hq2_lt
    have hl := lemma_3_second_order_sharp g (box4 (k + 1) (k + 1) (k + 1) (k + 1))
      (by decide : (0 : Fin 4) ≠ 3) (by simp [box4]) (hpos 0 _) (hdoub 0 _ hd_arg)
    rw [hb3, hdec3, hsym03_b] at hl
    have hbm : B_sharp (boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k)) ≤ B_sharp q2 :=
      B_sharp_mono (hpos 3 _) hL2 hq2_lt
    change boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ 2 * u + B_sharp q2
    linarith

  -- Line 4: D^3(k+2, k+2, k+1, k) ≤ q1 = 2*q2 + c1 (Lemma 2 + swap 1 ↔ 3)
  have hb4 : bump (box4 (k + 2) (k + 1) (k + 1) k) 1 1 = box4 (k + 2) (k + 2) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hb4' : bump (box4 (k + 2) (k + 1) (k + 1) k) 3 1 = box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw13_a : (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (1 : Fin 4) 3 =
      box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym13_a : boxDefect g 1 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 (k + 2) (k + 1) (k + 1) (k + 1))
    simpa [hsw13_a] using this
  have hL4 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) ≤ q1 := by
    have hl := lemma_2_mixed_upper g (box4 (k + 2) (k + 1) (k + 1) k) (by decide : (1 : Fin 4) ≠ 3) (hpos 1 _)
    rw [hb4, hb4', hsym13_a] at hl
    change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) ≤ 2 * q2 + c1
    linarith

  -- Line 5: D^3(k+2, k+2, k+1, k+1) ≤ c2 = 2*c1 + B_sharp q1 (Lemma 3 + swap 1 ↔ 3)
  have hb5 : bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 1 1 = box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hdec5 : dec (bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 3 1) 1 = box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw13_b : (box4 (k + 2) (k + 2) (k + 1) k) ∘ Equiv.swap (1 : Fin 4) 3 = box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym13_b : boxDefect g 1 (box4 (k + 2) k (k + 1) (k + 2)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) := by
    have := boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 (k + 2) (k + 2) (k + 1) k)
    simpa [hsw13_b] using this
  have hL5 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ c2 := by
    have hd_arg : boxDefect g 1 (dec (bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 3 1) 1) ≤ Real.log 2 := by
      rw [hdec5, hsym13_b]; exact le_trans hL4 hq1_lt
    have hl := lemma_3_second_order_sharp g (box4 (k + 2) (k + 1) (k + 1) (k + 1))
      (by decide : (1 : Fin 4) ≠ 3) (by simp [box4]) (hpos 1 _) (hdoub 1 _ hd_arg)
    rw [hb5, hdec5, hsym13_b] at hl
    have hbm : B_sharp (boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k)) ≤ B_sharp q1 :=
      B_sharp_mono (hpos 3 _) hL4 hq1_lt
    change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ 2 * c1 + B_sharp q1
    linarith

  -- Line 6: D^3(k+2, k+2, k+2, k) ≤ q0 = 2*q1 + c2 (Lemma 2 + swap 2 ↔ 3)
  have hb6 : bump (box4 (k + 2) (k + 2) (k + 1) k) 2 1 = box4 (k + 2) (k + 2) (k + 2) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hb6' : bump (box4 (k + 2) (k + 2) (k + 1) k) 3 1 = box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw23_a : (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ∘ Equiv.swap (2 : Fin 4) 3 =
      box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym23_a : boxDefect g 2 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2 (box4 (k + 2) (k + 2) (k + 1) (k + 1))
    simpa [hsw23_a] using this
  have hL6 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) ≤ q0 := by
    have hl := lemma_2_mixed_upper g (box4 (k + 2) (k + 2) (k + 1) k) (by decide : (2 : Fin 4) ≠ 3) (hpos 2 _)
    rw [hb6, hb6', hsym23_a] at hl
    change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) ≤ 2 * q1 + c2
    linarith

  -- Line 7: D^3(k+2, k+2, k+2, k+1) ≤ F_4d_sharp A = 2*c2 + B_sharp q0 (Lemma 3 + swap 2 ↔ 3)
  have hb7 : bump (box4 (k + 2) (k + 2) (k + 1) (k + 1)) 2 1 = box4 (k + 2) (k + 2) (k + 2) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hdec7 : dec (bump (box4 (k + 2) (k + 2) (k + 1) (k + 1)) 3 1) 2 = box4 (k + 2) (k + 2) k (k + 2) := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw23_b : (box4 (k + 2) (k + 2) (k + 2) k) ∘ Equiv.swap (2 : Fin 4) 3 = box4 (k + 2) (k + 2) k (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym23_b : boxDefect g 2 (box4 (k + 2) (k + 2) k (k + 2)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) := by
    have := boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2 (box4 (k + 2) (k + 2) (k + 2) k)
    simpa [hsw23_b] using this
  have hd_arg7 : boxDefect g 2 (dec (bump (box4 (k + 2) (k + 2) (k + 1) (k + 1)) 3 1) 2) ≤ Real.log 2 := by
    rw [hdec7, hsym23_b]; exact le_trans hL6 hq0_lt
  have hl7 := lemma_3_second_order_sharp g (box4 (k + 2) (k + 2) (k + 1) (k + 1))
    (by decide : (2 : Fin 4) ≠ 3) (by simp [box4]) (hpos 2 _) (hdoub 2 _ hd_arg7)
  rw [hb7, hdec7, hsym23_b] at hl7
  have hbm7 : B_sharp (boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k)) ≤ B_sharp q0 :=
    B_sharp_mono (hpos 3 _) hL6 hq0_lt
  unfold F_4d_sharp
  change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) (k + 1)) ≤ 2 * c2 + B_sharp q0
  linarith

/-! ## Section 4. `Theorem G'` Remainder Assembly, Exact Rate `13/80 ≤ log(80/68)`, and Continuum Gap Transfer (`69.31`) -/

theorem first_doubling_margin : (68 : ℝ) * (1 / 80) ^ 2 = 17 / 1600 ∧ (17 : ℝ) / 1600 + 3 / 1600 = 1 / 80 := by
  norm_num

/-- `Theorem G'` (`69.31` Conditional Remainder Assembly):
    If `A_0 ≤ 17/1600` (from one doubling `68 * (1/80)^2` of the heat-kernel / crossover anchor),
    `(R3ε)` holds whenever `A_m ≤ 1/80`, and the summed RG step remainders satisfy `∑_{j < m} ε_j ≤ 3/1600`,
    then `A_m ≤ 1/80` holds uniformly at EVERY decimation rung `m : ℕ`. -/
theorem theorem_G_prime_assembly (A ε : ℕ → ℝ)
    (hA0 : A 0 ≤ 17 / 1600)
    (hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ 3 / 1600)
    (hR3 : ∀ m : ℕ, A m ≤ 1 / 80 → A (m + 1) ≤ A m + ε m) :
    ∀ m : ℕ, A m ≤ 17 / 1600 + (∑ j ∈ Finset.range m, ε j) ∧ A m ≤ 1 / 80 := by
  intro m
  induction m with
  | zero =>
    simp
    refine ⟨hA0, by linarith⟩
  | succ m ih =>
    have hstep := hR3 m ih.2
    have hsum_succ : A (m + 1) ≤ 17 / 1600 + ∑ j ∈ Finset.range (m + 1), ε j := by
      rw [Finset.sum_range_succ]
      linarith [ih.1]
    have hbar : A (m + 1) ≤ 1 / 80 := by
      linarith [hsum_succ, hε_sum (m + 1)]
    exact ⟨hsum_succ, hbar⟩

/-- Real proof of `exp(13/80) ≤ 80/68` and `13/80 ≤ log(80/68)` (`0.1625 ≤ log(1/(68 * (1/80)))`),
    closing the real-analytic rate step noted in `AnchorNumbers.lean`. -/
theorem rate_const_real :
    Real.exp (13 / 80 : ℝ) ≤ 80 / 68 ∧ (13 / 80 : ℝ) ≤ Real.log (80 / 68) := by
  have hx : |(13 / 80 : ℝ)| ≤ 1 := by norm_num
  have hbound := Real.exp_bound hx (n := 5) (by decide)
  have habs := (abs_sub_le_iff.mp hbound).1
  have hsum : (∑ m ∈ Finset.range 5, (13 / 80 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(13 / 80 : ℝ)| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤ 80 / 68 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : Real.exp (13 / 80 : ℝ) ≤ 80 / 68 := by linarith
  refine ⟨hexp, ?_⟩
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact hexp

/-- The `L = 13` UV decimation scaling sequence `a_m = a_UV / 13^m` as an `Aperanton.Scaling` structure. -/
noncomputable def decimationScaling13 (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ) : Aperanton.Scaling where
  a := fun m => a_UV / (13 : ℝ) ^ m
  β := β
  a_pos := fun m => div_pos ha (pow_pos (by norm_num) m)
  a_tendsto := by
    have h0 : Tendsto (fun m : ℕ => ((1 / 13 : ℝ) ^ m)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun m : ℕ => a_UV / (13 : ℝ) ^ m) = (fun m : ℕ => a_UV * (1 / 13 : ℝ) ^ m) := by
      ext m; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    simpa using tendsto_const_nhds.mul h0

/-- Uniform Physical Mass Gap Transfer (`69.31 Theorem I` + `Aperanton.PhysicalGapAlong`):
    When `Theorem G'` supplies `A_m ≤ 1/80` at every decimation rung `m` on boxes of side
    `N_m = 2 * 13^m * M_UV` (`a_m = a_UV / 13^m`), the lattice gap `Δlat m ≥ log(1/(68 * A_m)) / N_m`
    transfers to the strictly positive `m`-independent physical gap
    `Δ = (13/80) / (2 * M_UV * a_UV) = 0.1625 / (2 * M_UV * a_UV) > 0` in `Aperanton.PhysicalGapAlong`. -/
theorem continuum_gap_along_decimation13
    (a_UV M_UV : ℝ) (ha : 0 < a_UV) (hM : 0 < M_UV) (β Δlat A ε : ℕ → ℝ)
    (hA_pos : ∀ m, 0 < A m)
    (hA0 : A 0 ≤ 17 / 1600)
    (hε_sum : ∀ m, (∑ j ∈ Finset.range m, ε j) ≤ 3 / 1600)
    (hR3 : ∀ m, A m ≤ 1 / 80 → A (m + 1) ≤ A m + ε m)
    (hGap_lat : ∀ m, Real.log (1 / (68 * A m)) / (2 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m) :
    let Δ := ((13 / 80 : ℝ)) / (2 * M_UV * a_UV)
    0 < Δ ∧ Aperanton.PhysicalGapAlong (decimationScaling13 a_UV ha β) Δlat Δ := by
  intro Δ
  refine ⟨by positivity, ?_⟩
  intro m
  have hAm_bar : A m ≤ 1 / 80 := (theorem_G_prime_assembly A ε hA0 hε_sum hR3 m).2
  have hAm_pos : 0 < 68 * A m := mul_pos (by norm_num) (hA_pos m)
  have hinv_ge : (80 / 68 : ℝ) ≤ 1 / (68 * A m) := by
    rw [div_le_div_iff₀ (by norm_num) hAm_pos]
    linarith
  have hlog_ge : (13 / 80 : ℝ) ≤ Real.log (1 / (68 * A m)) :=
    le_trans rate_const_real.2 (Real.log_le_log (by norm_num) hinv_ge)
  have hNm_pos : 0 < 2 * (13 : ℝ) ^ m * M_UV := by positivity
  have hlat_ge : (13 / 80 : ℝ) / (2 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m :=
    le_trans (div_le_div_of_nonneg_right hlog_ge hNm_pos.le) (hGap_lat m)
  change ((13 / 80 : ℝ)) / (2 * M_UV * a_UV) ≤ Δlat m / (a_UV / (13 : ℝ) ^ m)
  have ha_m_pos : 0 < a_UV / (13 : ℝ) ^ m := div_pos ha (pow_pos (by norm_num) m)
  have hscale_eq : ((13 / 80 : ℝ) / (2 * (13 : ℝ) ^ m * M_UV)) / (a_UV / (13 : ℝ) ^ m) =
      ((13 / 80 : ℝ)) / (2 * M_UV * a_UV) := by
    have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [ha.ne', hM.ne', h13]
  rw [← hscale_eq]
  exact div_le_div_of_nonneg_right hlat_ge ha_m_pos.le

#print axioms theorem_A
#print axioms theorem_A_gap
#print axioms theorem_B
#print axioms theorem_B_sharp
#print axioms lemma_1_mixed_identity
#print axioms lemma_2_mixed_upper
#print axioms lemma_3_second_order_sharp
#print axioms seven_step_4d_bound
#print axioms theorem_G_prime_assembly
#print axioms rate_const_real
#print axioms continuum_gap_along_decimation13

end SwapDefectSpine
