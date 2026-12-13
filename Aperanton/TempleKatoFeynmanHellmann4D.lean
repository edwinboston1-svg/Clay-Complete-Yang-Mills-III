/-
  Aperanton/TempleKatoFeynmanHellmann4D.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar II.2:
    Certified Temple–Kato Spectral-Gap Lower Bounds, Frustrated 4-Link Least Action,
    Exterior-Square `GT-1` Swap Cancellation, AND Crossing-Safe Matrix-Power Feynman–Hellmann
    Differentiation + `gramSlice` Spectral Extraction (closing `w45 F5` and `TASKS.md` Row 1 (2)&(8)).

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.GibbsLogSlopeLevels
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TempleKatoFeynmanHellmann4D

open Matrix Finset

noncomputable section
/-! ## Section 1. Adversarial Rayleigh–Ritz Counterexample vs Temple–Kato Exact Recovery -/

/-- **Adversarial Degenerate-Gap Counterexample (`rayleigh_ritz_upper_not_lower_counterexample`):**
    On a 3-state spectrum `(0, ε, 10)` (`0 < ε < 1`), the unit excited trial state with weights
    `(0, 1/2, 1/2)` orthogonal to the vacuum `e_0` has Rayleigh–Ritz quotient
    `μ_1 = (ε + 10) / 2 > 5` EVEN AS the true gap `E_1 - E_0 = ε` tends to `0`, proving that
    Rayleigh–Ritz quotients cannot certify a positive lower bound (`be2dfb9e4` Arm 4).
    Conversely, Temple–Kato's formula `μ_1 - r_1^2 / (10 - μ_1)` recovers `E_1 = ε` identically! -/
theorem rayleigh_ritz_upper_not_lower_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let E : Fin 3 → ℝ := ![0, ε, 10]
    let w1 : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    let μ1 : ℝ := ∑ i : Fin 3, w1 i * E i
    let M2 : ℝ := ∑ i : Fin 3, w1 i * (E i) ^ 2
    let r1_sq : ℝ := M2 - μ1 ^ 2
    (∑ i : Fin 3, w1 i) = 1 ∧
    w1 0 = 0 ∧
    E 1 - E 0 = ε ∧
    5 < μ1 ∧
    5 * (E 1 - E 0) < μ1 - E 0 ∧
    μ1 < 10 ∧
    μ1 - r1_sq / (10 - μ1) = E 1 := by
  intro E w1 μ1 M2 r1_sq
  have hμ1 : μ1 = (ε + 10) / 2 := by
    dsimp [μ1, w1, E]
    simp [Fin.sum_univ_three]
    ring
  have hM2 : M2 = (ε ^ 2 + 100) / 2 := by
    dsimp [M2, w1, E]
    simp [Fin.sum_univ_three]
    ring
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [w1]; simp [Fin.sum_univ_three]; norm_num
  · dsimp [E]; ring
  · linarith
  · dsimp [E]; linarith
  · linarith
  · dsimp [r1_sq, E]
    rw [hM2, hμ1]
    have hdiv : ((ε ^ 2 + 100) / 2 - ((ε + 10) / 2) ^ 2) / (10 - (ε + 10) / 2) =
        (10 - ε) / 2 := by
      have hd : 10 - (ε + 10) / 2 ≠ 0 := by linarith
      exact (div_eq_iff hd).mpr (by ring)
    rw [hdiv]
    ring

/-! ## Section 2. Finite & Infinite-Dimensional Temple–Kato Certified Lower Bounds -/

/-- **Spectral-Gap Quadratic Non-Negativity (`spectral_gap_quadratic_nonneg`):**
    Every eigenvalue `lam` lying in `{E1} ∪ [lam2_lo, ∞)` satisfies
    `0 ≤ (lam - E1) * (lam - lam2_lo)` (`W = 0` Temple 1928; Kato 1949). -/
theorem spectral_gap_quadratic_nonneg {E1 lam2_lo lam : ℝ}
    (hle : E1 ≤ lam2_lo) (hspec : lam = E1 ∨ lam2_lo ≤ lam) :
    0 ≤ (lam - E1) * (lam - lam2_lo) := by
  rcases hspec with rfl | hge
  · simp
  · exact mul_nonneg (by linarith) (by linarith)

/-- **Finite-Dimensional Temple–Kato Excited Lower Bound (`kato_temple_excited_lower_bound_fintype`):**
    For any probability weights `w : ι → ℝ` (`0 ≤ w i`, `∑ w i = 1`) supported on eigenvalues
    `lam i ∈ {E1} ∪ [lam2_lo, ∞)` with first moment `μ1 < lam2_lo` and second moment `M2`,
    the residual variance `r1_sq = M2 - μ1^2` is non-negative and
    `μ1 - r1_sq / (lam2_lo - μ1) ≤ E1`. -/
theorem kato_temple_excited_lower_bound_fintype {ι : Type*} [Fintype ι]
    (w lam : ι → ℝ) {E1 lam2_lo : ℝ}
    (hw_nn : ∀ i : ι, 0 ≤ w i) (hw_sum : (∑ i : ι, w i) = 1)
    (hle : E1 ≤ lam2_lo) (hspec : ∀ i : ι, lam i = E1 ∨ lam2_lo ≤ lam i)
    (hμ1_lt : (∑ i : ι, w i * lam i) < lam2_lo) :
    let μ1 : ℝ := ∑ i : ι, w i * lam i
    let M2 : ℝ := ∑ i : ι, w i * (lam i) ^ 2
    let r1_sq : ℝ := M2 - μ1 ^ 2
    0 ≤ r1_sq ∧ μ1 - r1_sq / (lam2_lo - μ1) ≤ E1 := by
  intro μ1 M2 r1_sq
  have hvar_nn : 0 ≤ ∑ i : ι, w i * (lam i - μ1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
  have hvar_eq : (∑ i : ι, w i * (lam i - μ1) ^ 2) = r1_sq := by
    have hexp : ∀ i : ι, w i * (lam i - μ1) ^ 2 =
        w i * (lam i) ^ 2 - 2 * μ1 * (w i * lam i) + μ1 ^ 2 * w i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [r1_sq, M2, μ1]
    rw [hw_sum]
    ring
  have hr1_nn : 0 ≤ r1_sq := by linarith
  have hq_nn : 0 ≤ ∑ i : ι, w i * ((lam i - E1) * (lam i - lam2_lo)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw_nn i) (spectral_gap_quadratic_nonneg hle (hspec i))
  have hq_eq : (∑ i : ι, w i * ((lam i - E1) * (lam i - lam2_lo))) =
      r1_sq + (lam2_lo - μ1) * (E1 - μ1) := by
    have hexp : ∀ i : ι, w i * ((lam i - E1) * (lam i - lam2_lo)) =
        w i * (lam i) ^ 2 - (E1 + lam2_lo) * (w i * lam i) + (E1 * lam2_lo) * w i :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [r1_sq, M2, μ1]
    rw [hw_sum]
    ring
  have hden_pos : 0 < lam2_lo - μ1 := sub_pos.mpr hμ1_lt
  have hbound : μ1 - r1_sq / (lam2_lo - μ1) ≤ E1 := by
    have hmul : (μ1 - E1) * (lam2_lo - μ1) ≤ r1_sq := by
      have hid : (μ1 - E1) * (lam2_lo - μ1) = -((lam2_lo - μ1) * (E1 - μ1)) := by ring
      linarith
    have hdiv : μ1 - E1 ≤ r1_sq / (lam2_lo - μ1) := (le_div_iff₀ hden_pos).mpr hmul
    linarith
  exact ⟨hr1_nn, hbound⟩

/-- **Infinite-Dimensional Temple–Kato Excited Lower Bound (`kato_temple_excited_lower_bound_tsum`):**
    Extends Temple–Kato to countable spectral decompositions `HasSum w 1` on infinite-dimensional
    Hilbert spaces with convergent first and second moments `μ1 < lam2_lo` and `M2`. -/
theorem kato_temple_excited_lower_bound_tsum
    (w lam : ℕ → ℝ) {E1 lam2_lo μ1 M2 : ℝ}
    (hw_nn : ∀ n : ℕ, 0 ≤ w n)
    (hw_sum : HasSum w 1)
    (h1_sum : HasSum (fun n ↦ w n * lam n) μ1)
    (h2_sum : HasSum (fun n ↦ w n * (lam n) ^ 2) M2)
    (hle : E1 ≤ lam2_lo)
    (hspec : ∀ n : ℕ, lam n = E1 ∨ lam2_lo ≤ lam n)
    (hμ1_lt : μ1 < lam2_lo) :
    0 ≤ M2 - μ1 ^ 2 ∧ μ1 - (M2 - μ1 ^ 2) / (lam2_lo - μ1) ≤ E1 := by
  have hv1_sum : HasSum (fun n ↦ w n * (lam n - μ1) ^ 2)
      (M2 - (2 * μ1) * μ1 + μ1 ^ 2 * 1) := by
    have hcongr : (fun n ↦ w n * (lam n - μ1) ^ 2) =
        fun n ↦ w n * (lam n) ^ 2 - (2 * μ1) * (w n * lam n) + μ1 ^ 2 * w n := by
      ext n; ring
    rw [hcongr]
    exact (h2_sum.sub (h1_sum.mul_left (2 * μ1))).add (hw_sum.mul_left (μ1 ^ 2))
  have hv1_nn : 0 ≤ ∑' n : ℕ, w n * (lam n - μ1) ^ 2 :=
    tsum_nonneg fun n ↦ mul_nonneg (hw_nn n) (sq_nonneg _)
  have hr1_nn : 0 ≤ M2 - μ1 ^ 2 := by
    have heq := hv1_sum.tsum_eq
    linarith
  have hv2_sum : HasSum (fun n ↦ w n * ((lam n - E1) * (lam n - lam2_lo)))
      (M2 - (E1 + lam2_lo) * μ1 + (E1 * lam2_lo) * 1) := by
    have hcongr : (fun n ↦ w n * ((lam n - E1) * (lam n - lam2_lo))) =
        fun n ↦ w n * (lam n) ^ 2 - (E1 + lam2_lo) * (w n * lam n) +
          (E1 * lam2_lo) * w n := by
      ext n; ring
    rw [hcongr]
    exact (h2_sum.sub (h1_sum.mul_left (E1 + lam2_lo))).add (hw_sum.mul_left (E1 * lam2_lo))
  have hv2_nn : 0 ≤ ∑' n : ℕ, w n * ((lam n - E1) * (lam n - lam2_lo)) :=
    tsum_nonneg fun n ↦ mul_nonneg (hw_nn n) (spectral_gap_quadratic_nonneg hle (hspec n))
  have hquad_nn : 0 ≤ (M2 - μ1 ^ 2) + (lam2_lo - μ1) * (E1 - μ1) := by
    have heq := hv2_sum.tsum_eq
    linarith
  have hden_pos : 0 < lam2_lo - μ1 := sub_pos.mpr hμ1_lt
  have hbound : μ1 - (M2 - μ1 ^ 2) / (lam2_lo - μ1) ≤ E1 := by
    have hmul : (μ1 - E1) * (lam2_lo - μ1) ≤ M2 - μ1 ^ 2 := by
      have hid : (μ1 - E1) * (lam2_lo - μ1) = -((lam2_lo - μ1) * (E1 - μ1)) := by ring
      linarith
    have hdiv : μ1 - E1 ≤ (M2 - μ1 ^ 2) / (lam2_lo - μ1) := (le_div_iff₀ hden_pos).mpr hmul
    linarith
  exact ⟨hr1_nn, hbound⟩

/-- **Certified Spectral-Gap Lower Bound (`kato_temple_spectral_gap_lower_bound`):**
    Pairs Rayleigh's ground-state upper bound `E0 ≤ μ0` (which subtracts in the helpful direction!)
    with infinite-dimensional Temple–Kato on `Ω^⊥` to certify
    `0 < μ1 - (M2 - μ1^2) / (lam2_lo - μ1) - μ0 ≤ E1 - E0`. -/
theorem kato_temple_spectral_gap_lower_bound
    (w lam : ℕ → ℝ) {E0 E1 lam2_lo μ0 μ1 M2 : ℝ}
    (hE0_rayleigh : E0 ≤ μ0)
    (hw_nn : ∀ n : ℕ, 0 ≤ w n)
    (hw_sum : HasSum w 1)
    (h1_sum : HasSum (fun n ↦ w n * lam n) μ1)
    (h2_sum : HasSum (fun n ↦ w n * (lam n) ^ 2) M2)
    (hle : E1 ≤ lam2_lo)
    (hspec : ∀ n : ℕ, lam n = E1 ∨ lam2_lo ≤ lam n)
    (hμ1_lt : μ1 < lam2_lo)
    (hgap_pos : μ0 + (M2 - μ1 ^ 2) / (lam2_lo - μ1) < μ1) :
    let Δ_TK : ℝ := μ1 - (M2 - μ1 ^ 2) / (lam2_lo - μ1) - μ0
    0 < Δ_TK ∧ Δ_TK ≤ E1 - E0 := by
  intro Δ_TK
  have htk := (kato_temple_excited_lower_bound_tsum w lam hw_nn hw_sum h1_sum h2_sum
    hle hspec hμ1_lt).2
  dsimp [Δ_TK]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3. Frustrated 4-Link Chain Least Action (`5d25580ab`) -/

/-- **Pointwise Tangent Lower Bound on `[0, 3π/4]` (`frustrated_four_link_tangent_lower_bound`):**
    For all `x ∈ [0, 3π/4]`, `1 - cos x ≥ (1 - √2/2) + (√2/2) * (x - π/4)` with zero calculus,
    proved purely from `Real.le_sin`, `Real.sin_ge_sub_cube`, and `Real.pi_le_four`. -/
theorem frustrated_four_link_tangent_lower_bound {x : ℝ}
    (_hx0 : 0 ≤ x) (hx_hi : x ≤ 3 * Real.pi / 4) :
    (1 - Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (x - Real.pi / 4) ≤ 1 - Real.cos x := by
  set t : ℝ := x - Real.pi / 4
  have hx_eq : x = Real.pi / 4 + t := by dsimp [t]; ring
  have hcos_shift : Real.cos x = (Real.sqrt 2 / 2) * (Real.cos t - Real.sin t) := by
    rw [hx_eq, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hs2_pos : 0 < Real.sqrt 2 / 2 := by positivity
  suffices hcore : 0 ≤ 1 - Real.cos t + Real.sin t - t by
    rw [hcos_shift]
    nlinarith [hcore, hs2_pos]
  rcases le_or_gt t 0 with ht_neg | ht_pos
  · have hsin : t ≤ Real.sin t := Real.le_sin ht_neg
    have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
    linarith
  · have ht_le_pi2 : t ≤ Real.pi / 2 := by dsimp [t]; linarith
    have ht_le2 : t ≤ 2 := by linarith [Real.pi_le_four]
    have hhalf_nn : 0 ≤ t / 2 := by linarith
    have hsin_half : t / 2 - (t / 2) ^ 3 / 6 ≤ Real.sin (t / 2) :=
      Real.sin_ge_sub_cube hhalf_nn
    have hsin_5_12 : (5 / 12 : ℝ) * t ≤ Real.sin (t / 2) := by
      have hsq : t ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have h1_sub_cos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have hc2 : Real.cos (2 * (t / 2)) = 2 * Real.cos (t / 2) ^ 2 - 1 :=
        Real.cos_two_mul (t / 2)
      have harg : 2 * (t / 2) = t := by ring
      rw [harg] at hc2
      linarith [hc2, Real.sin_sq_add_cos_sq (t / 2)]
    have hcos_quad : (25 / 72 : ℝ) * t ^ 2 ≤ 1 - Real.cos t := by
      rw [h1_sub_cos]
      have h5_nn : 0 ≤ (5 / 12 : ℝ) * t := by positivity
      nlinarith [hsin_5_12, h5_nn]
    have hsin_t : t - t ^ 3 / 6 ≤ Real.sin t := Real.sin_ge_sub_cube ht_pos.le
    have hpoly : 0 ≤ (25 / 72 : ℝ) * t ^ 2 - t ^ 3 / 6 := by
      have hfac : (25 / 72 : ℝ) * t ^ 2 - t ^ 3 / 6 = (t ^ 2 / 72) * (25 - 12 * t) := by ring
      rw [hfac]
      exact mul_nonneg (by positivity) (by linarith)
    linarith

/-- **Frustrated 4-Link Least-Action & Topological Barrier (`frustrated_four_link_chain_least_action`):**
    Mechanizes `5d25580ab`: for EVERY `θ : Fin 4 → ℝ` with `0 ≤ θ j` and `∑ j, θ j = π`,
    `4 - 2√2 ≤ ∑ j, (1 - cos(θ j))`, attained sharply at `θ = (π/4, π/4, π/4, π/4)`, with strictly
    positive single-link antipodal barrier `2 - (4 - 2√2) = 2(√2 - 1) > 0`. -/
theorem frustrated_four_link_chain_least_action (θ : Fin 4 → ℝ)
    (hθ_nn : ∀ j : Fin 4, 0 ≤ θ j) (hθ_sum : (∑ j : Fin 4, θ j) = Real.pi) :
    4 - 2 * Real.sqrt 2 ≤ (∑ j : Fin 4, (1 - Real.cos (θ j))) ∧
    (∑ _j : Fin 4, (1 - Real.cos (Real.pi / 4))) = 4 - 2 * Real.sqrt 2 ∧
    0 < (2 : ℝ) - (4 - 2 * Real.sqrt 2) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmain : 4 - 2 * Real.sqrt 2 ≤ ∑ j : Fin 4, (1 - Real.cos (θ j)) := by
    by_cases hex : ∃ j₀ : Fin 4, 3 * Real.pi / 4 ≤ θ j₀
    · obtain ⟨j₀, hj₀_lo⟩ := hex
      have hj₀_hi : θ j₀ ≤ Real.pi := by
        rw [← hθ_sum]
        exact Finset.single_le_sum (fun j _ ↦ hθ_nn j) (Finset.mem_univ j₀)
      have hsub_nn : 0 ≤ Real.pi - θ j₀ := by linarith
      have hsub_hi : Real.pi - θ j₀ ≤ Real.pi / 4 := by linarith
      have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi - θ j₀) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hsub_nn hpi4_le hsub_hi
      rw [Real.cos_pi_div_four, Real.cos_pi_sub] at hcos_ge
      have hterm_ge : 1 + Real.sqrt 2 / 2 ≤ 1 - Real.cos (θ j₀) := by linarith
      have hall_nn : ∀ j : Fin 4, 0 ≤ 1 - Real.cos (θ j) := fun j ↦ by
        linarith [Real.cos_le_one (θ j)]
      have hsum_ge : 1 - Real.cos (θ j₀) ≤ ∑ j : Fin 4, (1 - Real.cos (θ j)) :=
        Finset.single_le_sum (fun j _ ↦ hall_nn j) (Finset.mem_univ j₀)
      nlinarith [hs2_sq, hs2_pos, hterm_ge, hsum_ge]
    · simp only [not_exists, not_le] at hex
      have hpt : ∀ j : Fin 4,
          (1 - Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (θ j - Real.pi / 4) ≤
            1 - Real.cos (θ j) :=
        fun j ↦ frustrated_four_link_tangent_lower_bound (hθ_nn j) (hex j).le
      have hsum_le : (∑ j : Fin 4,
          ((1 - Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (θ j - Real.pi / 4))) ≤
          ∑ j : Fin 4, (1 - Real.cos (θ j)) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
      have hlhs : (∑ j : Fin 4,
          ((1 - Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (θ j - Real.pi / 4))) =
          4 - 2 * Real.sqrt 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hθ_sum]
        simp [Fin.sum_univ_four]
        ring
      linarith
  have hatt : (∑ _j : Fin 4, (1 - Real.cos (Real.pi / 4))) = 4 - 2 * Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    simp [Fin.sum_univ_four]
    ring
  have hbar : 0 < (2 : ℝ) - (4 - 2 * Real.sqrt 2) := by nlinarith [hs2_sq, hs2_pos]
  exact ⟨hmain, hatt, hbar⟩

/-! ## Section 4. `ΠΑΝΑΝΤΑΠΟΚΡΙΣΙΣ` Theorem `GT-1` Exterior-Square Rényi-2 Cancellation -/

/-- **Universal Matrix `GT-1` Exterior-Square Numerator (`exterior_square_trace_eq_swap_numerator`):**
    For EVERY finite matrix `T : Matrix (Fin n) (Fin n) ℝ` (not assumed diagonal or symmetric),
    `(Tr T)^2 - Tr(T^2) = ∑_i ∑_{j ≠ i} (T_{ii} T_{jj} - T_{ij} T_{ji}) = 2 * Tr(Λ^2 T)`:
    every diagonal square `T_{ii}^2` cancels identically (`e_i ∧ e_i = 0`). -/
theorem exterior_square_trace_eq_swap_numerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.trace T) ^ 2 - Matrix.trace (T * T) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (T i i * T j j - T i j * T j i) := by
  have htr1 : (Matrix.trace T) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, T i i * T j j := by
    unfold Matrix.trace Matrix.diag
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have htr2 : Matrix.trace (T * T) = ∑ i : Fin n, ∑ j : Fin n, T i j * T j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr1, htr2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hi]
  simp

/-- **Rényi-2 Vacuum Cancellation & Log Defect Bound (`renyi2_swap_ratio_eq_gt1_exterior_basechange`):**
    For positive vacuum eigenvalue `lam0 > 0` and excited spectrum `lam_exc : Fin m → ℝ ≥ 0`
    at torus length `L`, `lam0^(2L)` cancels identically from `Z(L)^2 - Z(2L)`, and the Rényi-2
    swap defect `log(Z(L)^2 / Z(2L))` is bounded above by `2 * η` where
    `η = (∑ k, lam_exc k ^ L) / lam0 ^ L`, uniformly in multiplicity `m`. -/
theorem renyi2_swap_ratio_eq_gt1_exterior_basechange {m : ℕ}
    {lam0 : ℝ} (hlam0 : 0 < lam0) (lam_exc : Fin m → ℝ)
    (hexc_nn : ∀ k : Fin m, 0 ≤ lam_exc k) (L : ℕ) :
    let S1 : ℝ := ∑ k : Fin m, (lam_exc k) ^ L
    let S2 : ℝ := ∑ k : Fin m, (lam_exc k) ^ (2 * L)
    let Z1 : ℝ := lam0 ^ L + S1
    let Z2 : ℝ := lam0 ^ (2 * L) + S2
    let η : ℝ := S1 / lam0 ^ L
    0 < Z2 ∧
    Z1 ^ 2 - Z2 = 2 * lam0 ^ L * S1 + (S1 ^ 2 - S2) ∧
    Real.log (Z1 ^ 2 / Z2) ≤ 2 * η := by
  intro S1 S2 Z1 Z2 η
  have h0L : 0 < lam0 ^ L := pow_pos hlam0 L
  have h02L : 0 < lam0 ^ (2 * L) := pow_pos hlam0 (2 * L)
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun k _ ↦ pow_nonneg (hexc_nn k) L
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ ↦ pow_nonneg (hexc_nn k) (2 * L)
  have hZ1_pos : 0 < Z1 := by dsimp [Z1]; linarith
  have hZ2_pos : 0 < Z2 := by dsimp [Z2]; linarith
  have hpow2 : (lam0 ^ L) ^ 2 = lam0 ^ (2 * L) := by
    rw [← pow_mul, mul_comm]
  have hnum : Z1 ^ 2 - Z2 = 2 * lam0 ^ L * S1 + (S1 ^ 2 - S2) := by
    dsimp [Z1, Z2]
    linear_combination hpow2
  have hη_nn : 0 ≤ η := div_nonneg hS1_nn h0L.le
  have hZ1_eq : Z1 = lam0 ^ L * (1 + η) := by
    dsimp [Z1, η]
    field_simp [h0L.ne']
  have hrat_le : Z1 ^ 2 / Z2 ≤ Real.exp (2 * η) := by
    have hZ2_ge : lam0 ^ (2 * L) ≤ Z2 := by dsimp [Z2]; linarith
    have hdiv1 : Z1 ^ 2 / Z2 ≤ Z1 ^ 2 / lam0 ^ (2 * L) :=
      div_le_div_of_nonneg_left (sq_nonneg Z1) h02L hZ2_ge
    have hdiv2 : Z1 ^ 2 / lam0 ^ (2 * L) = (1 + η) ^ 2 := by
      rw [hZ1_eq, mul_pow, hpow2, mul_div_cancel_left₀ _ h02L.ne']
    have hexp1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
    have hexp2 : (1 + η) ^ 2 ≤ Real.exp (2 * η) := by
      have hsq : (1 + η) ^ 2 ≤ (Real.exp η) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hexp1 2
      have he2 : (Real.exp η) ^ 2 = Real.exp (2 * η) := by
        rw [sq, ← Real.exp_add]
        have h2e : η + η = 2 * η := by ring
        rw [h2e]
      linarith
    linarith
  have hlog : Real.log (Z1 ^ 2 / Z2) ≤ 2 * η := by
    have hpos : 0 < Z1 ^ 2 / Z2 := div_pos (sq_pos_of_pos hZ1_pos) hZ2_pos
    calc Real.log (Z1 ^ 2 / Z2)
        ≤ Real.log (Real.exp (2 * η)) := Real.log_le_log hpos hrat_le
      _ = 2 * η := Real.log_exp (2 * η)
  exact ⟨hZ2_pos, hnum, hlog⟩

/-- **Temple–Kato to Rényi-2 `< 1 / 68` Weld (`temple_kato_implies_renyi2_defect_lt_inv68`):**
    If every excited transfer eigenvalue obeys `0 ≤ lam_exc k ≤ lam0 * exp(-Δ_TK)` with
    `0 < Δ_TK` (certified via Temple–Kato), then at any torus length `L : ℕ` satisfying
    `(m : ℝ) * exp(-L * Δ_TK) < 1 / 136`, the Rényi-2 swap defect satisfies
    `log(Z(L)^2 / Z(2L)) < 1 / 68`. -/
theorem temple_kato_implies_renyi2_defect_lt_inv68 {m : ℕ}
    {lam0 Δ_TK : ℝ} (hlam0 : 0 < lam0)
    (lam_exc : Fin m → ℝ) (hexc_nn : ∀ k : Fin m, 0 ≤ lam_exc k)
    (hexc_gap : ∀ k : Fin m, lam_exc k ≤ lam0 * Real.exp (-Δ_TK))
    (L : ℕ) (hL_small : (m : ℝ) * Real.exp (-(L : ℝ) * Δ_TK) < (1 : ℝ) / 136) :
    let Z1 : ℝ := lam0 ^ L + ∑ k : Fin m, (lam_exc k) ^ L
    let Z2 : ℝ := lam0 ^ (2 * L) + ∑ k : Fin m, (lam_exc k) ^ (2 * L)
    Real.log (Z1 ^ 2 / Z2) < (1 : ℝ) / 68 := by
  intro Z1 Z2
  have h0L : 0 < lam0 ^ L := pow_pos hlam0 L
  have hgt1 : Real.log (Z1 ^ 2 / Z2) ≤ 2 * ((∑ k : Fin m, (lam_exc k) ^ L) / lam0 ^ L) :=
    (renyi2_swap_ratio_eq_gt1_exterior_basechange hlam0 lam_exc hexc_nn L).2.2
  have hpow_bd : ∀ k : Fin m,
      (lam_exc k) ^ L ≤ lam0 ^ L * Real.exp (-(L : ℝ) * Δ_TK) := by
    intro k
    have hp := pow_le_pow_left₀ (hexc_nn k) (hexc_gap k) L
    rw [mul_pow, ← Real.exp_nat_mul] at hp
    have harg : (L : ℝ) * (-Δ_TK) = -(L : ℝ) * Δ_TK := by ring
    rwa [harg] at hp
  have hsum_bd : (∑ k : Fin m, (lam_exc k) ^ L) ≤
      (m : ℝ) * (lam0 ^ L * Real.exp (-(L : ℝ) * Δ_TK)) := by
    calc ∑ k : Fin m, (lam_exc k) ^ L
        ≤ ∑ _k : Fin m, lam0 ^ L * Real.exp (-(L : ℝ) * Δ_TK) :=
          Finset.sum_le_sum fun k _ ↦ hpow_bd k
      _ = (m : ℝ) * (lam0 ^ L * Real.exp (-(L : ℝ) * Δ_TK)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hη_bd : (∑ k : Fin m, (lam_exc k) ^ L) / lam0 ^ L ≤
      (m : ℝ) * Real.exp (-(L : ℝ) * Δ_TK) := by
    rw [div_le_iff₀ h0L]
    linarith
  linarith


/-! ## Section 1. Non-Commutative Matrix Power Derivative & Cyclic Trace Identity -/

/-- Entrywise differentiability of a matrix-valued curve `T : ℝ → Matrix ι ι ℝ` at `β`. -/
def HasMatrixDerivAt {ι : Type*} (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ) (β : ℝ) : Prop :=
  ∀ i k : ι, HasDerivAt (fun b ↦ T b i k) (T' i k) β

/-- Entrywise sum rule for `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_add {ι : Type*} {A B : ℝ → Matrix ι ι ℝ} {A' B' : Matrix ι ι ℝ} {β : ℝ}
    (hA : HasMatrixDerivAt A A' β) (hB : HasMatrixDerivAt B B' β) :
    HasMatrixDerivAt (fun b ↦ A b + B b) (A' + B') β :=
  fun i k ↦ (hA i k).add (hB i k)

/-- Entrywise scalar-product rule for `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_smul {ι : Type*} {f : ℝ → ℝ} {f' : ℝ} {P : Matrix ι ι ℝ} {β : ℝ}
    (hf : HasDerivAt f f' β) :
    HasMatrixDerivAt (fun b ↦ f b • P) (f' • P) β :=
  fun i k ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using hf.mul_const (P i k)

/-- Non-commutative product rule `(A B)' = A' B + A B'` for entrywise `HasMatrixDerivAt`. -/
theorem hasMatrixDerivAt_mul {ι : Type*} [Fintype ι]
    {A B : ℝ → Matrix ι ι ℝ} {A' B' : Matrix ι ι ℝ} {β : ℝ}
    (hA : HasMatrixDerivAt A A' β) (hB : HasMatrixDerivAt B B' β) :
    HasMatrixDerivAt (fun b ↦ A b * B b) (A' * B β + A β * B') β := by
  intro i k
  have hsum : HasDerivAt (fun b ↦ ∑ l : ι, A b i l * B b l k)
      (∑ l : ι, (A' i l * B β l k + A β i l * B' l k)) β :=
    HasDerivAt.fun_sum fun l _ ↦ (hA i l).mul (hB l k)
  have heq : ∑ l : ι, (A' i l * B β l k + A β i l * B' l k) =
      (A' * B β + A β * B') i k := by
    rw [Finset.sum_add_distrib]
    rfl
  rw [heq] at hsum
  exact hsum

/-- **Exact Non-Commutative Matrix Power Derivative (General `Fintype`)**:
    For every `N : ℕ`, `(T^N)'(β) = ∑_{j < N} T(β)^j * T'(β) * T(β)^(N - 1 - j)`. -/
theorem hasMatrixDerivAt_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ) (β : ℝ)
    (hT : HasMatrixDerivAt T T' β) (N : ℕ) :
    HasMatrixDerivAt (fun b ↦ T b ^ N)
      (∑ j ∈ Finset.range N, T β ^ j * T' * T β ^ (N - 1 - j)) β := by
  induction N with
  | zero =>
    intro i k
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
    exact hasDerivAt_const β ((1 : Matrix ι ι ℝ) i k)
  | succ n ih =>
    have hmul := hasMatrixDerivAt_mul ih hT
    have halg :
        (∑ j ∈ Finset.range n, T β ^ j * T' * T β ^ (n - 1 - j)) * T β + T β ^ n * T' =
          ∑ j ∈ Finset.range (n + 1), T β ^ j * T' * T β ^ (n + 1 - 1 - j) := by
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - 1 - j + 1 = n - j := by omega
      rw [Matrix.mul_assoc (T β ^ j * T') (T β ^ (n - 1 - j)) (T β),
        ← pow_succ (T β) (n - 1 - j), hexp]
    intro i k
    simpa only [pow_succ, halg] using hmul i k

/-- **Exact Non-Commutative Matrix Power Derivative on `Matrix (Fin m) (Fin m) ℝ`**
    indexed over `Fin N` (`N ≥ 1`), with zero eigenvalue differentiation. -/
theorem matrix_pow_hasDerivAt {m : ℕ}
    (T T' : ℝ → Matrix (Fin m) (Fin m) ℝ) (β : ℝ)
    (hT : ∀ i k : Fin m, HasDerivAt (fun b ↦ T b i k) (T' β i k) β)
    {N : ℕ} (_hN : 1 ≤ N) :
    HasMatrixDerivAt (fun b ↦ T b ^ N)
      (∑ j : Fin N, T β ^ (j : ℕ) * T' β * T β ^ (N - 1 - (j : ℕ))) β := by
  have hpow := hasMatrixDerivAt_pow T (T' β) β hT N
  have hsum : (∑ j : Fin N, T β ^ (j : ℕ) * T' β * T β ^ (N - 1 - (j : ℕ))) =
      ∑ j ∈ Finset.range N, T β ^ j * T' β * T β ^ (N - 1 - j) :=
    Fin.sum_univ_eq_sum_range (fun j ↦ T β ^ j * T' β * T β ^ (N - 1 - j)) N
  rwa [← hsum] at hpow

/-- Derivative of `Matrix.trace` from entrywise `HasMatrixDerivAt`. -/
theorem hasDerivAt_matrix_trace {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {β : ℝ}
    (hA : HasMatrixDerivAt A A' β) :
    HasDerivAt (fun b ↦ Matrix.trace (A b)) (Matrix.trace A') β := by
  unfold Matrix.trace Matrix.diag
  exact HasDerivAt.fun_sum fun i _ ↦ hA i i

/-- **Cyclic Trace Power Derivative Identity (General `Fintype`)**:
    For every `N ≥ 1`, `d/db Tr(T(b)^N)|_{b=β} = N * Tr(T(β)^(N - 1) * T'(β))`, proved purely by
    telescoping non-commutative Leibniz rule + `Matrix.trace_mul_comm` (no eigenvalues differentiated). -/
theorem hasDerivAt_trace_pow_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ) (β : ℝ)
    (hT : HasMatrixDerivAt T T' β) {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun b ↦ Matrix.trace (T b ^ N))
      ((N : ℝ) * Matrix.trace (T β ^ (N - 1) * T')) β := by
  have htr := hasDerivAt_matrix_trace (hasMatrixDerivAt_pow T T' β hT N)
  have hcyc : Matrix.trace (∑ j ∈ Finset.range N, T β ^ j * T' * T β ^ (N - 1 - j)) =
      (N : ℝ) * Matrix.trace (T β ^ (N - 1) * T') := by
    rw [Matrix.trace_sum]
    have hterm : ∀ j ∈ Finset.range N,
        Matrix.trace (T β ^ j * T' * T β ^ (N - 1 - j)) =
          Matrix.trace (T β ^ (N - 1) * T') := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hexp : N - 1 - j + j = N - 1 := by omega
      calc Matrix.trace ((T β ^ j * T') * T β ^ (N - 1 - j))
          = Matrix.trace (T β ^ (N - 1 - j) * (T β ^ j * T')) :=
            Matrix.trace_mul_comm (T β ^ j * T') (T β ^ (N - 1 - j))
        _ = Matrix.trace ((T β ^ (N - 1 - j) * T β ^ j) * T') := by
            rw [Matrix.mul_assoc]
        _ = Matrix.trace (T β ^ (N - 1 - j + j) * T') := by
            rw [← pow_add]
        _ = Matrix.trace (T β ^ (N - 1) * T') := by
            rw [hexp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hcyc] at htr

/-- **Cyclic Trace Power Derivative Identity on `Matrix (Fin m) (Fin m) ℝ`**:
    Exact signature requested for `T : ℝ → Matrix (Fin m) (Fin m) ℝ` and `N ≥ 1`. -/
theorem hasDerivAt_trace_pow {m : ℕ}
    (T T' : ℝ → Matrix (Fin m) (Fin m) ℝ) (β : ℝ)
    (hT : ∀ i k : Fin m, HasDerivAt (fun b ↦ T b i k) (T' β i k) β)
    {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun b ↦ Matrix.trace (T b ^ N))
      ((N : ℝ) * Matrix.trace (T β ^ (N - 1) * T' β)) β :=
  hasDerivAt_trace_pow_general T (T' β) β hT hN

/-- Helper: powers of `U * diagonal d * Uᴴ` when `Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
lemma conj_diagonal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hUUh : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    (d : ι → ℝ) (r : ℕ) :
    (U * Matrix.diagonal d * Uᴴ) ^ r = U * Matrix.diagonal (fun k ↦ d k ^ r) * Uᴴ := by
  induction r with
  | zero =>
    simpa [Matrix.diagonal_one] using hUUh.symm
  | succ r ih =>
    rw [pow_succ, ih]
    calc (U * Matrix.diagonal (fun k ↦ d k ^ r) * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
        = U * Matrix.diagonal (fun k ↦ d k ^ r) * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ d k ^ r) * Matrix.diagonal d) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ d k ^ (r + 1)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]

/-- **Single-Point Spectral Feynman–Hellmann Trace Formula (`TASKS.md` Row 1 Item 2)**:
    If `T` is entrywise differentiable at `β` and `T β` is Hermitian AT THE SINGLE POINT `β`
    (with NO assumption that `T b` is diagonalizable smoothly in `b`, and NO eigenvalue derivatives!),
    then `(d/db Tr(T(b)^N))|_{b=β} = N * ∑_k λ_k(β)^(N - 1) * (Uᴴ * T' * U)_{kk}`. -/
theorem hasDerivAt_trace_pow_feynman_hellmann {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ) (β : ℝ)
    (hT : HasMatrixDerivAt T T' β) (hHerm : (T β).IsHermitian)
    {N : ℕ} (hN : 1 ≤ N) :
    let U : Matrix ι ι ℝ := hHerm.eigenvectorUnitary.1
    HasDerivAt (fun b ↦ Matrix.trace (T b ^ N))
      ((N : ℝ) * ∑ k : ι, (hHerm.eigenvalues k) ^ (N - 1) * (Uᴴ * T' * U) k k) β := by
  intro U
  have hbase := hasDerivAt_trace_pow_general T T' β hT hN
  have hspec : T β = U * Matrix.diagonal hHerm.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hHerm.spectral_theorem
  have hUhU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hHerm.eigenvectorUnitary.2).1
  have hUUh : U * Uᴴ = 1 := (Unitary.mem_iff.mp hHerm.eigenvectorUnitary.2).2
  have hpow : T β ^ (N - 1) = U * Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k) ^ (N - 1)) * Uᴴ := by
    conv_lhs => rw [hspec]
    exact conj_diagonal_pow U hUUh hUhU hHerm.eigenvalues (N - 1)
  have htr_eq : Matrix.trace (T β ^ (N - 1) * T') =
      ∑ k : ι, (hHerm.eigenvalues k) ^ (N - 1) * (Uᴴ * T' * U) k k := by
    rw [hpow]
    calc Matrix.trace (U * Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k) ^ (N - 1)) * Uᴴ * T')
        = Matrix.trace (U * (Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k) ^ (N - 1)) * (Uᴴ * T'))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k) ^ (N - 1)) * (Uᴴ * T')) * U) :=
            Matrix.trace_mul_comm U _
      _ = Matrix.trace (Matrix.diagonal (fun k ↦ (hHerm.eigenvalues k) ^ (N - 1)) * (Uᴴ * T' * U)) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, (hHerm.eigenvalues k) ^ (N - 1) * (Uᴴ * T' * U) k k := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rwa [htr_eq] at hbase

/-! ## Section 2. Concrete Eigenvalue-Crossing Control at `b = 0` -/

/-- Symmetric `2 × 2` family `T_cross(b) = !![b, 0; 0, -b]` whose ordered eigenvalues `|b|` and `-|b|`
    cross non-differentiably at `b = 0`, yet whose trace powers are differentiable everywhere by
    `hasDerivAt_trace_pow`. -/
def crossingFamily (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b, 0; 0, -b]

def crossingFamilyDeriv (_b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 0, -1]

theorem crossingFamily_trace_pow_deriv_at_zero (N : ℕ) (hN : 1 ≤ N) :
    HasDerivAt (fun b ↦ Matrix.trace (crossingFamily b ^ N))
      ((N : ℝ) * Matrix.trace (crossingFamily 0 ^ (N - 1) * crossingFamilyDeriv 0)) 0 ∧
    ¬ DifferentiableAt ℝ (fun b : ℝ ↦ |b|) 0 := by
  refine ⟨hasDerivAt_trace_pow crossingFamily crossingFamilyDeriv 0 (fun i k ↦ ?_) hN,
    not_differentiableAt_abs_zero⟩
  fin_cases i <;> fin_cases k <;> simp [crossingFamily, crossingFamilyDeriv]
  · exact hasDerivAt_id 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · simpa using (hasDerivAt_id (0 : ℝ)).fun_neg

/-! ## Section 3. Orthogonal Ground/Excited Split & Aggregate Feynman–Hellmann Wrapper -/

/-- Orthogonal ground/excited block decomposition `T(b) = λ₀(b) • P₀ + B(b)` where `P₀` is an
    idempotent unit-trace ground projector (`P₀² = P₀`, `Tr P₀ = 1`) annihilating the excited
    block `B(b)` (`P₀ * B(b) = 0`, `B(b) * P₀ = 0`). -/
structure OrthogonalGroundExcitedSplit (m : ℕ) where
  T : ℝ → Matrix (Fin m) (Fin m) ℝ
  P₀ : Matrix (Fin m) (Fin m) ℝ
  lam0 : ℝ → ℝ
  B : ℝ → Matrix (Fin m) (Fin m) ℝ
  hP₀_idem : P₀ * P₀ = P₀
  hP₀_trace : Matrix.trace P₀ = 1
  hPB : ∀ b : ℝ, P₀ * B b = 0
  hBP : ∀ b : ℝ, B b * P₀ = 0
  hsplit : ∀ b : ℝ, T b = lam0 b • P₀ + B b

/-- Exact block power separation: `(λ₀(b) P₀ + B(b))^N = λ₀(b)^N P₀ + B(b)^N` for all `N ≥ 1`. -/
theorem OrthogonalGroundExcitedSplit.pow_eq {m : ℕ} (S : OrthogonalGroundExcitedSplit m)
    (b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    S.T b ^ N = (S.lam0 b) ^ N • S.P₀ + S.B b ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction k with
  | zero =>
    simp [S.hsplit b]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [pow_succ (S.T b) (k + 1), ih hk1, S.hsplit b]
    calc ((S.lam0 b) ^ (k + 1) • S.P₀ + S.B b ^ (k + 1)) * (S.lam0 b • S.P₀ + S.B b)
        = ((S.lam0 b) ^ (k + 1) • S.P₀) * (S.lam0 b • S.P₀) +
            ((S.lam0 b) ^ (k + 1) • S.P₀) * S.B b +
            S.B b ^ (k + 1) * (S.lam0 b • S.P₀) +
            S.B b ^ (k + 1) * S.B b := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
            abel
      _ = (S.lam0 b) ^ (k + 1 + 1) • S.P₀ + S.B b ^ (k + 1 + 1) := by
            have h1 : ((S.lam0 b) ^ (k + 1) • S.P₀) * (S.lam0 b • S.P₀) =
                (S.lam0 b) ^ (k + 1 + 1) • S.P₀ := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, S.hP₀_idem, ← pow_succ]
            have h2 : ((S.lam0 b) ^ (k + 1) • S.P₀) * S.B b = 0 := by
              rw [Matrix.smul_mul, S.hPB b, smul_zero]
            have h3 : S.B b ^ (k + 1) * (S.lam0 b • S.P₀) = 0 := by
              rw [Matrix.mul_smul, pow_succ (S.B b) k, Matrix.mul_assoc, S.hBP b,
                Matrix.mul_zero, smul_zero]
            rw [h1, h2, h3, add_zero, add_zero, ← pow_succ (S.B b) (k + 1)]

/-- Partition trace decomposition `Tr(T(b)^N) = λ₀(b)^N * (1 + R_N(b))` with excited ratio
    `R_N(b) = Tr(B(b)^N) / λ₀(b)^N`. -/
def OrthogonalGroundExcitedSplit.excitedRatio {m : ℕ} (S : OrthogonalGroundExcitedSplit m)
    (N : ℕ) (b : ℝ) : ℝ :=
  Matrix.trace (S.B b ^ N) / (S.lam0 b) ^ N

theorem OrthogonalGroundExcitedSplit.trace_pow_eq_ground_mul_one_add {m : ℕ}
    (S : OrthogonalGroundExcitedSplit m) {b : ℝ} (hlam : S.lam0 b ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Matrix.trace (S.T b ^ N) = (S.lam0 b) ^ N * (1 + S.excitedRatio N b) := by
  rw [S.pow_eq b hN, Matrix.trace_add, Matrix.trace_smul, S.hP₀_trace, smul_eq_mul, mul_one]
  unfold excitedRatio
  have hpow : (S.lam0 b) ^ N ≠ 0 := pow_ne_zero N hlam
  field_simp [hpow]

/-- Exact derivative of the excited block trace ratio `R_N(b) = Tr(B(b)^N) / λ₀(b)^N`, computed
    purely from `Tr(B(β)^(N-1) B'(β))` and `λ₀'(β)` with zero excited-eigenvalue differentiation. -/
theorem OrthogonalGroundExcitedSplit.hasDerivAt_excitedRatio {m : ℕ}
    (S : OrthogonalGroundExcitedSplit m) {B' : Matrix (Fin m) (Fin m) ℝ} {lam0' β : ℝ}
    (hB : HasMatrixDerivAt S.B B' β) (hlam0 : HasDerivAt S.lam0 lam0' β)
    (hpos : 0 < S.lam0 β) {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (S.excitedRatio N)
      (((N : ℝ) * Matrix.trace (S.B β ^ (N - 1) * B') * S.lam0 β -
          (N : ℝ) * Matrix.trace (S.B β ^ N) * lam0') / (S.lam0 β) ^ (N + 1)) β := by
  unfold excitedRatio
  have hnum := hasDerivAt_trace_pow_general S.B B' β hB hN
  have hden : HasDerivAt (fun b ↦ (S.lam0 b) ^ N) ((N : ℝ) * (S.lam0 β) ^ (N - 1) * lam0') β := by
    simpa [mul_assoc] using hlam0.fun_pow N
  have hpow_ne : (S.lam0 β) ^ N ≠ 0 := pow_ne_zero N hpos.ne'
  have hdiv := hnum.div hden hpow_ne
  have heq :
      ((N : ℝ) * Matrix.trace (S.B β ^ (N - 1) * B') * (S.lam0 β) ^ N -
          Matrix.trace (S.B β ^ N) * ((N : ℝ) * (S.lam0 β) ^ (N - 1) * lam0')) /
        ((S.lam0 β) ^ N) ^ 2 =
      ((N : ℝ) * Matrix.trace (S.B β ^ (N - 1) * B') * S.lam0 β -
          (N : ℝ) * Matrix.trace (S.B β ^ N) * lam0') / (S.lam0 β) ^ (N + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, by omega⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hk_ne : (S.lam0 β) ^ k ≠ 0 := pow_ne_zero k hpos.ne'
    have h1_ne : S.lam0 β ≠ 0 := hpos.ne'
    simp only [pow_succ]
    field_simp [hk_ne, h1_ne]
  rwa [heq] at hdiv

/-- **General Aggregate Feynman–Hellmann Wrapper Feeding `logSlope_of_aggregate`**:
    Given ANY differentiable matrix family `T : ℝ → Matrix ι ι ℝ` (`HasMatrixDerivAt T T' β`),
    positive ground scale `lam0 : ℝ → ℝ` (`HasDerivAt lam0 lam0' β`, `0 < lam0 β`), and excited
    remainder functions `R_N, R_2N : ℝ → ℝ` satisfying `Z_N(b) = Tr(T(b)^N) = λ₀(b)^N (1 + R_N(b))`
    and `Z_{2N}(b) = Tr(T(b)^{2N}) = λ₀(b)^{2N} (1 + R_{2N}(b))` (with `lam0 b > 0` near `β`),
    derives `HasDerivAt R_N` and `HasDerivAt R_2N` purely from cyclic trace derivatives (never
    differentiating crossing eigenvalues) and feeds `Aperanton.GibbsDefectControl.logSlope_of_aggregate`
    directly to conclude `A'(β) ≤ c₁ * C * A(β) * log(1 / A(β))` both for the excited defect
    and for the raw partition defect `2 log Tr(T^N) - log Tr(T^{2N})`. -/
theorem transfer_feynman_hellmann_logSlope_of_aggregate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ)
    (lam0 R_N R_2N : ℝ → ℝ) {lam0' W C c₁ β : ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (hT : HasMatrixDerivAt T T' β)
    (hlam0 : HasDerivAt lam0 lam0' β) (hlam0_pos : 0 < lam0 β)
    (hlam0_nhds : ∀ᶠ b in nhds β, 0 < lam0 b)
    (hZN : ∀ᶠ b in nhds β, Matrix.trace (T b ^ N) = (lam0 b) ^ N * (1 + R_N b))
    (hZ2N : ∀ᶠ b in nhds β, Matrix.trace (T b ^ (2 * N)) = (lam0 b) ^ (2 * N) * (1 + R_2N b))
    (hRN0 : 0 ≤ R_N β) (hR2N0 : 0 ≤ R_2N β)
    (hc₁ : 0 ≤ c₁) (hW : 0 ≤ W)
    (hS_bound :
      ((N : ℝ) * Matrix.trace (T β ^ (N - 1) * T') * lam0 β -
          (N : ℝ) * Matrix.trace (T β ^ N) * lam0') / (lam0 β) ^ (N + 1) ≤ c₁ * W)
    (hQ_bound :
      0 ≤ (((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N - 1) * T') * lam0 β -
          ((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N)) * lam0') / (lam0 β) ^ (2 * N + 1))
    (hstatic :
      2 * W ≤ C * ((2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β)) *
        Real.log (1 / (2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β))))) :
    ∃ A' : ℝ,
      HasDerivAt (fun b ↦ 2 * Real.log (1 + R_N b) - Real.log (1 + R_2N b)) A' β ∧
      HasDerivAt (fun b ↦ 2 * Real.log (Matrix.trace (T b ^ N)) -
        Real.log (Matrix.trace (T b ^ (2 * N)))) A' β ∧
      A' ≤ c₁ * C * ((2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β)) *
        Real.log (1 / (2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β)))) := by
  have h2N : 1 ≤ 2 * N := by omega
  have htrN := hasDerivAt_trace_pow_general T T' β hT hN
  have htr2N := hasDerivAt_trace_pow_general T T' β hT h2N
  have hpowN : HasDerivAt (fun b ↦ (lam0 b) ^ N) ((N : ℝ) * (lam0 β) ^ (N - 1) * lam0') β := by
    simpa [mul_assoc] using hlam0.fun_pow N
  have hpow2N : HasDerivAt (fun b ↦ (lam0 b) ^ (2 * N))
      (((2 * N : ℕ) : ℝ) * (lam0 β) ^ (2 * N - 1) * lam0') β := by
    have hp := hlam0.fun_pow (2 * N)
    push_cast
    simpa [mul_assoc] using hp
  have hdivN_raw := (htrN.div hpowN (pow_ne_zero N hlam0_pos.ne')).sub_const 1
  have hdiv2N_raw := (htr2N.div hpow2N (pow_ne_zero (2 * N) hlam0_pos.ne')).sub_const 1
  have hsimp_quot : ∀ (M : ℕ) (hM : 1 ≤ M) (X Y : ℝ),
      ((M : ℝ) * X * (lam0 β) ^ M - Y * ((M : ℝ) * (lam0 β) ^ (M - 1) * lam0')) /
          ((lam0 β) ^ M) ^ 2 =
        ((M : ℝ) * X * lam0 β - (M : ℝ) * Y * lam0') / (lam0 β) ^ (M + 1) := by
    intro M hM X Y
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k + 1 := ⟨M - 1, by omega⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hk_ne : (lam0 β) ^ k ≠ 0 := pow_ne_zero k hlam0_pos.ne'
    have h1_ne : lam0 β ≠ 0 := hlam0_pos.ne'
    simp only [pow_succ]
    field_simp [hk_ne, h1_ne]
  rw [hsimp_quot N hN] at hdivN_raw
  rw [hsimp_quot (2 * N) h2N] at hdiv2N_raw
  have hRN_eq : (fun b ↦ Matrix.trace (T b ^ N) / (lam0 b) ^ N - 1) =ᶠ[nhds β] R_N := by
    filter_upwards [hlam0_nhds, hZN] with b hb_pos hb_Z
    have hp : (lam0 b) ^ N ≠ 0 := pow_ne_zero N hb_pos.ne'
    rw [hb_Z, mul_div_cancel_left₀ _ hp, add_sub_cancel_left]
  have hR2N_eq : (fun b ↦ Matrix.trace (T b ^ (2 * N)) / (lam0 b) ^ (2 * N) - 1) =ᶠ[nhds β] R_2N := by
    filter_upwards [hlam0_nhds, hZ2N] with b hb_pos hb_Z
    have hp : (lam0 b) ^ (2 * N) ≠ 0 := pow_ne_zero (2 * N) hb_pos.ne'
    rw [hb_Z, mul_div_cancel_left₀ _ hp, add_sub_cancel_left]
  have hRN_deriv : HasDerivAt R_N
      (((N : ℝ) * Matrix.trace (T β ^ (N - 1) * T') * lam0 β -
          (N : ℝ) * Matrix.trace (T β ^ N) * lam0') / (lam0 β) ^ (N + 1)) β :=
    hdivN_raw.congr_of_eventuallyEq hRN_eq.symm
  have hR2N_deriv : HasDerivAt R_2N
      ((((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N - 1) * T') * lam0 β -
          ((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N)) * lam0') / (lam0 β) ^ (2 * N + 1)) β :=
    hdiv2N_raw.congr_of_eventuallyEq hR2N_eq.symm
  obtain ⟨A', hA'_exc, hA'_le⟩ :=
    Aperanton.GibbsDefectControl.logSlope_of_aggregate
      hRN_deriv hR2N_deriv hRN0 hR2N0 hQ_bound hc₁ hW hS_bound hstatic
  have hRN_cont : ContinuousAt R_N β := hRN_deriv.continuousAt
  have hR2N_cont : ContinuousAt R_2N β := hR2N_deriv.continuousAt
  have h1RN_pos : ∀ᶠ b in nhds β, 0 < 1 + R_N b :=
    (show ContinuousAt (fun b ↦ 1 + R_N b) β from continuousAt_const.add hRN_cont).eventually
      (lt_mem_nhds (by linarith))
  have h1R2N_pos : ∀ᶠ b in nhds β, 0 < 1 + R_2N b :=
    (show ContinuousAt (fun b ↦ 1 + R_2N b) β from continuousAt_const.add hR2N_cont).eventually
      (lt_mem_nhds (by linarith))
  have hvac_cancel :
      (fun b ↦ 2 * Real.log (1 + R_N b) - Real.log (1 + R_2N b)) =ᶠ[nhds β]
        (fun b ↦ 2 * Real.log (Matrix.trace (T b ^ N)) -
          Real.log (Matrix.trace (T b ^ (2 * N)))) := by
    filter_upwards [hlam0_nhds, hZN, hZ2N, h1RN_pos, h1R2N_pos] with b hb_pos hb_ZN hb_Z2N h1N h12N
    rw [hb_ZN, hb_Z2N]
    have hpN : 0 < (lam0 b) ^ N := pow_pos hb_pos N
    have hp2N : 0 < (lam0 b) ^ (2 * N) := pow_pos hb_pos (2 * N)
    rw [Real.log_mul hpN.ne' h1N.ne', Real.log_mul hp2N.ne' h12N.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  exact ⟨A', hA'_exc, hA'_exc.congr_of_eventuallyEq hvac_cancel.symm, hA'_le⟩

/-- **Orthogonal-Block Specialization Feeding `logSlope_of_aggregate`** on `Matrix (Fin m) (Fin m) ℝ`. -/
theorem OrthogonalGroundExcitedSplit.logSlope_of_block_traces {m : ℕ}
    (S : OrthogonalGroundExcitedSplit m) {B' : Matrix (Fin m) (Fin m) ℝ}
    {lam0' W C c₁ β : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hB : HasMatrixDerivAt S.B B' β)
    (hlam0 : HasDerivAt S.lam0 lam0' β) (hlam0_pos : 0 < S.lam0 β)
    (hBN0 : 0 ≤ S.excitedRatio N β) (hB2N0 : 0 ≤ S.excitedRatio (2 * N) β)
    (hc₁ : 0 ≤ c₁) (hW : 0 ≤ W)
    (hS_bound :
      ((N : ℝ) * Matrix.trace (S.B β ^ (N - 1) * B') * S.lam0 β -
          (N : ℝ) * Matrix.trace (S.B β ^ N) * lam0') / (S.lam0 β) ^ (N + 1) ≤ c₁ * W)
    (hQ_bound :
      0 ≤ (((2 * N : ℕ) : ℝ) * Matrix.trace (S.B β ^ (2 * N - 1) * B') * S.lam0 β -
          ((2 * N : ℕ) : ℝ) * Matrix.trace (S.B β ^ (2 * N)) * lam0') / (S.lam0 β) ^ (2 * N + 1))
    (hstatic :
      2 * W ≤ C * ((2 * Real.log (1 + S.excitedRatio N β) - Real.log (1 + S.excitedRatio (2 * N) β)) *
        Real.log (1 / (2 * Real.log (1 + S.excitedRatio N β) -
          Real.log (1 + S.excitedRatio (2 * N) β))))) :
    ∃ A' : ℝ,
      HasDerivAt (fun b ↦ 2 * Real.log (1 + S.excitedRatio N b) -
        Real.log (1 + S.excitedRatio (2 * N) b)) A' β ∧
      HasDerivAt (fun b ↦ 2 * Real.log (Matrix.trace (S.T b ^ N)) -
        Real.log (Matrix.trace (S.T b ^ (2 * N)))) A' β ∧
      A' ≤ c₁ * C * ((2 * Real.log (1 + S.excitedRatio N β) -
          Real.log (1 + S.excitedRatio (2 * N) β)) *
        Real.log (1 / (2 * Real.log (1 + S.excitedRatio N β) -
          Real.log (1 + S.excitedRatio (2 * N) β)))) := by
  have h2N : 1 ≤ 2 * N := by omega
  have hRN_deriv := S.hasDerivAt_excitedRatio hB hlam0 hlam0_pos hN
  have hR2N_deriv := S.hasDerivAt_excitedRatio hB hlam0 hlam0_pos h2N
  obtain ⟨A', hA'_exc, hA'_le⟩ :=
    Aperanton.GibbsDefectControl.logSlope_of_aggregate
      hRN_deriv hR2N_deriv hBN0 hB2N0 hQ_bound hc₁ hW hS_bound hstatic
  have hlam0_nhds : ∀ᶠ b in nhds β, 0 < S.lam0 b :=
    hlam0.continuousAt.eventually (lt_mem_nhds hlam0_pos)
  have h1N_pos : ∀ᶠ b in nhds β, 0 < 1 + S.excitedRatio N b :=
    (show ContinuousAt (fun b ↦ 1 + S.excitedRatio N b) β from
      continuousAt_const.add hRN_deriv.continuousAt).eventually (lt_mem_nhds (by linarith))
  have h12N_pos : ∀ᶠ b in nhds β, 0 < 1 + S.excitedRatio (2 * N) b :=
    (show ContinuousAt (fun b ↦ 1 + S.excitedRatio (2 * N) b) β from
      continuousAt_const.add hR2N_deriv.continuousAt).eventually (lt_mem_nhds (by linarith))
  have hvac_cancel :
      (fun b ↦ 2 * Real.log (1 + S.excitedRatio N b) -
          Real.log (1 + S.excitedRatio (2 * N) b)) =ᶠ[nhds β]
        (fun b ↦ 2 * Real.log (Matrix.trace (S.T b ^ N)) -
          Real.log (Matrix.trace (S.T b ^ (2 * N)))) := by
    filter_upwards [hlam0_nhds, h1N_pos, h12N_pos] with b hb h1 h2
    rw [S.trace_pow_eq_ground_mul_one_add hb.ne' hN,
      S.trace_pow_eq_ground_mul_one_add hb.ne' h2N]
    have hpN : 0 < (S.lam0 b) ^ N := pow_pos hb N
    have hp2N : 0 < (S.lam0 b) ^ (2 * N) := pow_pos hb (2 * N)
    rw [Real.log_mul hpN.ne' h1.ne', Real.log_mul hp2N.ne' h2.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  exact ⟨A', hA'_exc, hA'_exc.congr_of_eventuallyEq hvac_cancel.symm, hA'_le⟩

/-! ## Section 4. Standalone `LatticeGaugeModel4D` `gramSlice` Spectral Partition Extraction
    (`TASKS.md` Row 1 Item 8) -/

section LatticeGramSliceExtraction

open Aperanton.LatticeGaugeModel4D

/-- **Standalone `gramSlice` Ground + Excited Spectral Extraction (`TASKS.md` Row 1 Item 8)**:
    Extracts cleanly from `Aperanton.LatticeGaugeModel4D` that for every compact group `G`,
    continuous unitary representation `R : ContUnitaryRep G d`, coupling `β ≥ 0`, truncation
    degree `K`, and 3D spatial torus `M`, there exist a ground-mode index `i₀ : SliceMode M d K`,
    strictly positive ground eigenvalue `lam0 = hT.eigenvalues i₀ > 0`, and normalized excited
    ratios `q : SliceMode M d K → ℝ` (`0 ≤ q i ≤ 1`) such that for EVERY temporal extent `n ≥ 1`,
      `polyPartition4D G R β K (cons4 n M) = lam0 ^ n * (1 + ∑ i ∈ univ.erase i₀, (q i) ^ n)`,
    and for EVERY `L ≥ 1`,
      `polyAxis0Defect G R β K L M = 2 * log(1 + rn L) - log(1 + rn (2 * L))`
    matching the exact input shape of `Aperanton.GibbsDefectControl.logSlope_of_aggregate`. -/
theorem polyPartition4D_eq_ground_mul_one_add_excited
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d K : ℕ} (R : Aperanton.ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    [DecidableEq (SliceMode M d K)] :
    let hT := gramSlice_isHermitian G M R β (K := K)
    ∃ (i₀ : SliceMode M d K),
      let lam0 : ℝ := hT.eigenvalues i₀
      let S_rest : Finset (SliceMode M d K) := Finset.univ.erase i₀
      let q : SliceMode M d K → ℝ := fun i ↦ hT.eigenvalues i / lam0
      let rn : ℕ → ℝ := fun n ↦ ∑ i ∈ S_rest, (q i) ^ n
      0 < lam0 ∧
      (∀ i ∈ S_rest, 0 ≤ q i ∧ q i ≤ 1) ∧
      (∀ n : ℕ, 0 ≤ rn n) ∧
      (∀ (n : ℕ) (hn : 0 < n),
        letI : NeZero n := ⟨hn.ne'⟩
        polyPartition4D G R β K (cons4 n M) = lam0 ^ n * (1 + rn n)) ∧
      (∀ (L : ℕ) (hL : 0 < L),
        letI : NeZero L := ⟨hL.ne'⟩
        polyAxis0Defect G R β K L M =
          2 * Real.log (1 + rn L) - Real.log (1 + rn (2 * L))) := by
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  have htr1 : 1 ≤ (T ^ 1).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
    rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
  rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT 1] at htr1
  simp only [pow_one] at htr1
  have hne_univ : (Finset.univ : Finset (SliceMode M d K)).Nonempty :=
    ⟨fun _ ↦ default, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues hne_univ
  refine ⟨i₀, ?_⟩
  set lam0 : ℝ := hT.eigenvalues i₀
  have hlam0_pos : 0 < lam0 := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ i : SliceMode M d K, hT.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle
    linarith
  set S_rest := (Finset.univ : Finset (SliceMode M d K)).erase i₀
  set q : SliceMode M d K → ℝ := fun i ↦ hT.eigenvalues i / lam0
  have hq0 : ∀ i ∈ S_rest, 0 ≤ q i := fun i _ ↦
    div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
  have hq1 : ∀ i ∈ S_rest, q i ≤ 1 := fun i _ ↦
    (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
  set rn : ℕ → ℝ := fun n ↦ ∑ i ∈ S_rest, (q i) ^ n
  have hrn_nn : ∀ n : ℕ, 0 ≤ rn n := fun n ↦
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi) n
  have htrace_decomp : ∀ (n : ℕ) (hn : 0 < n),
      letI : NeZero n := ⟨hn.ne'⟩
      polyPartition4D G R β K (cons4 n M) = lam0 ^ n * (1 + rn n) := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [polyPartition4D_eq_trace_pow G R hβ m M,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (m + 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    dsimp only [rn, S_rest]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam0_pos.ne')]
  have hdef_eq : ∀ (L : ℕ) (hL : 0 < L),
      letI : NeZero L := ⟨hL.ne'⟩
      polyAxis0Defect G R β K L M =
        2 * Real.log (1 + rn L) - Real.log (1 + rn (2 * L)) := by
    intro L hL
    have : NeZero L := ⟨hL.ne'⟩
    have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
    unfold polyAxis0Defect
    rw [htrace_decomp L hL, htrace_decomp (2 * L) h2L]
    have hpL : 0 < lam0 ^ L := pow_pos hlam0_pos L
    have hp2L : 0 < lam0 ^ (2 * L) := pow_pos hlam0_pos (2 * L)
    have h1L : 0 < 1 + rn L := add_pos_of_pos_of_nonneg one_pos (hrn_nn L)
    have h12L : 0 < 1 + rn (2 * L) := add_pos_of_pos_of_nonneg one_pos (hrn_nn (2 * L))
    rw [Real.log_mul hpL.ne' h1L.ne', Real.log_mul hp2L.ne' h12L.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  exact ⟨hlam0_pos, fun i hi ↦ ⟨hq0 i hi, hq1 i hi⟩, hrn_nn, htrace_decomp, hdef_eq⟩

end LatticeGramSliceExtraction


end

end Aperanton.TempleKatoFeynmanHellmann4D
