/-
  Aperanton/MultiPointOSWightman.lean -- ΔΙΟΡΘΩΣΙΣ (`diorthosis` / `ymlg_`), Module 3:
    Multi-Step Osterwalder–Schrader Semigroup Contraction on `OSHilbert D`,
    Multi-Point Vacuum-Subtracted Exponential Clustering `exp(-Δ ∑_{j=0}^{m-1} t_j)` across
    `m` Euclidean Time Separations, and Multi-Variable Wightman Forward-Tube Continuity,
    Coordinatewise Holomorphy on `{Re ζ > 0}`, and Excited-Channel Exponential Decay.

  Serves: `DOCS/III-DIORTHOSIS-THE-CONTINUUM-WIGHTMAN-RESTORATION-PREREGISTRATION.md`,
          `STDLIB/scripts/diorthosis_gate.sh`.
  Honest Scope Boundary (Law 51):
    Classical mathematics (Osterwalder–Schrader 1973/1975 multi-time semigroup iteration and
    Laplace–Wightman forward-tube analyticity) carries `W = 0`. Multi-point exponential
    clustering takes the single-step `osSemigroup` spectral gap `hgap` on `Ω^⊥` (`Δ > 0`) as
    its explicit hypothesis, and is constructively inhabited on `twoStateMassiveOSData`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.MultiPointOSWightman

open Filter Set Topology Finset
open scoped RealInnerProductSpace

/-- Multi-step Osterwalder–Schrader operator-semigroup chain
    `T(t_0) A_0 T(t_1) A_1 ⋯ T(t_{m-1}) A_{m-1} ψ` on `OSHilbert D`. -/
noncomputable def osMultiStepChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) :
    ∀ (m : ℕ),
      (Fin m → (Aperanton.OSHilbert D →L[ℝ] Aperanton.OSHilbert D)) →
      (Fin m → ℝ) →
      Aperanton.OSHilbert D →
      Aperanton.OSHilbert D
  | 0, _, _, ψ => ψ
  | m + 1, A, t, ψ =>
      Aperanton.osSemigroup D (t 0)
        (A 0 (osMultiStepChain D m (fun j => A j.succ) (fun j => t j.succ) ψ))

/-- Connected vacuum-subtracted multi-step Osterwalder–Schrader chain
    `T(t_0) P_{Ω^⊥} A_0 ⋯ T(t_{m-1}) P_{Ω^⊥} A_{m-1} ψ` projecting onto `Ω^⊥` before each
    Euclidean time propagation step `T(t_j)`. -/
noncomputable def osMultiStepPerpChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) :
    ∀ (m : ℕ),
      (Fin m → (Aperanton.OSHilbert D →L[ℝ] Aperanton.OSHilbert D)) →
      (Fin m → ℝ) →
      Aperanton.OSHilbert D →
      Aperanton.OSHilbert D
  | 0, _, _, ψ => ψ
  | m + 1, A, t, ψ =>
      Aperanton.osSemigroup D (t 0)
        (Aperanton.osPerp D
          (A 0 (osMultiStepPerpChain D m (fun j => A j.succ) (fun j => t j.succ) ψ)))

/-- Vacuum orthogonality and Hilbert contraction `‖osPerp D φ‖ ≤ ‖φ‖` of `Aperanton.osPerp D`. -/
theorem osPerp_orth_and_norm_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (φ : Aperanton.OSHilbert D) :
    ⟪Aperanton.osVacuum D, Aperanton.osPerp D φ⟫ = 0 ∧
      ‖Aperanton.osPerp D φ‖ ≤ ‖φ‖ := by
  have horth : ⟪Aperanton.osVacuum D, Aperanton.osPerp D φ⟫ = 0 := by
    simp only [Aperanton.osPerp, inner_sub_right, inner_smul_right,
      Aperanton.osVacuum_inner_self, mul_one, sub_self]
  refine ⟨horth, ?_⟩
  have hpyth : ‖φ‖ ^ 2 =
      ‖Aperanton.osPerp D φ‖ ^ 2 + ⟪Aperanton.osVacuum D, φ⟫ ^ 2 := by
    have hsplit : φ = Aperanton.osPerp D φ + ⟪Aperanton.osVacuum D, φ⟫ • Aperanton.osVacuum D := by
      simp [Aperanton.osPerp]
    have horth' : ⟪Aperanton.osPerp D φ, Aperanton.osVacuum D⟫ = 0 := by
      rw [real_inner_comm]
      exact horth
    conv_lhs => rw [hsplit]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', Aperanton.osVacuum_inner_self, real_inner_self_eq_norm_sq]
    ring
  nlinarith [sq_nonneg ⟪Aperanton.osVacuum D, φ⟫,
    norm_nonneg (Aperanton.osPerp D φ), norm_nonneg φ]

/-- Multi-step OS semigroup operator norm bound: for `∀ j, 0 ≤ t j`,
    `‖osMultiStepChain D m A t ψ‖ ≤ (∏ j : Fin m, ‖A j‖) * ‖ψ‖`. -/
theorem osMultiStepChain_norm_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (m : ℕ)
    (A : Fin m → (Aperanton.OSHilbert D →L[ℝ] Aperanton.OSHilbert D))
    (t : Fin m → ℝ) (ψ : Aperanton.OSHilbert D)
    (ht : ∀ j : Fin m, 0 ≤ t j) :
    ‖osMultiStepChain D m A t ψ‖ ≤ (∏ j : Fin m, ‖A j‖) * ‖ψ‖ := by
  induction m with
  | zero =>
    simp [osMultiStepChain]
  | succ m ih =>
    simp only [osMultiStepChain]
    set tail := osMultiStepChain D m (fun j => A j.succ) (fun j => t j.succ) ψ
    have htail : ‖tail‖ ≤ (∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖ :=
      ih (fun j => A j.succ) (fun j => t j.succ) (fun j => ht j.succ)
    calc ‖Aperanton.osSemigroup D (t 0) (A 0 tail)‖
        ≤ ‖A 0 tail‖ := Aperanton.osSemigroup_norm_le D (ht 0) (A 0 tail)
      _ ≤ ‖A 0‖ * ‖tail‖ := ContinuousLinearMap.le_opNorm (A 0) tail
      _ ≤ ‖A 0‖ * ((∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left htail (norm_nonneg (A 0))
      _ = (‖A 0‖ * ∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖ := by ring
      _ = (∏ j : Fin (m + 1), ‖A j‖) * ‖ψ‖ := by rw [Fin.prod_univ_succ]

/-- Multi-point connected exponential clustering across `m` Euclidean time separations:
    whenever `osSemigroup D` contracts `Ω^⊥` at rate `Δ`, `osMultiStepPerpChain` decays as
    `exp(-Δ * ∑_{j=0}^{m-1} t_j) * (∏_{j=0}^{m-1} ‖A_j‖) * ‖ψ‖`. -/
theorem osMultiStepPerpChain_exponential_clustering {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (m : ℕ)
    (A : Fin m → (Aperanton.OSHilbert D →L[ℝ] Aperanton.OSHilbert D))
    (t : Fin m → ℝ) (ψ : Aperanton.OSHilbert D) (Δ : ℝ)
    (hgap : ∀ {s : ℝ}, 0 ≤ s → ∀ φ : Aperanton.OSHilbert D,
      ⟪Aperanton.osVacuum D, φ⟫ = 0 →
      ‖Aperanton.osSemigroup D s φ‖ ≤ Real.exp (-Δ * s) * ‖φ‖)
    (ht : ∀ j : Fin m, 0 ≤ t j) :
    ‖osMultiStepPerpChain D m A t ψ‖ ≤
      Real.exp (-Δ * ∑ j : Fin m, t j) * (∏ j : Fin m, ‖A j‖) * ‖ψ‖ := by
  induction m with
  | zero =>
    simp [osMultiStepPerpChain]
  | succ m ih =>
    simp only [osMultiStepPerpChain]
    set tail := osMultiStepPerpChain D m (fun j => A j.succ) (fun j => t j.succ) ψ
    have htail : ‖tail‖ ≤
        Real.exp (-Δ * ∑ j : Fin m, t j.succ) * (∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖ :=
      ih (fun j => A j.succ) (fun j => t j.succ) (fun j => ht j.succ)
    obtain ⟨horth, hperp_le⟩ := osPerp_orth_and_norm_le D (A 0 tail)
    have hstep0 : ‖Aperanton.osSemigroup D (t 0) (Aperanton.osPerp D (A 0 tail))‖ ≤
        Real.exp (-Δ * t 0) * ‖Aperanton.osPerp D (A 0 tail)‖ :=
      hgap (ht 0) (Aperanton.osPerp D (A 0 tail)) horth
    have hA0 : ‖Aperanton.osPerp D (A 0 tail)‖ ≤ ‖A 0‖ * ‖tail‖ :=
      le_trans hperp_le (ContinuousLinearMap.le_opNorm (A 0) tail)
    have hexp_sum : Real.exp (-Δ * t 0) * Real.exp (-Δ * ∑ j : Fin m, t j.succ) =
        Real.exp (-Δ * ∑ j : Fin (m + 1), t j) := by
      rw [← Real.exp_add, Fin.sum_univ_succ]
      congr 1
      ring
    calc ‖Aperanton.osSemigroup D (t 0) (Aperanton.osPerp D (A 0 tail))‖
        ≤ Real.exp (-Δ * t 0) * ‖Aperanton.osPerp D (A 0 tail)‖ := hstep0
      _ ≤ Real.exp (-Δ * t 0) * (‖A 0‖ * ‖tail‖) :=
          mul_le_mul_of_nonneg_left hA0 (Real.exp_pos _).le
      _ ≤ Real.exp (-Δ * t 0) *
            (‖A 0‖ * (Real.exp (-Δ * ∑ j : Fin m, t j.succ) *
              (∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail (norm_nonneg (A 0))) (Real.exp_pos _).le
      _ = (Real.exp (-Δ * t 0) * Real.exp (-Δ * ∑ j : Fin m, t j.succ)) *
            (‖A 0‖ * ∏ j : Fin m, ‖A j.succ‖) * ‖ψ‖ := by ring
      _ = Real.exp (-Δ * ∑ j : Fin (m + 1), t j) *
            (∏ j : Fin (m + 1), ‖A j‖) * ‖ψ‖ := by
          rw [hexp_sum, Fin.prod_univ_succ]

/-- Constructive multi-step OS clustering witness on `LatticeGaugeModel4D.twoStateMassiveOSData`
    (`Δ = 1`), confirming non-vacuity of `osMultiStepPerpChain_exponential_clustering`. -/
theorem osMultiStep_twoStateMassive_witness (m : ℕ)
    (A : Fin m →
      (Aperanton.OSHilbert Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData →L[ℝ]
        Aperanton.OSHilbert Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData))
    (t : Fin m → ℝ) (ht : ∀ j : Fin m, 0 ≤ t j)
    (ψ : Aperanton.OSHilbert Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData) :
    ‖osMultiStepPerpChain Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData m A t ψ‖ ≤
      Real.exp (-(∑ j : Fin m, t j)) * (∏ j : Fin m, ‖A j‖) * ‖ψ‖ := by
  have hgap1 : ∀ {s : ℝ}, 0 ≤ s →
      ∀ φ : Aperanton.OSHilbert Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData,
        ⟪Aperanton.osVacuum Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData, φ⟫ = 0 →
        ‖Aperanton.osSemigroup Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData s φ‖ ≤
          Real.exp (-1 * s) * ‖φ‖ := by
    intro s hs φ hφ
    simpa only [neg_one_mul] using
      Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData_nonvacuous_mass_gap.2 hs φ hφ
  simpa only [neg_one_mul] using
    osMultiStepPerpChain_exponential_clustering
      Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData m A t ψ 1 hgap1 ht

/-- Multi-variable Laplace–Wightman `(m + 1)`-point forward-tube series in `m` complex difference
    variables `z : Fin m → ℂ` (`Re(z_j) ≥ 0` corresponding to Euclidean / forward-tube ordering):
    `W_m(z) = ∑' α : Fin m → ℕ, w(α) * exp(- ∑_{j=0}^{m-1} z_j E_{α_j})`. -/
noncomputable def wightmanMultiTube
    (m : ℕ) (w : (Fin m → ℕ) → ℂ) (E : ℕ → ℝ) (z : Fin m → ℂ) : ℂ :=
  ∑' α : Fin m → ℕ, w α * Complex.exp (- ∑ j : Fin m, z j * (E (α j) : ℂ))

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih => simp [Finset.sum_insert hau, ih]

/-- Termwise closed-tube norm majorant and excited-channel exponential bound for `wightmanMultiTube`. -/
theorem wightmanMultiTube_term_gap_bound
    (m : ℕ) (w : (Fin m → ℕ) → ℂ) (E : ℕ → ℝ) {Δ : ℝ}
    (hE0 : E 0 = 0) (hΔ : 0 < Δ) (hE_gap : ∀ n : ℕ, 1 ≤ n → Δ ≤ E n)
    (α : Fin m → ℕ) {z : Fin m → ℂ} (hz : ∀ j : Fin m, 0 ≤ (z j).re) :
    ‖w α * Complex.exp (- ∑ j : Fin m, z j * (E (α j) : ℂ))‖ ≤ ‖w α‖ ∧
      ((w α ≠ 0 → ∀ j : Fin m, 1 ≤ α j) →
        ‖w α * Complex.exp (- ∑ j : Fin m, z j * (E (α j) : ℂ))‖ ≤
          ‖w α‖ * Real.exp (-Δ * ∑ j : Fin m, (z j).re)) := by
  have hE_nn : ∀ n : ℕ, 0 ≤ E n := by
    intro n
    cases n with
    | zero => simp [hE0]
    | succ k => linarith [hE_gap (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  have hre_eq : (- ∑ j : Fin m, z j * (E (α j) : ℂ)).re =
      - ∑ j : Fin m, (z j).re * E (α j) := by
    rw [Complex.neg_re, complex_re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  constructor
  · rw [norm_mul, Complex.norm_exp, hre_eq]
    have hsum_nn : 0 ≤ ∑ j : Fin m, (z j).re * E (α j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hz j) (hE_nn (α j))
    have hexp_le : Real.exp (- ∑ j : Fin m, (z j).re * E (α j)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    exact mul_le_of_le_one_right (norm_nonneg (w α)) hexp_le
  · intro hexc
    by_cases hw0 : w α = 0
    · simp [hw0]
    · have hall1 : ∀ j : Fin m, 1 ≤ α j := hexc hw0
      rw [norm_mul, Complex.norm_exp, hre_eq]
      have hsum_ge : Δ * ∑ j : Fin m, (z j).re ≤ ∑ j : Fin m, (z j).re * E (α j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hEj : Δ ≤ E (α j) := hE_gap (α j) (hall1 j)
        nlinarith [hz j]
      have hexp_le : Real.exp (- ∑ j : Fin m, (z j).re * E (α j)) ≤
          Real.exp (-Δ * ∑ j : Fin m, (z j).re) := by
        rw [Real.exp_le_exp]
        linarith
      exact mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (w α))

/-- Multi-variable Wightman forward-tube boundary continuity on `{∀ j, 0 ≤ Re(z_j)}`,
    coordinatewise holomorphy (`DifferentiableOn ℂ`) on `{0 < Re ζ}` along every difference
    channel `j₀ : Fin m`, and connected multi-time exponential clustering `exp(-Δ ∑ Re(z_j))`. -/
theorem wightmanMultiTube_holomorphic_and_gap_decay
    (m : ℕ) (w : (Fin m → ℕ) → ℂ) (E : ℕ → ℝ) (Δ : ℝ)
    (hw_sum : Summable (fun α : Fin m → ℕ => ‖w α‖))
    (hE0 : E 0 = 0) (hΔ : 0 < Δ) (hE_gap : ∀ n : ℕ, 1 ≤ n → Δ ≤ E n)
    (hexc : ∀ α : Fin m → ℕ, w α ≠ 0 → ∀ j : Fin m, 1 ≤ α j) :
    ContinuousOn (wightmanMultiTube m w E) {z : Fin m → ℂ | ∀ j : Fin m, 0 ≤ (z j).re} ∧
      (∀ (j₀ : Fin m) (z₀ : Fin m → ℂ), (∀ j : Fin m, 0 ≤ (z₀ j).re) →
        DifferentiableOn ℂ
          (fun ζ : ℂ => wightmanMultiTube m w E (Function.update z₀ j₀ ζ))
          {ζ : ℂ | 0 < ζ.re}) ∧
      (∀ {z : Fin m → ℂ}, (∀ j : Fin m, 0 ≤ (z j).re) →
        ‖wightmanMultiTube m w E z‖ ≤
          (∑' α : Fin m → ℕ, ‖w α‖) * Real.exp (-Δ * ∑ j : Fin m, (z j).re)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine continuousOn_tsum (fun α => ?_) hw_sum (fun α z hz =>
      (wightmanMultiTube_term_gap_bound m w E hE0 hΔ hE_gap α hz).1)
    exact (continuous_const.mul
      (Complex.continuous_exp.comp
        (Continuous.neg
          (continuous_finsetSum Finset.univ fun j _ =>
            (continuous_apply j).mul continuous_const)))).continuousOn
  · intro j₀ z₀ hz₀
    have hU : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Complex.differentiableOn_tsum_of_summable_norm hw_sum ?_ hU ?_
    · intro α
      have hcoord : ∀ j : Fin m,
          Differentiable ℂ (fun ζ : ℂ => (Function.update z₀ j₀ ζ j) * (E (α j) : ℂ)) := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      have hsum_diff : Differentiable ℂ
          (fun ζ : ℂ => ∑ j : Fin m, (Function.update z₀ j₀ ζ j) * (E (α j) : ℂ)) := by
        have hstep : ∀ s : Finset (Fin m),
            Differentiable ℂ
              (fun ζ : ℂ => ∑ j ∈ s, (Function.update z₀ j₀ ζ j) * (E (α j) : ℂ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a u hau ih =>
            have hfun : (fun ζ : ℂ => ∑ j ∈ insert a u,
                (Function.update z₀ j₀ ζ j) * (E (α j) : ℂ)) =
              fun ζ : ℂ => (Function.update z₀ j₀ ζ a) * (E (α a) : ℂ) +
                ∑ j ∈ u, (Function.update z₀ j₀ ζ j) * (E (α j) : ℂ) := by
              ext ζ
              exact Finset.sum_insert hau
            rw [hfun]
            exact (hcoord a).add ih
        exact hstep Finset.univ
      exact ((differentiable_const (w α)).mul
        (Complex.differentiable_exp.comp hsum_diff.neg)).differentiableOn
    · intro α ζ hζ
      have hupd_re : ∀ j : Fin m, 0 ≤ (Function.update z₀ j₀ ζ j).re := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          have hζ_lt : 0 < ζ.re := hζ
          simp [Function.update_self, le_of_lt hζ_lt]
        · simp [Function.update_of_ne hj, hz₀ j]
      exact (wightmanMultiTube_term_gap_bound m w E hE0 hΔ hE_gap α hupd_re).1
  · intro z hz
    have hnorm_sum : Summable (fun α : Fin m → ℕ =>
        ‖w α * Complex.exp (- ∑ j : Fin m, z j * (E (α j) : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun α => (wightmanMultiTube_term_gap_bound m w E hE0 hΔ hE_gap α hz).1) hw_sum
    calc ‖wightmanMultiTube m w E z‖
        ≤ ∑' α : Fin m → ℕ, ‖w α * Complex.exp (- ∑ j : Fin m, z j * (E (α j) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' α : Fin m → ℕ, ‖w α‖ * Real.exp (-Δ * ∑ j : Fin m, (z j).re) :=
          hnorm_sum.tsum_le_tsum
            (fun α => (wightmanMultiTube_term_gap_bound m w E hE0 hΔ hE_gap α hz).2 (hexc α))
            (hw_sum.mul_right _)
      _ = (∑' α : Fin m → ℕ, ‖w α‖) * Real.exp (-Δ * ∑ j : Fin m, (z j).re) :=
          hw_sum.tsum_mul_right _

#print axioms osPerp_orth_and_norm_le
#print axioms osMultiStepChain_norm_le
#print axioms osMultiStepPerpChain_exponential_clustering
#print axioms osMultiStep_twoStateMassive_witness
#print axioms wightmanMultiTube_term_gap_bound
#print axioms wightmanMultiTube_holomorphic_and_gap_decay

end Aperanton.MultiPointOSWightman
