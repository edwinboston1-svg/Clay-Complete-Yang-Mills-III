/-
  Aperanton/UniqueCauchyLimitAndFlow4D.lean — Blueprint Module 5:
    Lüscher Yang–Mills Gradient Flow UV Stabilization, Symanzik `O(a_N^2 |ln a_N|^q)` + Uniform-`Δ₀`
    Exponential IR Cauchy Uniqueness, Blueprint-K55 Full `SO(4)` Restoration (the Selection Rule of
    the Wilson Measure under `SignedPerm4`, Irrational `arccos(3/5)/π`, 6-Generator `so(4)` Commutator Closure, Dense `SO(4)`
    Subgroup), and Blueprint-K56 Zero-Free Schwartz Space `°S(ℝ^{4n})` with Hahn–Banach Tempered
    Distribution Extension.

  Serves: `DOCS/III-OS-RECONSTRUCTION-CAUCHY-JOST-4D-PREREGISTRATION.md` (landed FIRST at `136bb67b52`).

  Nomenclature Disambiguation (Peer-Audit Candor, `BP-*` vs `CS-*`):
    - `BP-K55` (pasted-blueprint label K55) in this module denotes Euclidean rotational-symmetry
      restoration (the selection rule of the Wilson measure under `SignedPerm4`: an observable odd
      under a signed permutation of the axes has mean zero; no Symanzik expansion is an object of
      this library; + density of `⟨B_4^+, R_{3,4,5}⟩` in `SO(4)`),
      distinct from Clay Spec `CS-K55` (`ClaySpec §67.3 K55`: whole-Poincaré strong continuity of
      `U_poincare` on `P_+^↑`, proved in Blueprint Module 6 `Aperanton.OSReconstructionAndJost4D`).
    - `BP-K56` (pasted-blueprint label K56) in this module denotes the Osterwalder–Schrader
      zero-free Schwartz space `°S(ℝ^{4n})` and Hahn–Banach tempered distribution extension into
      Mathlib's `TemperedDistribution`, distinct from Clay Spec `CS-K56` (`ClaySpec §67.3 K56`:
      scalar Borchers field operators `Phi_op`, proved in Blueprint Module 6).

  Sections:
    1. Lüscher Yang–Mills Gradient Flow UV Stabilization (`flowHeatKernel`, `flowVar`, `flowEnergy`,
       `GradientFlowSemigroup`, monotone variance regularization, exact derivative
       `d/dt flowVar(t) = -2 flowEnergy(t)`, polynomial UV-growth finiteness at every `t_phys > 0`,
       continuum `latVar(t_phys)` stabilization, and bare `t = 0` UV-divergence control);
    2. Symanzik `O(a_N^2 |ln a_N|^q)` UV Cauchy + Uniform-`Δ₀` Exponential IR Uniqueness
       (`symanzik_a_sq_log_pow_le`, `summable_symanzik_a_sq_log_pow`, `symanzik_ir_unique_continuum_limit`,
       `symanzik_cauchy_preserves_spectral_gap_ge_delta0`, and bounded oscillating subsequential control);
    3. `BP-K55` Full `SO(4)` Restoration strictly inside `SO(4)` (`det = +1`): `-I_4 ∈ SO(4)`,
       the selection rule of the Wilson measure (`ymExpect4D_eq_zero_of_odd_actConf` and its
       site-summed form), Chebyshev / Gaussian-integer recurrence & irrationality
       `Irrational (Real.arccos (3 / 5) / Real.pi)`, 6-generator `so(4)` skew-symmetric Lie-algebra
       basis + `B_4^+` conjugation + commutator closure, dense subgroup `⟨B_4^+, R_{3,4,5}⟩` in
       `SO(4)`, and `B_4^+`-alone refusal control;
    4. `BP-K56` Zero-Free Schwartz Space `°S(ℝ^{4n})` (`ZeroFreeSchwartzSubmodule n`), closedness,
       `OffDiagSchwartzSubmodule n ≤ ZeroFreeSchwartzSubmodule n`, strict containment for `n ≥ 2`,
       `PolynormableSpace ℂ (SchwartzMap E ℂ)`, seminorm-controlled Hahn–Banach tempered extension
       into Mathlib's `TemperedDistribution (SpacetimeN n) ℂ`, and diagonal contact-term
       non-uniqueness control;
    5. Law-51 Clean Typing of Open Step I.3 Wilson Lattice Input (`StepI3ContinuumInput4D`), bound
       directly to `latticeSchwinger L.carrier.wilsonPlaq` with `C₀ ≥ 1` and zero unused fields,
       conditionally deriving a unique full-sequence limit `S_cont`, `OffDiagLimitLaws I.C₀ S_cont`,
       FULL continuous `O(4)` and `SO(4)` invariance, and non-Gaussianity `ursellCumulant4 ≠ 0`.

  Honest Scope Boundary (Law 29 & Law 51):
    All analytic, algebraic, geometric, and functional-analytic theorems in Sections 1–4 are classical
    mathematical physics (`W = 0`) proved unconditionally from `[propext, Classical.choice, Quot.sound]`.
    The open non-perturbative Step I.3 continuum-limit inputs for 4D Yang–Mills Wilson lattice gauge
    theory are cleanly typed in `StepI3ContinuumInput4D` and never claimed unconditionally.
-/
import Aperanton.CouplingSequence
import Aperanton.ContinuumO4Restoration4D
import Aperanton.OffDiagCompactnessBall4D
import Aperanton.SchwingerCauchyAndComputedMask4D
import Aperanton.OSBoostForwardCone4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped ComplexConjugate InnerProductSpace SchwartzMap NNReal

namespace Aperanton.UniqueCauchyLimitAndFlow4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D Aperanton.O4Restoration
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.OSBoostForwardCone4D

noncomputable section

/-! ## Section 1. Lüscher Yang–Mills Gradient Flow UV Stabilization -/

/-- Lüscher gradient-flow heat/diffusion spectral multiplier `S_t(λ) = exp(-t * λ)` for flow
    time `t ≥ 0` and Laplacian / momentum-squared spectral eigenvalue `λ ≥ 0`. -/
def flowHeatKernel (t lam : ℝ) : ℝ :=
  Real.exp (-t * lam)

/-- Flowed observable variance `flowVar μ t = ∫_{λ ∈ [0, ∞)} exp(-2 * t * λ) dμ(λ)` at physical
    flow time `t ≥ 0`. -/
def flowVar (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ lam in Set.Ici (0 : ℝ), Real.exp (-2 * t * lam) ∂μ

/-- Lüscher flowed action / energy density `flowEnergy μ t = ∫_{λ ∈ [0, ∞)} λ * exp(-2 * t * λ) dμ(λ)`. -/
def flowEnergy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ lam in Set.Ici (0 : ℝ), lam * Real.exp (-2 * t * lam) ∂μ

/-- Abstract bounded symmetric contraction semigroup `S_t` modeling Lüscher gradient-flow smoothing
    on a real Hilbert space `H` of smeared gauge observables. -/
structure GradientFlowSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  op : ℝ → (H →L[ℝ] H)
  op_zero : op 0 = ContinuousLinearMap.id ℝ H
  op_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  op_symm : ∀ {t : ℝ}, 0 ≤ t → ∀ u v : H, ⟪op t u, v⟫_ℝ = ⟪u, op t v⟫_ℝ
  op_contraction : ∀ {t : ℝ}, 0 ≤ t → ∀ u : H, ‖op t u‖ ≤ ‖u‖

/-- Monotonicity of flowed norm `‖S_{t₂} u‖ ≤ ‖S_{t₁} u‖` for `0 ≤ t₁ ≤ t₂` on any
    `GradientFlowSemigroup H`. -/
theorem gradientFlowSemigroup_norm_antitone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : GradientFlowSemigroup H)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (u : H) :
    ‖S.op t₂ u‖ ≤ ‖S.op t₁ u‖ := by
  have hdiff : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hsplit : t₂ = (t₂ - t₁) + t₁ := by ring
  rw [hsplit, S.op_add hdiff ht₁, ContinuousLinearMap.comp_apply]
  exact S.op_contraction hdiff (S.op t₁ u)

/-- **Semigroup Identity & Polynomial UV Smoothing Bound (`flowHeatKernel_semigroup_and_uv_bound`):**
    1. `flowHeatKernel 0 lam = 1` and `flowHeatKernel (s + t) lam = flowHeatKernel s lam * flowHeatKernel t lam`;
    2. For `t > 0`, `lam ≥ 0`, `lam * exp(-2 * t * lam) ≤ 1 / (2 * Real.exp 1 * t)`;
    3. For every `k : ℕ`, `t > 0`, `lam ≥ 0`, `lam ^ k * exp(-2 * t * lam) ≤ ((k : ℝ) / (2 * t)) ^ k`. -/
theorem flowHeatKernel_semigroup_and_uv_bound :
    (∀ lam : ℝ, flowHeatKernel 0 lam = 1) ∧
    (∀ s t lam : ℝ, flowHeatKernel (s + t) lam = flowHeatKernel s lam * flowHeatKernel t lam) ∧
    (∀ {t lam : ℝ}, 0 < t → 0 ≤ lam →
      lam * Real.exp (-2 * t * lam) ≤ 1 / (2 * Real.exp 1 * t)) ∧
    (∀ (k : ℕ) {t lam : ℝ}, 0 < t → 0 ≤ lam →
      lam ^ k * Real.exp (-2 * t * lam) ≤ ((k : ℝ) / (2 * t)) ^ k) := by
  refine ⟨fun lam ↦ by simp [flowHeatKernel],
    fun s t lam ↦ by
      unfold flowHeatKernel
      rw [← Real.exp_add]
      congr 1
      ring,
    fun {t lam} ht hlam ↦ ?_,
    fun k {t lam} ht hlam ↦ ?_⟩
  · -- `2 * t * lam ≤ exp(2 * t * lam - 1)` from `add_one_le_exp (2 * t * lam - 1)`
    have hlin : 2 * t * lam ≤ Real.exp (2 * t * lam - 1) := by
      have h := Real.add_one_le_exp (2 * t * lam - 1)
      linarith
    have hpos : 0 < 2 * Real.exp 1 * t := by positivity
    rw [le_div_iff₀ hpos]
    have hmul : (2 * t * lam) * Real.exp (-2 * t * lam) ≤ Real.exp (-1) := by
      calc (2 * t * lam) * Real.exp (-2 * t * lam)
          ≤ Real.exp (2 * t * lam - 1) * Real.exp (-2 * t * lam) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ = Real.exp ((2 * t * lam - 1) + -2 * t * lam) := (Real.exp_add _ _).symm
        _ = Real.exp (-1) := by congr 1; ring
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      simp
    calc lam * Real.exp (-2 * t * lam) * (2 * Real.exp 1 * t)
        = Real.exp 1 * ((2 * t * lam) * Real.exp (-2 * t * lam)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
      _ = 1 := he1
  · cases k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
      rw [Real.exp_le_one_iff]
      nlinarith
    | succ m =>
      set n : ℕ := m + 1
      have hn : (0 : ℝ) < (n : ℝ) := by positivity
      have harg : 2 * t * lam / (n : ℝ) ≤ Real.exp (2 * t * lam / (n : ℝ)) := by
        have h := Real.add_one_le_exp (2 * t * lam / (n : ℝ))
        linarith
      have hpow : (2 * t * lam / (n : ℝ)) ^ n ≤ (Real.exp (2 * t * lam / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) harg n
      have hexp_pow : (Real.exp (2 * t * lam / (n : ℝ))) ^ n = Real.exp (2 * t * lam) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hn.ne']
      rw [hexp_pow] at hpow
      have hmul : (2 * t * lam / (n : ℝ)) ^ n * Real.exp (-2 * t * lam) ≤ 1 := by
        calc (2 * t * lam / (n : ℝ)) ^ n * Real.exp (-2 * t * lam)
            ≤ Real.exp (2 * t * lam) * Real.exp (-2 * t * lam) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          _ = Real.exp (2 * t * lam + -2 * t * lam) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      have h2t : (0 : ℝ) < 2 * t := by positivity
      have hfact : lam ^ n * Real.exp (-2 * t * lam) =
          ((n : ℝ) / (2 * t)) ^ n * ((2 * t * lam / (n : ℝ)) ^ n * Real.exp (-2 * t * lam)) := by
        have hbase : ((n : ℝ) / (2 * t)) * (2 * t * lam / (n : ℝ)) = lam := by
          field_simp [h2t.ne', hn.ne']
        rw [← mul_assoc, ← mul_pow, hbase]
      rw [hfact]
      exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans (by rw [mul_one])

/-- **UV Finiteness of Flowed Variance and Action Energy for Polynomially Growing Bare Measures
    (`flowVar_finite_of_temperate_uv_growth`):**
    If a Borel spectral measure `μ` on `[0, ∞)` has polynomial UV growth
    `IntegrableOn (fun lam ↦ (1 + lam) ^ (-(m : ℝ))) (Set.Ici 0) μ` (allowing bare UV divergence
    `μ (Set.Ici 0) = ⊤`!), then at EVERY fixed physical flow time `t_phys > 0`, BOTH
    `lam ↦ exp(-2 * t_phys * lam)` AND `lam ↦ lam * exp(-2 * t_phys * lam)` are `IntegrableOn`
    `[0, ∞)` against `μ`, with `0 ≤ flowVar μ t_phys` and `0 ≤ flowEnergy μ t_phys`! -/
theorem flowVar_finite_of_temperate_uv_growth (μ : Measure ℝ) (m : ℕ)
    (hpoly : IntegrableOn (fun lam : ℝ ↦ (1 + lam) ^ (-(m : ℝ))) (Set.Ici 0) μ)
    {t_phys : ℝ} (ht : 0 < t_phys) :
    IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam)) (Set.Ici 0) μ ∧
    IntegrableOn (fun lam : ℝ ↦ lam * Real.exp (-2 * t_phys * lam)) (Set.Ici 0) μ ∧
    0 ≤ flowVar μ t_phys ∧
    0 ≤ flowEnergy μ t_phys := by
  have hpow_le : ∀ (d : ℕ) {lam : ℝ}, 0 ≤ lam →
      (1 + lam) ^ d * Real.exp (-2 * t_phys * lam) ≤
        Real.exp (2 * t_phys) * ((d : ℝ) / (2 * t_phys)) ^ d := by
    intro d lam hlam
    have hbd := flowHeatKernel_semigroup_and_uv_bound.2.2.2 d ht (show 0 ≤ 1 + lam by linarith)
    have hsplit : Real.exp (-2 * t_phys * lam) =
        Real.exp (2 * t_phys) * Real.exp (-2 * t_phys * (1 + lam)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc (1 + lam) ^ d * (Real.exp (2 * t_phys) * Real.exp (-2 * t_phys * (1 + lam)))
        = Real.exp (2 * t_phys) * ((1 + lam) ^ d * Real.exp (-2 * t_phys * (1 + lam))) := by ring
      _ ≤ Real.exp (2 * t_phys) * ((d : ℝ) / (2 * t_phys)) ^ d :=
          mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
  set C₀ : ℝ := Real.exp (2 * t_phys) * ((m : ℝ) / (2 * t_phys)) ^ m
  set C₁ : ℝ := Real.exp (2 * t_phys) * (((m + 1 : ℕ) : ℝ) / (2 * t_phys)) ^ (m + 1)
  have hint_var : IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam)) (Set.Ici 0) μ := by
    have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam))
        (μ.restrict (Set.Ici 0)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    refine (hpoly.const_mul C₀).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with lam hlam
    have h1lam : 0 < 1 + lam := by linarith [Set.mem_Ici.mp hlam]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg h1lam.le, Real.rpow_natCast]
    have hinv : 0 < (1 + lam) ^ m := pow_pos h1lam m
    have hstep := hpow_le m (Set.mem_Ici.mp hlam)
    calc Real.exp (-2 * t_phys * lam)
        = ((1 + lam) ^ m * Real.exp (-2 * t_phys * lam)) * ((1 + lam) ^ m)⁻¹ := by
          field_simp [hinv.ne']
      _ ≤ C₀ * ((1 + lam) ^ m)⁻¹ := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hinv.le)
  have hint_en : IntegrableOn (fun lam : ℝ ↦ lam * Real.exp (-2 * t_phys * lam)) (Set.Ici 0) μ := by
    have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦ lam * Real.exp (-2 * t_phys * lam))
        (μ.restrict (Set.Ici 0)) :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    refine (hpoly.const_mul C₁).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with lam hlam
    have hlam0 : 0 ≤ lam := Set.mem_Ici.mp hlam
    have h1lam : 0 < 1 + lam := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg hlam0 (Real.exp_pos _).le),
      Real.rpow_neg h1lam.le, Real.rpow_natCast]
    have hinv : 0 < (1 + lam) ^ m := pow_pos h1lam m
    have hstep := hpow_le (m + 1) hlam0
    have hlam_le : lam * (1 + lam) ^ m ≤ (1 + lam) ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) hinv.le
    calc lam * Real.exp (-2 * t_phys * lam)
        = (lam * (1 + lam) ^ m * Real.exp (-2 * t_phys * lam)) * ((1 + lam) ^ m)⁻¹ := by
          field_simp [hinv.ne']
      _ ≤ ((1 + lam) ^ (m + 1) * Real.exp (-2 * t_phys * lam)) * ((1 + lam) ^ m)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hinv.le)
          exact mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le
      _ ≤ C₁ * ((1 + lam) ^ m)⁻¹ := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hinv.le)
  refine ⟨hint_var, hint_en, ?_, ?_⟩
  · exact setIntegral_nonneg measurableSet_Ici fun _ _ ↦ (Real.exp_pos _).le
  · exact setIntegral_nonneg measurableSet_Ici fun _ hlam ↦
      mul_nonneg (Set.mem_Ici.mp hlam) (Real.exp_pos _).le

/-- **Monotone Flow Variance Regularization & Exact Lüscher Energy Derivative
    (`flowVar_antitone_and_hasDerivAt_neg_two_energy`):**
    For any finite Borel spectral measure `μ` on `[0, ∞)`:
    1. `0 ≤ flowVar μ t₂ ≤ flowVar μ t₁` for all `0 ≤ t₁ ≤ t₂`;
    2. For every `t > 0`, `HasDerivAt (flowVar μ) (-2 * flowEnergy μ t) t` with `0 ≤ flowEnergy μ t`. -/
theorem flowVar_antitone_and_hasDerivAt_neg_two_energy (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → 0 ≤ flowVar μ t₂ ∧ flowVar μ t₂ ≤ flowVar μ t₁) ∧
    (∀ {t : ℝ}, 0 < t →
      HasDerivAt (flowVar μ) (-2 * flowEnergy μ t) t ∧ 0 ≤ flowEnergy μ t) := by
  have hint_t : ∀ {t : ℝ}, 0 ≤ t →
      IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t * lam)) (Set.Ici 0) μ := by
    intro t ht
    have hcont : Continuous (fun lam : ℝ ↦ Real.exp (-2 * t * lam)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with lam hlam
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [Set.mem_Ici.mp hlam]
  refine ⟨fun {t₁ t₂} ht₁ hle ↦ ?_, fun {t} ht ↦ ?_⟩
  · refine ⟨setIntegral_nonneg measurableSet_Ici fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
    refine setIntegral_mono_on (hint_t (ht₁.trans hle)) (hint_t ht₁) measurableSet_Ici fun lam hlam ↦ ?_
    rw [Real.exp_le_exp]
    nlinarith [Set.mem_Ici.mp hlam]
  · set δ : ℝ := t / 2
    have hδ : 0 < δ := half_pos ht
    have hderiv_pt : ∀ lam s : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u * lam)) (-2 * lam * Real.exp (-2 * s * lam)) s := by
      intro lam s
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u * lam) (-2 * lam) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u * (-2 * lam)) (1 * (-2 * lam)) s :=
          (hasDerivAt_id s).mul_const (-2 * lam)
        simpa [mul_assoc, mul_comm, mul_left_comm] using h1
      simpa [mul_comm] using hlin.exp
    have hbd : ∀ lam ∈ Set.Ici (0 : ℝ), ∀ s ∈ Metric.ball t δ,
        ‖-2 * lam * Real.exp (-2 * s * lam)‖ ≤ 1 / (Real.exp 1 * δ) := by
      intro lam hlam s hs
      have hlam0 : 0 ≤ lam := Set.mem_Ici.mp hlam
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_ge : δ ≤ s := by dsimp [δ] at hs ⊢; linarith
      have hexp_mono : Real.exp (-2 * s * lam) ≤ Real.exp (-2 * δ * lam) := by
        rw [Real.exp_le_exp]
        nlinarith
      have huv := flowHeatKernel_semigroup_and_uv_bound.2.2.1 hδ hlam0
      have hnorm : ‖-2 * lam * Real.exp (-2 * s * lam)‖ = 2 * (lam * Real.exp (-2 * s * lam)) := by
        rw [Real.norm_eq_abs, show -2 * lam * Real.exp (-2 * s * lam) =
          -(2 * (lam * Real.exp (-2 * s * lam))) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [hnorm]
      calc 2 * (lam * Real.exp (-2 * s * lam))
          ≤ 2 * (lam * Real.exp (-2 * δ * lam)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mono hlam0) (by norm_num)
        _ ≤ 2 * (1 / (2 * Real.exp 1 * δ)) :=
            mul_le_mul_of_nonneg_left huv (by norm_num)
        _ = 1 / (Real.exp 1 * δ) := by field_simp [hδ.ne', (Real.exp_pos 1).ne']
    have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ.restrict (Set.Ici 0))
      (F := fun (u lam : ℝ) ↦ Real.exp (-2 * u * lam))
      (F' := fun (u lam : ℝ) ↦ -2 * lam * Real.exp (-2 * u * lam))
      (x₀ := t) (s := Metric.ball t δ) (bound := fun _ ↦ 1 / (Real.exp 1 * δ))
      (Metric.ball_mem_nhds t hδ)
      (Filter.Eventually.of_forall fun u ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (hint_t ht.le)
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with lam hlam s hs
        exact hbd lam hlam s hs)
      (integrable_const _)
      (Filter.Eventually.of_forall fun lam s _ ↦ hderiv_pt lam s)).2
    have hpull : (∫ lam in Set.Ici (0 : ℝ), -2 * lam * Real.exp (-2 * t * lam) ∂μ) =
        -2 * flowEnergy μ t := by
      unfold flowEnergy
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ by ring)
    rw [hpull] at hhd
    exact ⟨hhd, setIntegral_nonneg measurableSet_Ici fun _ hlam ↦
      mul_nonneg (Set.mem_Ici.mp hlam) (Real.exp_pos _).le⟩

/-- **A real sequence with summable increments.**  If `0 < v_min`, `v_min ≤ V_lat k ≤ V_max` at
    every `k`, and `∑ |V_lat (k + 1) - V_lat k|` converges, then `V_lat` has exactly one limit, and
    the limit is positive and lies in `[v_min, V_max]`.
    WHAT IT IS NOT.  `V_lat` is any real sequence: the library's `latVar` and a flow are not
    objects of the statement, and no sequence of the lattice theory is shown to satisfy the
    hypotheses.  Named `flowed_latVar_continuum_stabilization` until 2026-11-20. -/
theorem bounded_seq_with_summable_increments_has_unique_limit (V_lat : ℕ → ℝ) {v_min V_max : ℝ}
    (hv_pos : 0 < v_min)
    (hbounds : ∀ k : ℕ, v_min ≤ V_lat k ∧ V_lat k ≤ V_max)
    (hcauchy : Summable (fun k : ℕ ↦ |V_lat (k + 1) - V_lat k|)) :
    ∃! V_cont : ℝ,
      Tendsto V_lat atTop (𝓝 V_cont) ∧ 0 < V_cont ∧ v_min ≤ V_cont ∧ V_cont ≤ V_max := by
  have hsum : Summable (fun k : ℕ ↦ V_lat (k + 1) - V_lat k) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hcauchy)
  set V_cont : ℝ := V_lat 0 + ∑' k : ℕ, (V_lat (k + 1) - V_lat k)
  have htel : ∀ m : ℕ, V_lat m = V_lat 0 + ∑ k ∈ Finset.range m, (V_lat (k + 1) - V_lat k) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring
  have htend : Tendsto V_lat atTop (𝓝 V_cont) := by
    have heq : V_lat = fun m ↦ V_lat 0 + ∑ k ∈ Finset.range m, (V_lat (k + 1) - V_lat k) :=
      funext htel
    rw [heq]
    exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  have hge : v_min ≤ V_cont :=
    ge_of_tendsto htend (Eventually.of_forall fun k ↦ (hbounds k).1)
  have hle : V_cont ≤ V_max :=
    le_of_tendsto htend (Eventually.of_forall fun k ↦ (hbounds k).2)
  refine ⟨V_cont, ⟨htend, lt_of_lt_of_le hv_pos hge, hge, hle⟩, fun V' hV' ↦ ?_⟩
  exact tendsto_nhds_unique hV'.1 htend

/-- **Two-Sided Bare `t = 0` UV-Divergence vs. Fixed `t_phys > 0` Flow Regularization Control
    (`bare_t0_uv_divergence_vs_flow_regularization`):**
    For the flat Lebesgue UV measure `volume` on `[0, ∞)`:
    1. At bare flow time `t = 0`, `lam ↦ exp(-2 * 0 * lam) = 1` is NOT integrable on `[0, ∞)`;
    2. At EVERY fixed physical flow time `t_phys > 0`, `flowVar volume t_phys = 1 / (2 * t_phys) > 0`
       and `lam ↦ exp(-2 * t_phys * lam)` IS integrable on `[0, ∞)`! -/
theorem bare_t0_uv_divergence_vs_flow_regularization :
    (¬ IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * (0 : ℝ) * lam)) (Set.Ici 0) volume) ∧
    (∀ {t_phys : ℝ}, 0 < t_phys →
      IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam)) (Set.Ici 0) volume ∧
      flowVar volume t_phys = 1 / (2 * t_phys) ∧
      0 < flowVar volume t_phys) := by
  constructor
  · intro hint
    have hconst : (fun lam : ℝ ↦ Real.exp (-2 * (0 : ℝ) * lam)) = fun _ ↦ (1 : ℝ) := by
      funext lam
      simp
    rw [hconst, integrableOn_const_iff] at hint
    rcases hint with h0 | hfin
    · simp at h0
    · rw [Real.volume_Ici] at hfin
      exact lt_irrefl _ hfin
  · intro t_phys ht
    have h2t : 0 < 2 * t_phys := by positivity
    let F : ℝ → ℝ := fun x ↦ -(1 / (2 * t_phys)) * Real.exp (-2 * t_phys * x)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-2 * t_phys * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * t_phys * u) (-2 * t_phys) x := by
        simpa [mul_comm] using (hasDerivAt_id x).const_mul (-2 * t_phys)
      have hexp := hlin.exp.const_mul (-(1 / (2 * t_phys)))
      convert hexp using 1
      field_simp [h2t.ne']
    have htend0 : Tendsto F atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ ↦ -2 * t_phys * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-2 * t_phys * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa [F, mul_zero] using hexp.const_mul (-(1 / (2 * t_phys)))
    have hint_Ioi : IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) htend0
    have hint_Ici : IntegrableOn (fun lam : ℝ ↦ Real.exp (-2 * t_phys * lam)) (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
    have hval_Ioi : (∫ lam in Set.Ioi (0 : ℝ), Real.exp (-2 * t_phys * lam)) = 0 - F 0 :=
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend0
    have hval : flowVar volume t_phys = 1 / (2 * t_phys) := by
      unfold flowVar
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hval_Ioi]
      simp [F]
    exact ⟨hint_Ici, hval, by rw [hval]; positivity⟩


/-! ## Section 2. Symanzik `O(a_N^2 |ln a_N|^q)` UV Cauchy + Uniform-`Δ₀` IR Uniqueness -/

/-- Symanzik UV discretization weight `a^2 * (1 + |ln a|)^q` at lattice spacing `a > 0` and
    logarithmic anomalous-dimension exponent `q : ℕ`. -/
def symanzikUVWeight (q : ℕ) (a : ℝ) : ℝ :=
  a ^ 2 * (1 + |Real.log a|) ^ q

/-- **Elementary Symanzik Log-Power Envelope (`symanzik_a_sq_log_pow_le`):**
    For EVERY `q : ℕ` and EVERY `0 < x ≤ 1`,
      `x ^ 2 * (1 + |Real.log x|) ^ q ≤ (max 1 (q : ℝ)) ^ q * Real.exp 1 * x`. -/
theorem symanzik_a_sq_log_pow_le (q : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    symanzikUVWeight q x ≤ (max (1 : ℝ) (q : ℝ)) ^ q * Real.exp 1 * x := by
  unfold symanzikUVWeight
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  set u : ℝ := -Real.log x
  have hu : 0 ≤ u := neg_nonneg.mpr hlog_nonpos
  have habs : |Real.log x| = u := abs_of_nonpos hlog_nonpos
  rw [habs]
  cases q with
  | zero =>
    simp only [Nat.cast_zero, max_eq_left zero_le_one, pow_zero, mul_one, one_mul]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hxsq : x ^ 2 ≤ x := by nlinarith
    nlinarith
  | succ m =>
    set n : ℕ := m + 1
    have hn : (0 : ℝ) < (n : ℝ) := by positivity
    have hmax : max (1 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    rw [hmax]
    have hlin : (1 + u) / (n : ℝ) ≤ Real.exp ((1 + u) / (n : ℝ)) := by
      have h := Real.add_one_le_exp ((1 + u) / (n : ℝ))
      linarith
    have hpow : ((1 + u) / (n : ℝ)) ^ n ≤ (Real.exp ((1 + u) / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) hlin n
    have hexp_pow : (Real.exp ((1 + u) / (n : ℝ))) ^ n = Real.exp (1 + u) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hn.ne']
    rw [hexp_pow] at hpow
    have hexp_u : Real.exp u = x⁻¹ := by
      dsimp [u]
      rw [Real.exp_neg, Real.exp_log hx0]
    have h1u_pow : (1 + u) ^ n ≤ (n : ℝ) ^ n * (Real.exp 1 * x⁻¹) := by
      have hdiv := hpow
      rw [div_pow, div_le_iff₀ (pow_pos hn n), Real.exp_add, hexp_u] at hdiv
      linarith
    calc x ^ 2 * (1 + u) ^ n
        ≤ x ^ 2 * ((n : ℝ) ^ n * (Real.exp 1 * x⁻¹)) :=
          mul_le_mul_of_nonneg_left h1u_pow (sq_nonneg x)
      _ = (n : ℝ) ^ n * Real.exp 1 * x := by
          field_simp [hx0.ne']

/-- **Unconditional Summability of Symanzik `O(a_N^2 |ln a_N|^q)` Increments
    (`summable_symanzik_a_sq_log_pow`):**
    For EVERY positive spacing sequence `a : ℕ → ℝ` with `Summable a` (in particular every geometric
    RG schedule `a N ≤ a₀ * r ^ N` with `0 < r < 1`) and EVERY logarithmic power `q : ℕ`,
    `Summable (fun N ↦ symanzikUVWeight q (a N))` holds unconditionally! -/
theorem summable_symanzik_a_sq_log_pow (q : ℕ) (a : ℕ → ℝ)
    (ha_pos : ∀ N : ℕ, 0 < a N) (ha_sum : Summable a) :
    Summable (fun N : ℕ ↦ symanzikUVWeight q (a N)) := by
  have ha_zero : Tendsto a atTop (𝓝 0) := ha_sum.tendsto_atTop_zero
  have hev : ∀ᶠ N : ℕ in atTop, a N ≤ 1 := by
    filter_upwards [ha_zero.eventually (Iio_mem_nhds one_pos)] with N hN
    exact le_of_lt hN
  set C : ℝ := (max (1 : ℝ) (q : ℝ)) ^ q * Real.exp 1
  have hdom : Summable (fun N : ℕ ↦ C * a N) := ha_sum.mul_left C
  refine Summable.of_nonneg_of_le (fun N ↦ ?_) (fun N ↦ ?_)
    (hdom.add (summable_of_ne_finset_zero (s := (Filter.eventually_atTop.mp hev).choose |> Finset.range)
      (f := fun N ↦ if N < (Filter.eventually_atTop.mp hev).choose then symanzikUVWeight q (a N) else 0)
      fun b hb ↦ by
        simp only [Finset.mem_range, not_lt] at hb
        exact ite_eq_right (not_lt.mpr hb)))
  · unfold symanzikUVWeight
    positivity
  · by_cases hlt : N < (Filter.eventually_atTop.mp hev).choose
    · rw [ite_eq_left hlt]
      have hC_nn : 0 ≤ C * a N := mul_nonneg (by dsimp [C]; positivity) (ha_pos N).le
      linarith
    · rw [ite_eq_right hlt, add_zero]
      have hle1 : a N ≤ 1 := (Filter.eventually_atTop.mp hev).choose_spec N (not_lt.mp hlt)
      exact symanzik_a_sq_log_pow_le q (ha_pos N) hle1

/-- Helper: geometric spacing schedules `0 < a N ≤ a₀ * r ^ N` (`0 ≤ r < 1`) are automatically
    summable, hence satisfy `summable_symanzik_a_sq_log_pow` for every `q : ℕ`. -/
theorem summable_symanzik_of_geometric_spacing (q : ℕ) (a : ℕ → ℝ) {a₀ r : ℝ}
    (ha_pos : ∀ N : ℕ, 0 < a N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgeom : ∀ N : ℕ, a N ≤ a₀ * r ^ N) :
    Summable (fun N : ℕ ↦ symanzikUVWeight q (a N)) := by
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le (fun N ↦ (ha_pos N).le) hgeom
      ((summable_geometric_of_lt_one hr0 hr1).mul_left a₀)
  exact summable_symanzik_a_sq_log_pow q a ha_pos ha_sum

/-- **Symanzik `O(a_N^2 |ln a_N|^q)` UV Cauchy + Uniform-`Δ₀` Exponential IR Uniqueness Theorem
    (`symanzik_ir_unique_continuum_limit`):**
    Suppose a sequence of off-diagonal Schwinger functionals `S_lat : ℕ → ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ`
    satisfies, for positive summable spacings `a : ℕ → ℝ` (`q : ℕ`), physical IR box sizes `L_phys : ℕ → ℝ`
    with `Δ₀ > 0` and `Summable (fun N ↦ Real.exp (-Δ₀ * L_phys N))`, the combined UV+IR Cauchy step bound:
      `‖S_lat (N + 1) n F - S_lat N n F‖ ≤ C_UV n F * symanzikUVWeight q (a N) + C_IR n F * exp(-Δ₀ * L_phys N)`.
    Then:
    1. There exists a **UNIQUE** full-sequence continuum limit `S_cont : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ`
       such that `Tendsto (fun N ↦ S_lat N n F) atTop (𝓝 (S_cont n F))` for EVERY `n` and `F`;
    2. Every strictly increasing subsequence `ν : ℕ → ℕ` converges to the **EXACT SAME** `S_cont`
       (strictly beating Arzelà–Ascoli subsequential weak compactness!);
    3. Explicit quantitative tail error bound at every rung `M`;
    4. Exact preservation of `S_0(F) = F 0`, shift / permutation / `O(4)` invariance, reflection
       positivity (`OS2`), positive variance floor, and non-vanishing `ursellCumulant4`. -/
theorem symanzik_ir_unique_continuum_limit
    (S_lat : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (a L_phys : ℕ → ℝ) (q : ℕ) {Δ₀ : ℝ} (_hΔ₀ : 0 < Δ₀)
    (ha_pos : ∀ N : ℕ, 0 < a N) (ha_sum : Summable a)
    (hIR_sum : Summable (fun N : ℕ ↦ Real.exp (-Δ₀ * L_phys N)))
    (C_UV C_IR : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
    (hC_UV_nn : ∀ n F, 0 ≤ C_UV n F) (hC_IR_nn : ∀ n F, 0 ≤ C_IR n F)
    (hstep : ∀ (N n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ‖S_lat (N + 1) n F - S_lat N n F‖ ≤
        C_UV n F * symanzikUVWeight q (a N) + C_IR n F * Real.exp (-Δ₀ * L_phys N)) :
    ∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun N : ℕ ↦ S_lat N n F) atTop (𝓝 (S_cont n F))) ∧
      (∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦ S_lat (ν k) n F) atTop (𝓝 (S_cont n F))) ∧
      (∀ (M n : ℕ) (F : OffDiagSchwartzSubmodule n),
        ‖S_cont n F - S_lat M n F‖ ≤
          ∑' k : ℕ, (C_UV n F * symanzikUVWeight q (a (M + k)) +
            C_IR n F * Real.exp (-Δ₀ * L_phys (M + k)))) ∧
      ((∀ N F, S_lat N 0 F = F.1 0) → ∀ F, S_cont 0 F = F.1 0) ∧
      ((∀ N n v F, S_lat N n (offDiagShiftN n v F) = S_lat N n F) →
        ∀ n v F, S_cont n (offDiagShiftN n v F) = S_cont n F) ∧
      ((∀ N n σ F, S_lat N n (offDiagPermN n σ F) = S_lat N n F) →
        ∀ n σ F, S_cont n (offDiagPermN n σ F) = S_cont n F) ∧
      ((∀ N n R F, S_lat N n (offDiagO4N n R F) = S_lat N n F) →
        ∀ n R F, S_cont n (offDiagO4N n R F) = S_cont n F) ∧
      ((∀ N R hR t₀ ht₀ f hf_bdd hf_pos,
          0 ≤ (S_lat N 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) →
        ∀ R hR t₀ ht₀ f hf_bdd hf_pos,
          0 ≤ (S_cont 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) ∧
      (∀ (T : SeparatedTestQuadruple4D) {δ₄ : ℝ}, 0 < δ₄ →
        (∀ᶠ N in atTop, δ₄ ≤ ‖ursellCumulant4 (S_lat N) T‖) →
        δ₄ ≤ ‖ursellCumulant4 S_cont T‖ ∧ ursellCumulant4 S_cont T ≠ 0) := by
  have hUV_sum : Summable (fun N : ℕ ↦ symanzikUVWeight q (a N)) :=
    summable_symanzik_a_sq_log_pow q a ha_pos ha_sum
  have hbound_sum : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Summable (fun N : ℕ ↦
        C_UV n F * symanzikUVWeight q (a N) + C_IR n F * Real.exp (-Δ₀ * L_phys N)) :=
    fun n F ↦ (hUV_sum.mul_left (C_UV n F)).add (hIR_sum.mul_left (C_IR n F))
  have hdiff_sum : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Summable (fun N : ℕ ↦ S_lat (N + 1) n F - S_lat N n F) :=
    fun n F ↦ Summable.of_norm_bounded (hbound_sum n F) (fun N ↦ hstep N n F)
  have htel : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n) (M : ℕ),
      S_lat M n F = S_lat 0 n F + ∑ k ∈ Finset.range M, (S_lat (k + 1) n F - S_lat k n F) := by
    intro n F M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring
  let limVal : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℂ :=
    fun n F ↦ S_lat 0 n F + ∑' k : ℕ, (S_lat (k + 1) n F - S_lat k n F)
  have htend_val : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun N : ℕ ↦ S_lat N n F) atTop (𝓝 (limVal n F)) := by
    intro n F
    have heq : (fun N : ℕ ↦ S_lat N n F) =
        fun N ↦ S_lat 0 n F + ∑ k ∈ Finset.range N, (S_lat (k + 1) n F - S_lat k n F) :=
      funext (htel n F)
    rw [heq]
    exact tendsto_const_nhds.add (hdiff_sum n F).hasSum.tendsto_sum_nat
  let S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun n ↦
    { toFun := limVal n
      map_add' := fun F G ↦ by
        have h1 := htend_val n (F + G)
        have h2 := (htend_val n F).add (htend_val n G)
        have heq : (fun N : ℕ ↦ S_lat N n (F + G)) = fun N ↦ S_lat N n F + S_lat N n G :=
          funext fun N ↦ map_add (S_lat N n) F G
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c F ↦ by
        have h1 := htend_val n (c • F)
        have h2 := (htend_val n F).const_mul c
        have heq : (fun N : ℕ ↦ S_lat N n (c • F)) = fun N ↦ c * S_lat N n F :=
          funext fun N ↦ by simp [smul_eq_mul]
        rw [heq] at h1
        simpa [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique h1 h2 }
  have htail : ∀ (M n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ‖S_cont n F - S_lat M n F‖ ≤
        ∑' k : ℕ, (C_UV n F * symanzikUVWeight q (a (M + k)) +
          C_IR n F * Real.exp (-Δ₀ * L_phys (M + k))) := by
    intro M n F
    have hshift_sum : Summable (fun k : ℕ ↦
        C_UV n F * symanzikUVWeight q (a (M + k)) + C_IR n F * Real.exp (-Δ₀ * L_phys (M + k))) :=
      (hbound_sum n F).comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
    have hfin_bd : ∀ K : ℕ, ‖S_lat (M + K) n F - S_lat M n F‖ ≤
        ∑' k : ℕ, (C_UV n F * symanzikUVWeight q (a (M + k)) +
          C_IR n F * Real.exp (-Δ₀ * L_phys (M + k))) := by
      intro K
      have htelK : S_lat (M + K) n F - S_lat M n F =
          ∑ k ∈ Finset.range K, (S_lat (M + k + 1) n F - S_lat (M + k) n F) := by
        induction K with
        | zero => simp
        | succ d ih =>
          have hidx : M + (d + 1) = M + d + 1 := by omega
          rw [hidx, Finset.sum_range_succ, ← ih]
          ring
      rw [htelK]
      calc ‖∑ k ∈ Finset.range K, (S_lat (M + k + 1) n F - S_lat (M + k) n F)‖
          ≤ ∑ k ∈ Finset.range K, ‖S_lat (M + k + 1) n F - S_lat (M + k) n F‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, (C_UV n F * symanzikUVWeight q (a (M + k)) +
              C_IR n F * Real.exp (-Δ₀ * L_phys (M + k))) :=
            Finset.sum_le_sum fun k _ ↦ hstep (M + k) n F
        _ ≤ ∑' k : ℕ, (C_UV n F * symanzikUVWeight q (a (M + k)) +
              C_IR n F * Real.exp (-Δ₀ * L_phys (M + k))) :=
            hshift_sum.sum_le_tsum (Finset.range K) fun k _ ↦ by
              have h1 : 0 ≤ C_UV n F * symanzikUVWeight q (a (M + k)) :=
                mul_nonneg (hC_UV_nn n F) (by unfold symanzikUVWeight; positivity)
              have h2 : 0 ≤ C_IR n F * Real.exp (-Δ₀ * L_phys (M + k)) :=
                mul_nonneg (hC_IR_nn n F) (Real.exp_pos _).le
              linarith
    have htend_MK : Tendsto (fun K : ℕ ↦ ‖S_lat (M + K) n F - S_lat M n F‖) atTop
        (𝓝 ‖S_cont n F - S_lat M n F‖) := by
      have h1 := (((htend_val n F).comp (tendsto_add_atTop_nat M)).sub_const (S_lat M n F)).norm
      exact h1.congr fun K ↦ by simp only [Function.comp_apply, add_comm]
    exact le_of_tendsto htend_MK (Eventually.of_forall hfin_bd)
  refine ⟨S_cont, ⟨htend_val,
    fun ν hν n F ↦ (htend_val n F).comp hν.tendsto_atTop,
    htail,
    fun h0 F ↦ tendsto_nhds_unique (htend_val 0 F)
      (by simpa only [h0] using tendsto_const_nhds (x := F.1 0)),
    fun hsh n v F ↦ by
      have h1 := htend_val n (offDiagShiftN n v F)
      have h2 := htend_val n F
      simp only [hsh] at h1
      exact tendsto_nhds_unique h1 h2,
    fun hp n σ F ↦ by
      have h1 := htend_val n (offDiagPermN n σ F)
      have h2 := htend_val n F
      simp only [hp] at h1
      exact tendsto_nhds_unique h1 h2,
    fun ho4 n R F ↦ by
      have h1 := htend_val n (offDiagO4N n R F)
      have h2 := htend_val n F
      simp only [ho4] at h1
      exact tendsto_nhds_unique h1 h2,
    fun hrp R hR t₀ ht₀ f hf_bdd hf_pos ↦ by
      have hre : Tendsto (fun N : ℕ ↦ (S_lat N 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re)
          atTop (𝓝 (S_cont 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) :=
        (Complex.continuous_re.tendsto _).comp (htend_val 2 _)
      exact ge_of_tendsto hre (Eventually.of_forall fun N ↦ hrp N R hR t₀ ht₀ f hf_bdd hf_pos),
    fun T {δ₄} hδ₄ hlb ↦
      let h := ursellCumulant4_limit_nonzero_of_cauchy S_lat S_cont T htend_val hδ₄ hlb
      ⟨h.2.1, h.2.2⟩⟩, ?_⟩
  intro S' hS'
  funext n
  ext F
  exact tendsto_nhds_unique (hS'.1 n F) (htend_val n F)

/-- **Uniform-`Δ₀` Spectral-Gap, Reflection-Positivity, & Non-Degeneracy Preservation Under
    Symanzik Cauchy Convergence (`symanzik_cauchy_preserves_spectral_gap_ge_delta0`):**
    If connected lattice Euclidean 2-point correlators `C_lat : ℕ → ℝ → ℝ` converge via summable
    Symanzik UV+IR Cauchy steps to a unique continuum correlator `C_cont : ℝ → ℝ`, obey uniform
    positive variance floor `0 < v₀ ≤ C_lat N 0`, and obey uniform exponential clustering
    `|C_lat N t| ≤ K * exp(-Δ₀ * t)` (`Δ₀ > 0`, `∀ t ≥ 0`), then:
    1. `C_cont` is the UNIQUE full-sequence limit of `C_lat`;
    2. `0 < v₀ ≤ C_cont 0` (non-degeneracy preserved);
    3. `|C_cont t| ≤ K * exp(-Δ₀ * t)` for all `t ≥ 0`;
    4. Every finite positive Borel spectral measure `μ` representing `C_cont t = ∫_{[0, ∞)} e^{-t E} dμ(E)`
       satisfies `μ (Set.Ico 0 Δ₀) = 0` (strict continuum spectral gap `Δ ≥ Δ₀ > 0`)! -/
theorem symanzik_cauchy_preserves_spectral_gap_ge_delta0
    (C_lat : ℕ → ℝ → ℝ) (a L_phys : ℕ → ℝ) (q : ℕ) {Δ₀ v₀ K : ℝ}
    (_hΔ₀ : 0 < Δ₀) (hv₀ : 0 < v₀)
    (ha_pos : ∀ N : ℕ, 0 < a N) (ha_sum : Summable a)
    (hIR_sum : Summable (fun N : ℕ ↦ Real.exp (-Δ₀ * L_phys N)))
    (B_UV B_IR : ℝ → ℝ)
    (hstep : ∀ (N : ℕ) (t : ℝ), |C_lat (N + 1) t - C_lat N t| ≤
      B_UV t * symanzikUVWeight q (a N) + B_IR t * Real.exp (-Δ₀ * L_phys N))
    (hvar : ∀ N : ℕ, v₀ ≤ C_lat N 0)
    (hclust : ∀ (N : ℕ) (t : ℝ), 0 ≤ t → |C_lat N t| ≤ K * Real.exp (-Δ₀ * t)) :
    ∃! C_cont : ℝ → ℝ,
      (∀ t : ℝ, Tendsto (fun N : ℕ ↦ C_lat N t) atTop (𝓝 (C_cont t))) ∧
      0 < C_cont 0 ∧ v₀ ≤ C_cont 0 ∧
      (∀ t : ℝ, 0 ≤ t → |C_cont t| ≤ K * Real.exp (-Δ₀ * t)) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        (∀ t : ℝ, 0 ≤ t → C_cont t = ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) →
        μ (Set.Ico 0 Δ₀) = 0) := by
  have hUV_sum := summable_symanzik_a_sq_log_pow q a ha_pos ha_sum
  have hdiff_sum : ∀ t : ℝ, Summable (fun N : ℕ ↦ C_lat (N + 1) t - C_lat N t) := fun t ↦
    Summable.of_norm_bounded ((hUV_sum.mul_left (B_UV t)).add (hIR_sum.mul_left (B_IR t)))
      (fun N ↦ by simpa only [Real.norm_eq_abs] using hstep N t)
  let C_cont : ℝ → ℝ := fun t ↦ C_lat 0 t + ∑' N : ℕ, (C_lat (N + 1) t - C_lat N t)
  have htend : ∀ t : ℝ, Tendsto (fun N : ℕ ↦ C_lat N t) atTop (𝓝 (C_cont t)) := by
    intro t
    have htel : ∀ M : ℕ, C_lat M t = C_lat 0 t + ∑ k ∈ Finset.range M, (C_lat (k + 1) t - C_lat k t) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
    rw [show (fun N : ℕ ↦ C_lat N t) =
      fun N ↦ C_lat 0 t + ∑ k ∈ Finset.range N, (C_lat (k + 1) t - C_lat k t) from funext htel]
    exact tendsto_const_nhds.add (hdiff_sum t).hasSum.tendsto_sum_nat
  have hv_ge : v₀ ≤ C_cont 0 := ge_of_tendsto (htend 0) (Eventually.of_forall hvar)
  have hcl_cont : ∀ t : ℝ, 0 ≤ t → |C_cont t| ≤ K * Real.exp (-Δ₀ * t) := fun t ht ↦
    le_of_tendsto (htend t).abs (Eventually.of_forall fun N ↦ hclust N t ht)
  refine ⟨C_cont, ⟨htend, lt_of_lt_of_le hv₀ hv_ge, hv_ge, hcl_cont, fun μ _ hrep ↦ ?_⟩, ?_⟩
  · refine laplace_exp_decay_measure_Ico_eq_zero μ (Δ := Δ₀) (C := K) fun t ht ↦ ?_
    rw [← hrep t ht]
    exact (le_abs_self (C_cont t)).trans (hcl_cont t ht)
  · intro C' hC'
    funext t
    exact tendsto_nhds_unique (hC'.1 t) (htend t)

/-- **Two-Sided Control (`subsequential_nonunique_alternating_control`):**
    The uniformly bounded sequence `s N = (-1 : ℝ) ^ N` admits two distinct convergent subsequences
    (`s (2 * k) → +1` and `s (2 * k + 1) → -1`, showing what bare Arzelà–Ascoli compactness allows),
    yet has NO full-sequence limit and violates every summable Cauchy increment bound! -/
theorem subsequential_nonunique_alternating_control :
    let s : ℕ → ℝ := fun N ↦ (-1 : ℝ) ^ N
    (∀ N : ℕ, |s N| ≤ 1) ∧
    Tendsto (fun k : ℕ ↦ s (2 * k)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ ↦ s (2 * k + 1)) atTop (𝓝 (-1)) ∧
    (¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L)) ∧
    (¬ Summable (fun N : ℕ ↦ |s (N + 1) - s N|)) := by
  intro s
  have hev : ∀ k : ℕ, s (2 * k) = 1 := fun k ↦ by
    dsimp [s]
    rw [pow_mul]
    norm_num
  have hodd : ∀ k : ℕ, s (2 * k + 1) = -1 := fun k ↦ by
    dsimp [s]
    rw [pow_succ, pow_mul]
    norm_num
  have ht_ev : Tendsto (fun k : ℕ ↦ s (2 * k)) atTop (𝓝 1) := by
    simp only [hev]
    exact tendsto_const_nhds
  have ht_odd : Tendsto (fun k : ℕ ↦ s (2 * k + 1)) atTop (𝓝 (-1)) := by
    simp only [hodd]
    exact tendsto_const_nhds
  refine ⟨fun N ↦ by dsimp [s]; rw [abs_pow, abs_neg, abs_one, one_pow],
    ht_ev, ht_odd, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hsm_ev : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp; omega
    have hsm_odd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp; omega
    have h1 : L = 1 := tendsto_nhds_unique (hL.comp hsm_ev.tendsto_atTop) ht_ev
    have h2 : L = -1 := tendsto_nhds_unique (hL.comp hsm_odd.tendsto_atTop) ht_odd
    linarith
  · intro hsum
    have hzero := hsum.tendsto_atTop_zero
    have hconst : ∀ N : ℕ, |s (N + 1) - s N| = 2 := by
      intro N
      dsimp [s]
      rw [pow_succ]
      have heq : (-1 : ℝ) ^ N * -1 - (-1 : ℝ) ^ N = -2 * (-1 : ℝ) ^ N := by ring
      rw [heq, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      norm_num
    simp only [hconst] at hzero
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
    norm_num at h20


/-! ## Section 3. K55 Full `SO(4)` Restoration (the Selection Rule, Irrational `arccos(3/5)/π`,
    6-Generator `so(4)` Commutator Closure, and Dense `SO(4)` Subgroup) -/

/-- Central 4D hypercubic inversion `-I_4 ∈ SignedPerm4` (`x ↦ -x`). -/
def centralInversion4 : SignedPerm4 := ⟨1, fun _ ↦ true⟩

lemma centralInversion4_toMatrix :
    SignedPerm4.toMatrix centralInversion4 = (-1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SignedPerm4.toMatrix, centralInversion4]

lemma centralInversion4_det : (SignedPerm4.toMatrix centralInversion4).det = 1 := by
  rw [centralInversion4_toMatrix, Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
  norm_num

/-- The central inversion `-I_4` is a rotation: its matrix lies in `SO(4)` (`det (-I_4) = 1`). -/
theorem centralInversion4_mem_specialOrthogonalGroup :
    SignedPerm4.toMatrix centralInversion4 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨SignedPerm4.toMatrix_mem_orthogonalGroup centralInversion4, centralInversion4_det⟩

/-- **THE SELECTION RULE OF THE WILSON MEASURE UNDER THE SIGNED PERMUTATIONS OF THE AXES.**
For a signed permutation `g` of the four axes, a box `N` whose sides `g` preserves, a plaquette
function invariant under conjugation and inversion, and any coupling: an observable `F` on the link
configurations that changes sign under `g` has mean zero.  It is `ymExpect4D_actConf` (the mean is
invariant under `g`) read on `F` and on `-F`.

What it is not: a statement about a Symanzik expansion.  No such expansion is an object of this
library, and nothing is said here of its dimension-5 terms.  The rule is at one coupling, one box
and one symmetry of the lattice, and it holds for every compact group. -/
theorem ymExpect4D_eq_zero_of_odd_actConf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (g : SignedPerm4) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : ∀ μ, N (g.perm μ) = N μ)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (F : (Link4D N → G) → ℝ)
    (hodd : ∀ U : Link4D N → G, F (actConf g h U) = -F U) :
    ymExpect4D G s β N F = 0 := by
  have hinv : ymExpect4D G s β N F = ymExpect4D G s β N (fun U ↦ F (actConf g h U)) :=
    ymExpect4D_actConf G g h hs_conj hs_inv β F
  have hneg : ymExpect4D G s β N (fun U ↦ F (actConf g h U)) = -ymExpect4D G s β N F := by
    have hfun : (fun U : Link4D N → G ↦ F (actConf g h U)) = fun U ↦ -F U := funext hodd
    rw [hfun]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G s β N F
  linarith

/-- **THE SELECTION RULE, SUMMED OVER THE SITES.**  A field `O x U` on the sites and a bijection `e`
of the sites with `O (e x) (actConf g h U) = -O x U` (the field is covariant under `g` with the
sign `-1`): the mean of its sum over the sites is zero.  The kernel's pseudoscalar is an instance
at every reflection of one axis (`plaqDualPseudoscalarField_reflAxis_neg`); under `-I_4` it is
even, and the rule at `-I_4` says nothing of it. -/
theorem ymExpect4D_sum_eq_zero_of_odd_covariant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (g : SignedPerm4) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : ∀ μ, N (g.perm μ) = N μ)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (O : Site4D N → (Link4D N → G) → ℝ)
    (e : Site4D N ≃ Site4D N)
    (hcov : ∀ (x : Site4D N) (U : Link4D N → G), O (e x) (actConf g h U) = -O x U) :
    ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, O x U) = 0 := by
  refine ymExpect4D_eq_zero_of_odd_actConf G g h hs_conj hs_inv β
    (fun U ↦ ∑ x : Site4D N, O x U) fun U ↦ ?_
  show ∑ x : Site4D N, O x (actConf g h U) = -∑ x : Site4D N, O x U
  calc ∑ x : Site4D N, O x (actConf g h U)
      = ∑ x : Site4D N, O (e x) (actConf g h U) :=
        (Equiv.sum_comp e fun x ↦ O x (actConf g h U)).symm
    _ = ∑ x : Site4D N, -O x U := Finset.sum_congr rfl fun x _ ↦ hcov x U
    _ = -∑ x : Site4D N, O x U := by rw [Finset.sum_neg_distrib]

/-- Chebyshev cosine polynomial sequence `T_n(x)` defined recursively by
    `T_0(x) = 1`, `T_1(x) = x`, `T_{n+2}(x) = 2 x T_{n+1}(x) - T_n(x)`. -/
def chebyshevCos (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebyshevCos x (n + 1) - chebyshevCos x n

lemma chebyshevCos_cos (θ : ℝ) (n : ℕ) :
    chebyshevCos (Real.cos θ) n = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebyshevCos]
    | 1 => simp [chebyshevCos]
    | m + 2 =>
      rw [chebyshevCos, ih (m + 1) (by omega), ih m (by omega)]
      have h1 : (((m + 2 : ℕ) : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((m : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

/-- **Chebyshev / Gaussian-Integer Exact Rational Evaluation & Irrationality of `arccos(3/5) / π`
    (`chebyshev_three_fifths_and_irrational_arccos`):**
    1. `chebyshevCos (3 / 5) n = (ab n).1 / 5 ^ n` and `Real.sin (n * arccos (3 / 5)) = (ab n).2 / 5 ^ n`;
    2. For all `n ≥ 1`, `5 ∤ (ab n).1` and `5 ∤ (ab n).2`;
    3. **`Irrational (Real.arccos (3 / 5) / Real.pi)`** holds unconditionally! -/
theorem chebyshev_three_fifths_and_irrational_arccos :
    (∀ n : ℕ, chebyshevCos (3 / 5) n = ((Aperanton.OneRotationRadial.ab n).1 : ℝ) / 5 ^ n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Aperanton.OneRotationRadial.ab n).1 % 5 = 3 ∧
      (Aperanton.OneRotationRadial.ab n).2 % 5 = 4) ∧
    Irrational (Real.arccos (3 / 5) / Real.pi) := by
  set θ₀ : ℝ := Real.arccos (3 / 5)
  have hc : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin θ₀ = 4 / 5 := by
    dsimp [θ₀]
    rw [Real.sin_arccos]
    have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [e]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · rw [← hc, chebyshevCos_cos, (Aperanton.OneRotationRadial.cos_sin_nat_mul hc hs n).1]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Aperanton.OneRotationRadial.ab_mod m
  · rintro ⟨q, hq⟩
    have hq_eq : θ₀ / Real.pi = (q.num : ℝ) / (q.den : ℝ) := by
      rw [← hq, Rat.cast_def]
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : (q.den : ℝ) * θ₀ = (q.num : ℝ) * Real.pi := by
      have h1 : θ₀ = ((q.num : ℝ) / (q.den : ℝ)) * Real.pi := (div_eq_iff hpi).mp hq_eq
      field_simp [hden_pos.ne'] at h1 ⊢
      linarith
    have hsin_eq : Real.sin ((q.den : ℝ) * θ₀) = 0 := by
      rw [hmul]
      exact Real.sin_int_mul_pi q.num
    exact Aperanton.OneRotationRadial.sin_nat_mul_ne_zero hc hs q.pos hsin_eq

/-- Explicit `Irrational (Real.arccos (3 / 5) / Real.pi)` corollary. -/
theorem irrational_arccos_three_fifths_div_pi :
    Irrational (Real.arccos (3 / 5) / Real.pi) :=
  chebyshev_three_fifths_and_irrational_arccos.2.2

/-- Canonical skew-symmetric `4 × 4` basis generator `L_{μν} = E_{μν} - E_{νμ}` of `so(4)`. -/
def so4Gen (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (if i = μ ∧ j = ν then (1 : ℝ) else 0) - (if i = ν ∧ j = μ then 1 else 0)

/-- Matrix Lie commutator `[A, B] = A * B - B * A`. -/
def matComm (A B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A * B - B * A

/-- The 6 canonical `so(4)` generators indexed by `Fin 6`:
    `0 ↦ L01`, `1 ↦ L02`, `2 ↦ L03`, `3 ↦ L12`, `4 ↦ L13`, `5 ↦ L23`. -/
def so4Basis : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩ => so4Gen 0 1
  | ⟨1, _⟩ => so4Gen 0 2
  | ⟨2, _⟩ => so4Gen 0 3
  | ⟨3, _⟩ => so4Gen 1 2
  | ⟨4, _⟩ => so4Gen 1 3
  | ⟨5, _⟩ => so4Gen 2 3

/-- Even signed-permutation subgroup `B_4^+ = {g ∈ SignedPerm4 | det(toMatrix g) = 1}`. -/
def evenSignedPerm4Subgroup : Subgroup SignedPerm4 where
  carrier := {g : SignedPerm4 | (SignedPerm4.toMatrix g).det = 1}
  one_mem' := by simp [SignedPerm4.toMatrix_one]
  mul_mem' := fun {a b} ha hb ↦ by
    change (SignedPerm4.toMatrix (a * b)).det = 1
    rw [SignedPerm4.toMatrix_mul, Matrix.det_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha ↦ by
    change (SignedPerm4.toMatrix a⁻¹).det = 1
    rw [← SignedPerm4.toMatrix_transpose, Matrix.det_transpose, ha]

/-- Helper: `det(toMatrix (reflAxis 0)) = -1`. -/
private lemma det_toMatrix_reflAxis0 : (SignedPerm4.toMatrix (reflAxis 0)).det = -1 := by
  have hdiag : SignedPerm4.toMatrix (reflAxis 0) = Matrix.diagonal ![-1, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SignedPerm4.toMatrix, reflAxis]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Helper: explicit Laplace expansion of `4 × 4` determinant along row 0. -/
private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove]
  norm_num [Fin.lt_def]
  ring

/-- Helper: every `SignedPerm4` matrix has determinant `+1` or `-1`. -/
private lemma det_toMatrix_eq_one_or_neg_one (g : SignedPerm4) :
    (SignedPerm4.toMatrix g).det = 1 ∨ (SignedPerm4.toMatrix g).det = -1 := by
  have horth : (SignedPerm4.toMatrix g).transpose * SignedPerm4.toMatrix g = 1 := by
    rw [SignedPerm4.toMatrix_transpose, ← SignedPerm4.toMatrix_mul, inv_mul_cancel,
      SignedPerm4.toMatrix_one]
  have hsq : ((SignedPerm4.toMatrix g).det) ^ 2 = 1 := by
    have hd := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    linarith [sq ((SignedPerm4.toMatrix g).det)]
  exact sq_eq_one_iff.mp hsq

/-- Exact cardinality `|B_4^+| = 192` of the even hyperoctahedral group `B_4^+ = B_4 ∩ SO(4)`,
    proved algebraically without `native_decide`. -/
theorem card_evenSignedPerm4 :
    Nat.card evenSignedPerm4Subgroup = 192 := by
  classical
  have hbij : Fintype.card {g : SignedPerm4 // g ∈ evenSignedPerm4Subgroup} =
      Fintype.card {g : SignedPerm4 // g ∉ evenSignedPerm4Subgroup} := by
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨reflAxis 0 * g, fun hmem ↦ by
          have hg' : (SignedPerm4.toMatrix g).det = 1 := hg
          have hd : (SignedPerm4.toMatrix (reflAxis 0 * g)).det = 1 := hmem
          rw [SignedPerm4.toMatrix_mul, Matrix.det_mul, det_toMatrix_reflAxis0, hg'] at hd
          norm_num at hd⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨reflAxis 0 * g, by
          change (SignedPerm4.toMatrix (reflAxis 0 * g)).det = 1
          rw [SignedPerm4.toMatrix_mul, Matrix.det_mul, det_toMatrix_reflAxis0]
          rcases det_toMatrix_eq_one_or_neg_one g with h1 | hm1
          · exact (hg (show g ∈ evenSignedPerm4Subgroup from h1)).elim
          · rw [hm1]; norm_num⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_assoc, reflAxis_mul_self, one_mul])
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_assoc, reflAxis_mul_self, one_mul]) }
  have hsum := Fintype.card_subtype_compl (fun g : SignedPerm4 ↦ g ∈ evenSignedPerm4Subgroup)
  rw [card_signedPerm4, ← hbij] at hsum
  rw [Nat.card_eq_fintype_card]
  omega

/-- Embedding of `evenSignedPerm4Subgroup` into `Matrix.specialOrthogonalGroup (Fin 4) ℝ = SO(4)`. -/
def evenSignedPerm4ToSO4 (g : evenSignedPerm4Subgroup) :
    Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨SignedPerm4.toMatrix g.1, ⟨SignedPerm4.toMatrix_mem_orthogonalGroup g.1, g.2⟩⟩

/-- Six explicit `B_4^+` elements (`det = +1`) conjugating `L01` to all 6 `so(4)` planes
    `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def evenPermForPlane : Fin 6 → SignedPerm4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ofPerm (Equiv.swap 1 2) * reflAxis 3
  | ⟨2, _⟩ => ofPerm (Equiv.swap 1 3) * reflAxis 2
  | ⟨3, _⟩ => ofPerm (Equiv.swap 0 1 * Equiv.swap 1 2)
  | ⟨4, _⟩ => ofPerm (Equiv.swap 0 1 * Equiv.swap 1 3)
  | ⟨5, _⟩ => ofPerm (Equiv.swap 0 2 * Equiv.swap 1 3)

private lemma evenPermForPlane_toMatrix_0 :
    SignedPerm4.toMatrix (evenPermForPlane 0) = 1 :=
  SignedPerm4.toMatrix_one

private lemma evenPermForPlane_toMatrix_1 :
    SignedPerm4.toMatrix (evenPermForPlane 1) =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPermForPlane, SignedPerm4.toMatrix, ofPerm, reflAxis, Equiv.swap_apply_def]

private lemma evenPermForPlane_toMatrix_2 :
    SignedPerm4.toMatrix (evenPermForPlane 2) =
      !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPermForPlane, SignedPerm4.toMatrix, ofPerm, reflAxis, Equiv.swap_apply_def]

private lemma evenPermForPlane_toMatrix_3 :
    SignedPerm4.toMatrix (evenPermForPlane 3) =
      !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPermForPlane, SignedPerm4.toMatrix, ofPerm, Equiv.swap_apply_def]

private lemma evenPermForPlane_toMatrix_4 :
    SignedPerm4.toMatrix (evenPermForPlane 4) =
      !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPermForPlane, SignedPerm4.toMatrix, ofPerm, Equiv.swap_apply_def]

private lemma evenPermForPlane_toMatrix_5 :
    SignedPerm4.toMatrix (evenPermForPlane 5) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPermForPlane, SignedPerm4.toMatrix, ofPerm, Equiv.swap_apply_def]

private lemma evenPermForPlane_mem (k : Fin 6) : evenPermForPlane k ∈ evenSignedPerm4Subgroup := by
  fin_cases k
  · exact evenSignedPerm4Subgroup.one_mem
  · change (SignedPerm4.toMatrix (evenPermForPlane 1)).det = 1
    rw [evenPermForPlane_toMatrix_1, det_fin_four]
    norm_num
  · change (SignedPerm4.toMatrix (evenPermForPlane 2)).det = 1
    rw [evenPermForPlane_toMatrix_2, det_fin_four]
    norm_num
  · change (SignedPerm4.toMatrix (evenPermForPlane 3)).det = 1
    rw [evenPermForPlane_toMatrix_3, det_fin_four]
    norm_num
  · change (SignedPerm4.toMatrix (evenPermForPlane 4)).det = 1
    rw [evenPermForPlane_toMatrix_4, det_fin_four]
    norm_num
  · change (SignedPerm4.toMatrix (evenPermForPlane 5)).det = 1
    rw [evenPermForPlane_toMatrix_5, det_fin_four]
    norm_num

/-- **Full 6-Generator `so(4)` Basis, `B_4^+` Conjugation, & Lie-Commutator Closure
    (`so4_six_generators_commutator_closure_and_even_conjugation`):**
    1. All 6 generators `so4Basis k` are skew-symmetric (`Xᵀ = -X`) and `LinearIndependent ℝ`;
    2. Every skew-symmetric `4 × 4` matrix `X` (`Xᵀ = -X`) is a unique linear combination of `so4Basis`;
    3. Every `so4Basis k` is an **even** signed-permutation conjugate `Pᵀ * L01 * P` (`P ∈ B_4^+ ⊂ SO(4)`);
    4. Exact matrix commutator closure: `[L01, L12] = L02`, `[L01, L13] = L03`, `[L02, L23] = L03`,
       `[L12, L23] = L13` (so `{L01, L12, L23}` generates all 6 basis elements of `so(4)` under
       `matComm`, and `[L01, L23] = 0`, `[L02, L13] = 0`, `[L03, L12] = 0` exhibits `so(4) ≅ so(3) ⊕ so(3)`!). -/
theorem so4_six_generators_commutator_closure_and_even_conjugation :
    (∀ k : Fin 6, (so4Basis k).transpose = -so4Basis k) ∧
    LinearIndependent ℝ so4Basis ∧
    (∀ X : Matrix (Fin 4) (Fin 4) ℝ, X.transpose = -X →
      X = X 0 1 • so4Gen 0 1 + X 0 2 • so4Gen 0 2 + X 0 3 • so4Gen 0 3 +
          X 1 2 • so4Gen 1 2 + X 1 3 • so4Gen 1 3 + X 2 3 • so4Gen 2 3) ∧
    (∀ k : Fin 6,
      (SignedPerm4.toMatrix (evenPermForPlane k)).transpose * so4Gen 0 1 *
        SignedPerm4.toMatrix (evenPermForPlane k) = so4Basis k) ∧
    (matComm (so4Gen 0 1) (so4Gen 1 2) = so4Gen 0 2 ∧
      matComm (so4Gen 0 1) (so4Gen 1 3) = so4Gen 0 3 ∧
      matComm (so4Gen 0 2) (so4Gen 2 3) = so4Gen 0 3 ∧
      matComm (so4Gen 1 2) (so4Gen 2 3) = so4Gen 1 3 ∧
      matComm (so4Gen 0 1) (so4Gen 2 3) = 0 ∧
      matComm (so4Gen 0 2) (so4Gen 1 3) = 0 ∧
      matComm (so4Gen 0 3) (so4Gen 1 2) = 0) := by
  refine ⟨fun k ↦ ?_, ?_, fun X hX ↦ ?_, fun k ↦ ?_, ?_⟩
  · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [so4Basis, so4Gen]
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hent : ∀ i j : Fin 4, (∑ l : Fin 6, c l • so4Basis l) i j = 0 := fun i j ↦ by
      rw [hc]
      rfl
    fin_cases k
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 0 1
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 0 2
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 0 3
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 1 2
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 1 3
    · simpa [Fin.sum_univ_six, so4Basis, so4Gen] using hent 2 3
  · have hskew : ∀ i j : Fin 4, X j i = -X i j := fun i j ↦ by
      have h := congrFun (congrFun hX i) j
      simpa [Matrix.transpose_apply] using h
    have hdiag : ∀ i : Fin 4, X i i = 0 := fun i ↦ by
      have h := hskew i i
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so4Gen, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
        hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  · fin_cases k
    · change (evenPermForPlane 0).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 0).toMatrix = so4Basis 0
      rw [evenPermForPlane_toMatrix_0]
      simp [so4Basis]
    · change (evenPermForPlane 1).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 1).toMatrix = so4Basis 1
      rw [evenPermForPlane_toMatrix_1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so4Basis, so4Gen, Matrix.mul_apply, Fin.sum_univ_four]
    · change (evenPermForPlane 2).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 2).toMatrix = so4Basis 2
      rw [evenPermForPlane_toMatrix_2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so4Basis, so4Gen, Matrix.mul_apply, Fin.sum_univ_four]
    · change (evenPermForPlane 3).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 3).toMatrix = so4Basis 3
      rw [evenPermForPlane_toMatrix_3]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so4Basis, so4Gen, Matrix.mul_apply, Fin.sum_univ_four]
    · change (evenPermForPlane 4).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 4).toMatrix = so4Basis 4
      rw [evenPermForPlane_toMatrix_4]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so4Basis, so4Gen, Matrix.mul_apply, Fin.sum_univ_four]
    · change (evenPermForPlane 5).toMatrixᵀ * so4Gen 0 1 * (evenPermForPlane 5).toMatrix = so4Basis 5
      rw [evenPermForPlane_toMatrix_5]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so4Basis, so4Gen, Matrix.mul_apply, Fin.sum_univ_four]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matComm, so4Gen, Matrix.mul_apply])

/-- Plane rotation in `(0, 1)` as an element of `SO(4) = Matrix.specialOrthogonalGroup (Fin 4) ℝ`. -/
def rot01SO4 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨rot01Matrix c s,
    ⟨(rot01Orthogonal c s hcs).2, by
      change (rot01Matrix c s).det = 1
      rw [det_fin_four]
      simp [rot01Matrix]
      nlinarith [hcs]⟩⟩

/-- Angle-parametrized `(0, 1)` rotation in `SO(4)`. -/
def rot01SO4Angle (φ : ℝ) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  rot01SO4 (Real.cos φ) (Real.sin φ) (Real.cos_sq_add_sin_sq φ)

/-- The single rational Pythagorean `(3, 4, 5)` rotation `R_{3,4,5} ∈ SO(4)`. -/
def rot345SO4 : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  rot01SO4 (3 / 5) (4 / 5) (by norm_num)

/-- Even signed-permutation conjugate of `rot01SO4Angle φ` producing all 6 coordinate-plane
    rotations inside `SO(4)`. -/
def givensSO4 (k : Fin 6) (φ : ℝ) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  (evenSignedPerm4ToSO4 ⟨evenPermForPlane k, evenPermForPlane_mem k⟩)⁻¹ *
    rot01SO4Angle φ *
    evenSignedPerm4ToSO4 ⟨evenPermForPlane k, evenPermForPlane_mem k⟩

private lemma continuous_rot01SO4Angle : Continuous rot01SO4Angle := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (dsimp only [rot01SO4Angle, rot01SO4, rot01Matrix]; fun_prop)

private lemma rot01SO4Angle_add (φ ψ : ℝ) :
    rot01SO4Angle (φ + ψ) = rot01SO4Angle φ * rot01SO4Angle ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01SO4Angle, rot01SO4, rot01Matrix, Real.cos_add, Real.sin_add] <;> ring

private lemma rot01SO4Angle_zero : rot01SO4Angle 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot01SO4Angle, rot01SO4, rot01Matrix]

private lemma rot01SO4Angle_zpow (θ : ℝ) (n : ℤ) :
    rot01SO4Angle ((n : ℝ) * θ) = rot01SO4Angle θ ^ n := by
  have hnat : ∀ m : ℕ, rot01SO4Angle ((m : ℝ) * θ) = rot01SO4Angle θ ^ m := by
    intro m
    induction m with
    | zero => simp [rot01SO4Angle_zero]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
      rw [e, rot01SO4Angle_add, ih, pow_succ]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnat m
  · have hneg : rot01SO4Angle (-(m : ℝ) * θ) * rot01SO4Angle ((m : ℝ) * θ) = 1 := by
      rw [← rot01SO4Angle_add]
      simp [rot01SO4Angle_zero]
    have hinv : rot01SO4Angle (-(m : ℝ) * θ) = (rot01SO4Angle ((m : ℝ) * θ))⁻¹ :=
      eq_inv_of_mul_eq_one_left hneg
    have e : (((-(m : ℤ) : ℤ) : ℝ)) * θ = -(m : ℝ) * θ := by push_cast; ring
    rw [e, hinv, hnat m, _root_.zpow_neg, zpow_natCast]

private lemma even_givens_val_mul (k : Fin 6) (φ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ((givensSO4 k φ).1 * M) =
      (SignedPerm4.toMatrix (evenPermForPlane k)).transpose * rot01Matrix (Real.cos φ) (Real.sin φ) *
        SignedPerm4.toMatrix (evenPermForPlane k) * M := by
  have hinv : ((evenSignedPerm4ToSO4 ⟨evenPermForPlane k, evenPermForPlane_mem k⟩)⁻¹).1 =
      (SignedPerm4.toMatrix (evenPermForPlane k)).transpose := by
    change star (SignedPerm4.toMatrix (evenPermForPlane k)) = _
    ext i j
    simp
  have hcoe : (givensSO4 k φ).1 =
      ((evenSignedPerm4ToSO4 ⟨evenPermForPlane k, evenPermForPlane_mem k⟩)⁻¹).1 *
        (rot01SO4Angle φ).1 *
        (evenSignedPerm4ToSO4 ⟨evenPermForPlane k, evenPermForPlane_mem k⟩).1 := rfl
  rw [hcoe, hinv]
  rfl

/-- Helper: Givens elimination of two rows `(a, b)` inside `SO(4)` using `givensSO4 k`. -/
private lemma givensSO4_apply_col (k : Fin 6) (φ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    ((givensSO4 k φ).1 * M) 0 j =
      (match k with
        | ⟨0, _⟩ => Real.cos φ * M 0 j - Real.sin φ * M 1 j
        | ⟨1, _⟩ => Real.cos φ * M 0 j - Real.sin φ * M 2 j
        | ⟨2, _⟩ => Real.cos φ * M 0 j - Real.sin φ * M 3 j
        | ⟨3, _⟩ => M 0 j
        | ⟨4, _⟩ => M 0 j
        | ⟨5, _⟩ => M 0 j) ∧
    ((givensSO4 k φ).1 * M) 1 j =
      (match k with
        | ⟨0, _⟩ => Real.sin φ * M 0 j + Real.cos φ * M 1 j
        | ⟨1, _⟩ => M 1 j
        | ⟨2, _⟩ => M 1 j
        | ⟨3, _⟩ => Real.cos φ * M 1 j - Real.sin φ * M 2 j
        | ⟨4, _⟩ => Real.cos φ * M 1 j - Real.sin φ * M 3 j
        | ⟨5, _⟩ => M 1 j) ∧
    ((givensSO4 k φ).1 * M) 2 j =
      (match k with
        | ⟨0, _⟩ => M 2 j
        | ⟨1, _⟩ => Real.sin φ * M 0 j + Real.cos φ * M 2 j
        | ⟨2, _⟩ => M 2 j
        | ⟨3, _⟩ => Real.sin φ * M 1 j + Real.cos φ * M 2 j
        | ⟨4, _⟩ => M 2 j
        | ⟨5, _⟩ => Real.cos φ * M 2 j - Real.sin φ * M 3 j) ∧
    ((givensSO4 k φ).1 * M) 3 j =
      (match k with
        | ⟨0, _⟩ => M 3 j
        | ⟨1, _⟩ => M 3 j
        | ⟨2, _⟩ => Real.sin φ * M 0 j + Real.cos φ * M 3 j
        | ⟨3, _⟩ => M 3 j
        | ⟨4, _⟩ => Real.sin φ * M 1 j + Real.cos φ * M 3 j
        | ⟨5, _⟩ => Real.sin φ * M 2 j + Real.cos φ * M 3 j) := by
  fin_cases k
  · have hmat : (givensSO4 0 φ).1 * M =
        (evenPermForPlane 0).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 0).toMatrix * M := even_givens_val_mul 0 φ M
    rw [evenPermForPlane_toMatrix_0] at hmat
    change ((givensSO4 0 φ).1 * M) 0 j = _ ∧ ((givensSO4 0 φ).1 * M) 1 j = _ ∧
      ((givensSO4 0 φ).1 * M) 2 j = _ ∧ ((givensSO4 0 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩
  · have hmat : (givensSO4 1 φ).1 * M =
        (evenPermForPlane 1).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 1).toMatrix * M := even_givens_val_mul 1 φ M
    rw [evenPermForPlane_toMatrix_1] at hmat
    change ((givensSO4 1 φ).1 * M) 0 j = _ ∧ ((givensSO4 1 φ).1 * M) 1 j = _ ∧
      ((givensSO4 1 φ).1 * M) 2 j = _ ∧ ((givensSO4 1 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩
  · have hmat : (givensSO4 2 φ).1 * M =
        (evenPermForPlane 2).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 2).toMatrix * M := even_givens_val_mul 2 φ M
    rw [evenPermForPlane_toMatrix_2] at hmat
    change ((givensSO4 2 φ).1 * M) 0 j = _ ∧ ((givensSO4 2 φ).1 * M) 1 j = _ ∧
      ((givensSO4 2 φ).1 * M) 2 j = _ ∧ ((givensSO4 2 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩
  · have hmat : (givensSO4 3 φ).1 * M =
        (evenPermForPlane 3).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 3).toMatrix * M := even_givens_val_mul 3 φ M
    rw [evenPermForPlane_toMatrix_3] at hmat
    change ((givensSO4 3 φ).1 * M) 0 j = _ ∧ ((givensSO4 3 φ).1 * M) 1 j = _ ∧
      ((givensSO4 3 φ).1 * M) 2 j = _ ∧ ((givensSO4 3 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩
  · have hmat : (givensSO4 4 φ).1 * M =
        (evenPermForPlane 4).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 4).toMatrix * M := even_givens_val_mul 4 φ M
    rw [evenPermForPlane_toMatrix_4] at hmat
    change ((givensSO4 4 φ).1 * M) 0 j = _ ∧ ((givensSO4 4 φ).1 * M) 1 j = _ ∧
      ((givensSO4 4 φ).1 * M) 2 j = _ ∧ ((givensSO4 4 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩
  · have hmat : (givensSO4 5 φ).1 * M =
        (evenPermForPlane 5).toMatrixᵀ * rot01Matrix (Real.cos φ) (Real.sin φ) *
          (evenPermForPlane 5).toMatrix * M := even_givens_val_mul 5 φ M
    rw [evenPermForPlane_toMatrix_5] at hmat
    change ((givensSO4 5 φ).1 * M) 0 j = _ ∧ ((givensSO4 5 φ).1 * M) 1 j = _ ∧
      ((givensSO4 5 φ).1 * M) 2 j = _ ∧ ((givensSO4 5 φ).1 * M) 3 j = _
    rw [hmat]
    refine ⟨by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four],
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]; ring,
            by simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four]⟩

private lemma so4_col_norm_sq (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (j : Fin 4) :
    (Q.1 0 j) ^ 2 + (Q.1 1 j) ^ 2 + (Q.1 2 j) ^ 2 + (Q.1 3 j) ^ 2 = 1 := by
  have horth : Q.1.transpose * Q.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp Q.2.1
  have hjj := congrFun (congrFun horth j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_four] at hjj
  nlinarith

private lemma so4_row_norm_sq (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i : Fin 4) :
    (Q.1 i 0) ^ 2 + (Q.1 i 1) ^ 2 + (Q.1 i 2) ^ 2 + (Q.1 i 3) ^ 2 = 1 := by
  have horth : Q.1 * Q.1.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp Q.2.1
  have hii := congrFun (congrFun horth i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_four] at hii
  nlinarith

private lemma eq_one_of_sq_eq_one_and_nn {x : ℝ} (hnn : 0 ≤ x) (hsq : x ^ 2 = 1) : x = 1 := by
  nlinarith [sq_nonneg (x - 1)]

private lemma zero_of_sq_sum3' {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩

private lemma zero_of_sq_sum2' {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

private lemma zero_of_sq_eq_zero' {a : ℝ} (h : a ^ 2 = 0) : a = 0 := by
  nlinarith [sq_nonneg a]

private lemma so4_eq_one_of_upper_diag (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h00 : Q.1 0 0 = 1) (h01 : Q.1 0 1 = 0) (h02 : Q.1 0 2 = 0) (h03 : Q.1 0 3 = 0)
    (h10 : Q.1 1 0 = 0) (h11 : Q.1 1 1 = 1) (h12 : Q.1 1 2 = 0) (h13 : Q.1 1 3 = 0)
    (h20 : Q.1 2 0 = 0) (h21 : Q.1 2 1 = 0) (h22 : Q.1 2 2 = 1) (h23 : Q.1 2 3 = 0)
    (h30 : Q.1 3 0 = 0) (h31 : Q.1 3 1 = 0) (h32 : Q.1 3 2 = 0) :
    Q = 1 := by
  have h33 : Q.1 3 3 = 1 := by
    have hdet : Q.1.det = 1 := Q.2.2
    rw [det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32] at hdet
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h03
          | exact h10 | exact h11 | exact h12 | exact h13
          | exact h20 | exact h21 | exact h22 | exact h23
          | exact h30 | exact h31 | exact h32 | exact h33

/-- **Blueprint-K55 Full `SO(4)` Density Theorem (`dense_subgroup_SO4_of_signedPermEven_and_rot345`):**
    The subgroup `H ≤ Matrix.specialOrthogonalGroup (Fin 4) ℝ` generated strictly inside `SO(4)`
    (`det = +1`) by the 192-element even hyperoctahedral group `B_4^+` and the single rational
    Pythagorean rotation `rot345SO4` (`cos = 3/5, sin = 4/5`) is **dense in `SO(4)`**; equivalently,
    every closed subgroup of `SO(4)` containing `B_4^+` and `rot345SO4` equals `⊤`! -/
theorem dense_subgroup_SO4_of_signedPermEven_and_rot345
    (H : Subgroup (Matrix.specialOrthogonalGroup (Fin 4) ℝ))
    (hclosed : IsClosed (H : Set (Matrix.specialOrthogonalGroup (Fin 4) ℝ)))
    (heven : ∀ g : evenSignedPerm4Subgroup, evenSignedPerm4ToSO4 g ∈ H)
    (hrot345 : rot345SO4 ∈ H) :
    H = ⊤ := by
  -- Step 1: `rot01SO4Angle φ ∈ H` for all `φ ∈ ℝ` using irrational `arccos(3/5)` density
  have hrot01_all : ∀ φ : ℝ, rot01SO4Angle φ ∈ H := by
    let θ₀ : ℝ := Real.arccos (3 / 5)
    have hc : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs : Real.sin θ₀ = 4 / 5 := by
      dsimp [θ₀]
      rw [Real.sin_arccos]
      have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
      rw [e]
      exact Real.sqrt_sq (by norm_num)
    have hθ₀ : rot01SO4Angle θ₀ ∈ H := by
      have heq : rot01SO4Angle θ₀ = rot345SO4 := by
        ext i j
        simp [rot01SO4Angle, rot345SO4, rot01SO4, hc, hs]
      rw [heq]
      exact hrot345
    have hset : Aperanton.OneRotationRadial.angleSet θ₀ ⊆ rot01SO4Angle ⁻¹' (H : Set _) := by
      rintro ψ ⟨n, k, rfl⟩
      change rot01SO4Angle ((n : ℝ) * θ₀ + (k : ℝ) * (2 * Real.pi)) ∈ H
      have hper : rot01SO4Angle ((n : ℝ) * θ₀ + (k : ℝ) * (2 * Real.pi)) =
          rot01SO4Angle ((n : ℝ) * θ₀) := by
        ext i j
        simp [rot01SO4Angle, rot01SO4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      rw [hper, rot01SO4Angle_zpow]
      exact H.zpow_mem hθ₀ n
    have hpre_closed : IsClosed (rot01SO4Angle ⁻¹' (H : Set _)) :=
      hclosed.preimage continuous_rot01SO4Angle
    have hdense := Aperanton.OneRotationRadial.dense_angles hc hs
    have huniv : Set.univ ⊆ rot01SO4Angle ⁻¹' (H : Set _) := by
      calc Set.univ = closure (Aperanton.OneRotationRadial.angleSet θ₀) := hdense.closure_eq.symm
        _ ⊆ closure (rot01SO4Angle ⁻¹' (H : Set _)) := closure_mono hset
        _ = rot01SO4Angle ⁻¹' (H : Set _) := hpre_closed.closure_eq
    intro φ
    exact huniv (Set.mem_univ φ)
  -- Step 2: All 6 Givens plane subgroups `givensSO4 k φ ∈ H` by `B_4^+` conjugation
  have hgiv : ∀ (k : Fin 6) (φ : ℝ), givensSO4 k φ ∈ H := fun k φ ↦
    H.mul_mem (H.mul_mem (H.inv_mem (heven ⟨evenPermForPlane k, evenPermForPlane_mem k⟩))
      (hrot01_all φ)) (heven ⟨evenPermForPlane k, evenPermForPlane_mem k⟩)
  -- Step 3: Reduce arbitrary `Q ∈ SO(4)` to `1` by 6 Givens rotations (det = +1 pins `Q₆ 3 3 = 1`!)
  rw [eq_top_iff]
  intro Q _
  obtain ⟨φ₁, _, hφ₁⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q.1 0 0) (Q.1 1 0)
  obtain ⟨Q₁, hQ₁⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 0 φ₁ * Q := ⟨_, rfl⟩
  have hQ₁_val : Q₁.1 = (givensSO4 0 φ₁).1 * Q.1 := congrArg Subtype.val hQ₁
  have hQ₁_10 : Q₁.1 1 0 = 0 := by
    rw [hQ₁_val]
    exact (givensSO4_apply_col 0 φ₁ Q.1 0).2.1.trans hφ₁
  obtain ⟨φ₂, _, hφ₂⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₁.1 0 0) (Q₁.1 2 0)
  obtain ⟨Q₂, hQ₂⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 1 φ₂ * Q₁ := ⟨_, rfl⟩
  have hQ₂_val : Q₂.1 = (givensSO4 1 φ₂).1 * Q₁.1 := congrArg Subtype.val hQ₂
  have hQ₂_10 : Q₂.1 1 0 = 0 := by
    rw [hQ₂_val]
    exact (givensSO4_apply_col 1 φ₂ Q₁.1 0).2.1.trans hQ₁_10
  have hQ₂_20 : Q₂.1 2 0 = 0 := by
    rw [hQ₂_val]
    exact (givensSO4_apply_col 1 φ₂ Q₁.1 0).2.2.1.trans hφ₂
  obtain ⟨φ₃, hφ₃_pos, hφ₃⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₂.1 0 0) (Q₂.1 3 0)
  obtain ⟨Q₃, hQ₃⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 2 φ₃ * Q₂ := ⟨_, rfl⟩
  have hQ₃_val : Q₃.1 = (givensSO4 2 φ₃).1 * Q₂.1 := congrArg Subtype.val hQ₃
  have hQ₃_10 : Q₃.1 1 0 = 0 := by
    rw [hQ₃_val]
    exact (givensSO4_apply_col 2 φ₃ Q₂.1 0).2.1.trans hQ₂_10
  have hQ₃_20 : Q₃.1 2 0 = 0 := by
    rw [hQ₃_val]
    exact (givensSO4_apply_col 2 φ₃ Q₂.1 0).2.2.1.trans hQ₂_20
  have hQ₃_30 : Q₃.1 3 0 = 0 := by
    rw [hQ₃_val]
    exact (givensSO4_apply_col 2 φ₃ Q₂.1 0).2.2.2.trans hφ₃
  have hQ₃_00_nn : 0 ≤ Q₃.1 0 0 := by
    rw [hQ₃_val, (givensSO4_apply_col 2 φ₃ Q₂.1 0).1, hφ₃_pos]
    exact Real.sqrt_nonneg _
  have hQ₃_00 : Q₃.1 0 0 = 1 := by
    have hcol := so4_col_norm_sq Q₃ 0
    rw [hQ₃_10, hQ₃_20, hQ₃_30] at hcol
    exact eq_one_of_sq_eq_one_and_nn hQ₃_00_nn (by linarith)
  have hQ₃_row0 : Q₃.1 0 1 = 0 ∧ Q₃.1 0 2 = 0 ∧ Q₃.1 0 3 = 0 := by
    have hrow := so4_row_norm_sq Q₃ 0
    rw [hQ₃_00] at hrow
    exact zero_of_sq_sum3' (by linarith)
  obtain ⟨φ₄, _, hφ₄⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₃.1 1 1) (Q₃.1 2 1)
  obtain ⟨Q₄, hQ₄⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 3 φ₄ * Q₃ := ⟨_, rfl⟩
  have hQ₄_val : Q₄.1 = (givensSO4 3 φ₄).1 * Q₃.1 := congrArg Subtype.val hQ₄
  have hQ₄_row0 : ∀ j : Fin 4, Q₄.1 0 j = Q₃.1 0 j := fun j ↦ by
    rw [hQ₄_val]
    exact (givensSO4_apply_col 3 φ₄ Q₃.1 j).1
  have hQ₄_col0 : Q₄.1 1 0 = 0 ∧ Q₄.1 2 0 = 0 ∧ Q₄.1 3 0 = 0 := by
    rw [hQ₄_val]
    have h1 := (givensSO4_apply_col 3 φ₄ Q₃.1 0).2.1
    have h2 := (givensSO4_apply_col 3 φ₄ Q₃.1 0).2.2.1
    have h3 := (givensSO4_apply_col 3 φ₄ Q₃.1 0).2.2.2
    exact ⟨by rw [h1, hQ₃_10, hQ₃_20]; ring,
      by rw [h2, hQ₃_10, hQ₃_20]; ring,
      h3.trans hQ₃_30⟩
  have hQ₄_21 : Q₄.1 2 1 = 0 := by
    rw [hQ₄_val]
    exact (givensSO4_apply_col 3 φ₄ Q₃.1 1).2.2.1.trans hφ₄
  obtain ⟨φ₅, hφ₅_pos, hφ₅⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₄.1 1 1) (Q₄.1 3 1)
  obtain ⟨Q₅, hQ₅⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 4 φ₅ * Q₄ := ⟨_, rfl⟩
  have hQ₅_val : Q₅.1 = (givensSO4 4 φ₅).1 * Q₄.1 := congrArg Subtype.val hQ₅
  have hQ₅_row0 : ∀ j : Fin 4, Q₅.1 0 j = Q₃.1 0 j := fun j ↦ by
    rw [hQ₅_val]
    exact ((givensSO4_apply_col 4 φ₅ Q₄.1 j).1).trans (hQ₄_row0 j)
  have hQ₅_col0 : Q₅.1 1 0 = 0 ∧ Q₅.1 2 0 = 0 ∧ Q₅.1 3 0 = 0 := by
    rw [hQ₅_val]
    have h1 := (givensSO4_apply_col 4 φ₅ Q₄.1 0).2.1
    have h2 := (givensSO4_apply_col 4 φ₅ Q₄.1 0).2.2.1
    have h3 := (givensSO4_apply_col 4 φ₅ Q₄.1 0).2.2.2
    exact ⟨by rw [h1, hQ₄_col0.1, hQ₄_col0.2.2]; ring,
      h2.trans hQ₄_col0.2.1,
      by rw [h3, hQ₄_col0.1, hQ₄_col0.2.2]; ring⟩
  have hQ₅_21 : Q₅.1 2 1 = 0 := by
    rw [hQ₅_val]
    exact (givensSO4_apply_col 4 φ₅ Q₄.1 1).2.2.1.trans hQ₄_21
  have hQ₅_31 : Q₅.1 3 1 = 0 := by
    rw [hQ₅_val]
    exact (givensSO4_apply_col 4 φ₅ Q₄.1 1).2.2.2.trans hφ₅
  have hQ₅_11_nn : 0 ≤ Q₅.1 1 1 := by
    rw [hQ₅_val, (givensSO4_apply_col 4 φ₅ Q₄.1 1).2.1, hφ₅_pos]
    exact Real.sqrt_nonneg _
  have hQ₅_11 : Q₅.1 1 1 = 1 := by
    have hcol := so4_col_norm_sq Q₅ 1
    rw [hQ₅_row0 1, hQ₃_row0.1, hQ₅_21, hQ₅_31] at hcol
    exact eq_one_of_sq_eq_one_and_nn hQ₅_11_nn (by linarith)
  have hQ₅_row1 : Q₅.1 1 2 = 0 ∧ Q₅.1 1 3 = 0 := by
    have hrow := so4_row_norm_sq Q₅ 1
    rw [hQ₅_col0.1, hQ₅_11] at hrow
    exact zero_of_sq_sum2' (by linarith)
  obtain ⟨φ₆, hφ₆_pos, hφ₆⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₅.1 2 2) (Q₅.1 3 2)
  obtain ⟨Q₆, hQ₆⟩ : ∃ M : Matrix.specialOrthogonalGroup (Fin 4) ℝ, M = givensSO4 5 φ₆ * Q₅ := ⟨_, rfl⟩
  have hQ₆_val : Q₆.1 = (givensSO4 5 φ₆).1 * Q₅.1 := congrArg Subtype.val hQ₆
  have hQ₆_row0 : ∀ j : Fin 4, Q₆.1 0 j = Q₃.1 0 j := fun j ↦ by
    rw [hQ₆_val]
    exact ((givensSO4_apply_col 5 φ₆ Q₅.1 j).1).trans (hQ₅_row0 j)
  have hQ₆_row1 : ∀ j : Fin 4, Q₆.1 1 j = Q₅.1 1 j := fun j ↦ by
    rw [hQ₆_val]
    exact (givensSO4_apply_col 5 φ₆ Q₅.1 j).2.1
  have hQ₆_20 : Q₆.1 2 0 = 0 := by
    rw [hQ₆_val, (givensSO4_apply_col 5 φ₆ Q₅.1 0).2.2.1, hQ₅_col0.2.1, hQ₅_col0.2.2]
    ring
  have hQ₆_30 : Q₆.1 3 0 = 0 := by
    rw [hQ₆_val, (givensSO4_apply_col 5 φ₆ Q₅.1 0).2.2.2, hQ₅_col0.2.1, hQ₅_col0.2.2]
    ring
  have hQ₆_21 : Q₆.1 2 1 = 0 := by
    rw [hQ₆_val, (givensSO4_apply_col 5 φ₆ Q₅.1 1).2.2.1, hQ₅_21, hQ₅_31]
    ring
  have hQ₆_31 : Q₆.1 3 1 = 0 := by
    rw [hQ₆_val, (givensSO4_apply_col 5 φ₆ Q₅.1 1).2.2.2, hQ₅_21, hQ₅_31]
    ring
  have hQ₆_32 : Q₆.1 3 2 = 0 := by
    rw [hQ₆_val]
    exact (givensSO4_apply_col 5 φ₆ Q₅.1 2).2.2.2.trans hφ₆
  have hQ₆_22_nn : 0 ≤ Q₆.1 2 2 := by
    rw [hQ₆_val, (givensSO4_apply_col 5 φ₆ Q₅.1 2).2.2.1, hφ₆_pos]
    exact Real.sqrt_nonneg _
  have hQ₆_22 : Q₆.1 2 2 = 1 := by
    have hcol := so4_col_norm_sq Q₆ 2
    rw [hQ₆_row0 2, hQ₃_row0.2.1, hQ₆_row1 2, hQ₅_row1.1, hQ₆_32] at hcol
    exact eq_one_of_sq_eq_one_and_nn hQ₆_22_nn (by linarith)
  have hQ₆_23 : Q₆.1 2 3 = 0 := by
    have hrow := so4_row_norm_sq Q₆ 2
    rw [hQ₆_20, hQ₆_21, hQ₆_22] at hrow
    exact zero_of_sq_eq_zero' (by linarith)
  have hQ₆_eq_one : Q₆ = 1 :=
    so4_eq_one_of_upper_diag Q₆
      ((hQ₆_row0 0).trans hQ₃_00)
      ((hQ₆_row0 1).trans hQ₃_row0.1)
      ((hQ₆_row0 2).trans hQ₃_row0.2.1)
      ((hQ₆_row0 3).trans hQ₃_row0.2.2)
      ((hQ₆_row1 0).trans hQ₅_col0.1)
      ((hQ₆_row1 1).trans hQ₅_11)
      ((hQ₆_row1 2).trans hQ₅_row1.1)
      ((hQ₆_row1 3).trans hQ₅_row1.2)
      hQ₆_20 hQ₆_21 hQ₆_22 hQ₆_23 hQ₆_30 hQ₆_31 hQ₆_32
  -- Unwind `givensSO4 5 φ₆ * ... * givensSO4 0 φ₁ * Q = 1`
  have hG_mem :
      givensSO4 5 φ₆ * (givensSO4 4 φ₅ * (givensSO4 3 φ₄ *
        (givensSO4 2 φ₃ * (givensSO4 1 φ₂ * givensSO4 0 φ₁)))) ∈ H :=
    H.mul_mem (hgiv 5 φ₆) (H.mul_mem (hgiv 4 φ₅) (H.mul_mem (hgiv 3 φ₄)
      (H.mul_mem (hgiv 2 φ₃) (H.mul_mem (hgiv 1 φ₂) (hgiv 0 φ₁)))))
  have hprod :
      givensSO4 5 φ₆ * (givensSO4 4 φ₅ * (givensSO4 3 φ₄ *
        (givensSO4 2 φ₃ * (givensSO4 1 φ₂ * givensSO4 0 φ₁)))) * Q = 1 := by
    rw [hQ₆, hQ₅, hQ₄, hQ₃, hQ₂, hQ₁] at hQ₆_eq_one
    simpa [mul_assoc] using hQ₆_eq_one
  have hQ_eq :
      Q = (givensSO4 5 φ₆ * (givensSO4 4 φ₅ * (givensSO4 3 φ₄ *
        (givensSO4 2 φ₃ * (givensSO4 1 φ₂ * givensSO4 0 φ₁)))))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [hQ_eq]
  exact H.inv_mem hG_mem

/-- **Two-Sided Control (`even_hyperoctahedral_not_dense_SO4`):**
    The finite 192-element even hyperoctahedral subgroup `B_4^+ ⊂ SO(4)` alone does NOT contain
    `rot345SO4` (its matrix entries lie in `{-1, 0, 1}` whereas `rot345SO4.1 0 0 = 3 / 5`), so its
    image in `SO(4)` is a proper finite (hence closed) subgroup `≠ ⊤`, and `spin4Harmonic4D` is
    `B_4^+`-invariant yet non-constant under `rot345SO4`! -/
theorem even_hyperoctahedral_not_dense_SO4 :
    (∀ g : evenSignedPerm4Subgroup, evenSignedPerm4ToSO4 g ≠ rot345SO4) ∧
    (Subgroup.map
      ({ toFun := evenSignedPerm4ToSO4
         map_one' := Subtype.ext SignedPerm4.toMatrix_one
         map_mul' := fun a b ↦ Subtype.ext (SignedPerm4.toMatrix_mul a.1 b.1) } :
        evenSignedPerm4Subgroup →* Matrix.specialOrthogonalGroup (Fin 4) ℝ) ⊤ ≠ ⊤) ∧
    (spin4Harmonic4D (rot345SO4.1.mulVec ![1, 0, 0, 0]) ≠ spin4Harmonic4D ![1, 0, 0, 0]) := by
  have hnot_mem : ∀ g : evenSignedPerm4Subgroup, evenSignedPerm4ToSO4 g ≠ rot345SO4 := by
    intro g heq
    have h00 : (evenSignedPerm4ToSO4 g).1 0 0 = rot345SO4.1 0 0 :=
      congrArg (fun M : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ M.1 0 0) heq
    simp only [evenSignedPerm4ToSO4, rot345SO4, rot01SO4, rot01Matrix, SignedPerm4.toMatrix,
      Matrix.of_apply, Matrix.cons_val_zero] at h00
    split_ifs at h00 <;> norm_num at h00
  refine ⟨hnot_mem, fun htop ↦ ?_, ?_⟩
  · have hmem : rot345SO4 ∈ Subgroup.map
        ({ toFun := evenSignedPerm4ToSO4
           map_one' := Subtype.ext SignedPerm4.toMatrix_one
           map_mul' := fun a b ↦ Subtype.ext (SignedPerm4.toMatrix_mul a.1 b.1) } :
          evenSignedPerm4Subgroup →* Matrix.specialOrthogonalGroup (Fin 4) ℝ) ⊤ := by
      rw [htop]
      trivial
    rcases Subgroup.mem_map.mp hmem with ⟨g, _, hg⟩
    exact hnot_mem g hg
  · have hv : rot345SO4.1.mulVec ![1, 0, 0, 0] = ![3 / 5, 4 / 5, 0, 0] := by
      ext i
      fin_cases i <;>
        simp [rot345SO4, rot01SO4, rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hv]
    unfold spin4Harmonic4D normSq4
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num


/-! ## Section 4. Blueprint-K56 Zero-Free Schwartz Space `°S(ℝ^{4n})` & Hahn–Banach Tempered Extension
    (pasted-blueprint label K56, distinct from `ClaySpec §67.3 K56` scalar Borchers field operators) -/

/-- The coincident diagonal set `Δ_n = (OffDiag4D n)ᶜ ⊂ (ℝ⁴)^n` where two or more points coincide. -/
def CoincidentDiag4D (n : ℕ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∃ i j : Fin n, i ≠ j ∧ x i = x j}

/-- Osterwalder–Schrader zero-free Schwartz predicate: `F ∈ 𝓢((ℝ⁴)^n, ℂ)` vanishes together with
    ALL Fréchet derivatives of all orders on the coincident diagonal `CoincidentDiag4D n`. -/
def IsZeroFreeSchwartz (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) : Prop :=
  ∀ (k : ℕ) (x : SpacetimeN n), x ∈ CoincidentDiag4D n → iteratedFDeriv ℝ k F x = 0

/-- **Blueprint-K56 Zero-Free Schwartz Submodule `°S(ℝ^{4n})` (`ZeroFreeSchwartzSubmodule n`):**
    The `ℂ`-submodule of `SchwartzMap (SpacetimeN n) ℂ` consisting of Schwartz functions vanishing
    to all orders on the coincident diagonal `CoincidentDiag4D n`. -/
def ZeroFreeSchwartzSubmodule (n : ℕ) : Submodule ℂ (SchwartzMap (SpacetimeN n) ℂ) where
  carrier := {F | IsZeroFreeSchwartz n F}
  zero_mem' := fun k x _ ↦ by
    change iteratedFDeriv ℝ k (fun _ : SpacetimeN n ↦ (0 : ℂ)) x = 0
    cases k with
    | zero =>
      ext v
      simp
    | succ m =>
      exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : ℂ)) x
  add_mem' := fun {F G} hF hG k x hx ↦ by
    change iteratedFDeriv ℝ k ((F : SpacetimeN n → ℂ) + (G : SpacetimeN n → ℂ)) x = 0
    rw [iteratedFDeriv_add_apply (F.smooth k).contDiffAt (G.smooth k).contDiffAt,
      hF k x hx, hG k x hx, add_zero]
  smul_mem' := fun c {F} hF k x hx ↦ by
    change iteratedFDeriv ℝ k (c • (F : SpacetimeN n → ℂ)) x = 0
    rw [iteratedFDeriv_const_smul_apply (F.smooth k).contDiffAt, hF k x hx, smul_zero]

/-- **Every Compactly Supported Off-Diagonal Test Function Belongs to `°S(ℝ^{4n})`
    (`offDiagSchwartzSubmodule_le_zeroFreeSchwartzSubmodule`):**
    `OffDiagSchwartzSubmodule n ≤ ZeroFreeSchwartzSubmodule n` for every `n : ℕ`. -/
theorem offDiagSchwartzSubmodule_le_zeroFreeSchwartzSubmodule (n : ℕ) :
    OffDiagSchwartzSubmodule n ≤ ZeroFreeSchwartzSubmodule n := by
  intro F hF k x hx
  rcases hF with ⟨δ, R, hδ, _, hsep⟩
  rcases hx with ⟨i, j, hij, hxij⟩
  -- Open neighborhood of `x` where `euclidNormSq4 (y i - y j) < δ^2`, on which `F` vanishes identically
  let U : Set (SpacetimeN n) := {y : SpacetimeN n | euclidNormSq4 (y i - y j) < δ ^ 2}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun y : SpacetimeN n ↦ euclidNormSq4 (y i - y j)) := by
      unfold euclidNormSq4
      exact continuous_finsetSum _ fun μ _ ↦
        (((continuous_apply μ).comp (continuous_apply i)).sub
          ((continuous_apply μ).comp (continuous_apply j))).pow 2
    exact isOpen_lt hcont continuous_const
  have hxU : x ∈ U := by
    change euclidNormSq4 (x i - x j) < δ ^ 2
    rw [hxij, sub_self, euclidNormSq4_zero]
    exact sq_pos_of_pos hδ
  have hzero_on : ∀ y ∈ U, F y = 0 := by
    intro y hy
    by_contra hne
    have hge := (hsep y hne).2 i j hij
    exact not_lt.mpr hge hy
  have hev : (F : SpacetimeN n → ℂ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hxU) hzero_on
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds]
  cases k with
  | zero =>
    ext v
    simp
  | succ m =>
    exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : ℂ)) x

/-- **`°S(ℝ^{4n})` Is Closed in the Schwartz Fréchet Topology (`zeroFreeSchwartzSubmodule_isClosed`):**
    Each evaluation `F ↦ iteratedFDeriv ℝ k F x` is continuous (dominated by `seminorm ℂ 0 k`), so
    the intersection `ZeroFreeSchwartzSubmodule n` is topologically closed in `𝓢((ℝ⁴)^n, ℂ)`. -/
theorem zeroFreeSchwartzSubmodule_isClosed (n : ℕ) :
    IsClosed (ZeroFreeSchwartzSubmodule n : Set (SchwartzMap (SpacetimeN n) ℂ)) := by
  have heq : (ZeroFreeSchwartzSubmodule n : Set (SchwartzMap (SpacetimeN n) ℂ)) =
      ⋂ (k : ℕ) (x : {x : SpacetimeN n // x ∈ CoincidentDiag4D n}),
        {F : SchwartzMap (SpacetimeN n) ℂ | iteratedFDeriv ℝ k F x.1 = 0} := by
    ext F
    simp [ZeroFreeSchwartzSubmodule, IsZeroFreeSchwartz]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun x ↦ ?_
  let evalLM : SchwartzMap (SpacetimeN n) ℂ →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ SpacetimeN n) ℂ :=
    { toFun := fun F ↦ iteratedFDeriv ℝ k F x.1
      map_add' := fun F G ↦ iteratedFDeriv_add_apply (F.smooth k).contDiffAt (G.smooth k).contDiffAt
      map_smul' := fun c F ↦ by
        change iteratedFDeriv ℝ k (c • (F : SpacetimeN n → ℂ)) x.1 = c • iteratedFDeriv ℝ k F x.1
        exact iteratedFDeriv_const_smul_apply (F.smooth k).contDiffAt }
  have hcont : Continuous evalLM := by
    refine WithSeminorms.continuous_normedSpace_rng
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ SpacetimeN n) ℂ)
      (schwartz_withSeminorms ℝ (SpacetimeN n) ℂ) evalLM ⟨{(0, k)}, 1, fun F ↦ ?_⟩
    simpa [evalLM, schwartzSeminormFamily] using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ F k x.1
  exact isClosed_eq hcont continuous_const

/-- Polynormable-space property on `SchwartzMap E ℂ` over `ℂ`, directly from Mathlib's
    `schwartz_withSeminorms ℂ E ℂ`. -/
theorem schwartzPolynormableSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PolynormableSpace ℂ (SchwartzMap E ℂ) :=
  (schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace

/-- **Blueprint-K56 Seminorm-Controlled Hahn–Banach Extension on `°S(ℝ^{4n})` into Mathlib's
    `TemperedDistribution (SpacetimeN n) ℂ` (`zeroFreeSchwartz_hahnBanach_tempered_extension`):**
    Any `ℂ`-linear functional `S : ZeroFreeSchwartzSubmodule n →ₗ[ℂ] ℂ` bounded by a finite
    supremum of Schwartz seminorms `‖S F‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ _ ℂ)) F.1` (`C ≥ 0`)
    extends to a global Mathlib **`TemperedDistribution (SpacetimeN n) ℂ`** `T` that:
    1. Agrees identically with `S` on all of `°S(ℝ^{4n})` (`∀ F : ZeroFreeSchwartzSubmodule n, T F.1 = S F`);
    2. Preserves the EXACT seminorm bound globally on all of `𝓢((ℝ⁴)^n, ℂ)`! -/
theorem zeroFreeSchwartz_hahnBanach_tempered_extension (n : ℕ)
    (S : ZeroFreeSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (s : Finset (ℕ × ℕ)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ F : ZeroFreeSchwartzSubmodule n,
      ‖S F‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) F.1) :
    ∃ T : TemperedDistribution (SpacetimeN n) ℂ,
      (∀ F : ZeroFreeSchwartzSubmodule n, T F.1 = S F) ∧
      (∀ F : SchwartzMap (SpacetimeN n) ℂ,
        ‖T F‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) F) := by
  letI : PolynormableSpace ℂ (SchwartzMap (SpacetimeN n) ℂ) :=
    schwartzPolynormableSpace (SpacetimeN n)
  let cNN : ℝ≥0 := ⟨C, hC⟩
  let p : Seminorm ℂ (SchwartzMap (SpacetimeN n) ℂ) :=
    cNN • s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)
  have hp_cont : Continuous p :=
    (Seminorm.continuous_finsetSup fun i _ ↦
      (schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).continuous_seminorm i).const_smul cNN
  have hp_eq : ∀ G : SchwartzMap (SpacetimeN n) ℂ,
      p G = C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) G := fun G ↦ by
    change cNN • (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) G) = _
    rw [NNReal.smul_def, smul_eq_mul]
    rfl
  have hdom : ∀ F : ZeroFreeSchwartzSubmodule n, ‖S F‖ ≤ p F.1 := fun F ↦ by
    rw [hp_eq]
    exact hbdd F
  obtain ⟨g, hge, hgle⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm (ZeroFreeSchwartzSubmodule n) S hp_cont hdom
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ g, fun F ↦ hge F, fun F ↦ ?_⟩
  rw [← hp_eq]
  exact hgle F

/-- **Blueprint-K56 Continuous Hahn–Banach Extension on `°S(ℝ^{4n})` (`zeroFreeSchwartz_continuous_extension_exists`):**
    Every continuous `ℂ`-linear functional `S : ZeroFreeSchwartzSubmodule n →L[ℂ] ℂ` extends to a
    global `TemperedDistribution (SpacetimeN n) ℂ`. -/
theorem zeroFreeSchwartz_continuous_extension_exists (n : ℕ)
    (S : StrongDual ℂ (ZeroFreeSchwartzSubmodule n)) :
    ∃ T : TemperedDistribution (SpacetimeN n) ℂ,
      ∀ F : ZeroFreeSchwartzSubmodule n, T F.1 = S F := by
  letI : PolynormableSpace ℂ (SchwartzMap (SpacetimeN n) ℂ) :=
    schwartzPolynormableSpace (SpacetimeN n)
  obtain ⟨g, hg⟩ := StrongDual.exists_extension (ZeroFreeSchwartzSubmodule n) S
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ g, hg⟩

/-- **Blueprint-K56 Seminorm-Controlled Hahn–Banach Extension Directly From `OffDiagSchwartzSubmodule n`
    (`offDiagSchwartz_hahnBanach_tempered_extension`):**
    Every seminorm-dominated off-diagonal Schwinger functional `S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ`
    extends to a global `TemperedDistribution (SpacetimeN n) ℂ` preserving its exact seminorm bound! -/
theorem offDiagSchwartz_hahnBanach_tempered_extension (n : ℕ)
    (S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (s : Finset (ℕ × ℕ)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ F : OffDiagSchwartzSubmodule n,
      ‖S F‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) F.1) :
    ∃ T : TemperedDistribution (SpacetimeN n) ℂ,
      (∀ F : OffDiagSchwartzSubmodule n, T F.1 = S F) ∧
      (∀ F : SchwartzMap (SpacetimeN n) ℂ,
        ‖T F‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) F) := by
  letI : PolynormableSpace ℂ (SchwartzMap (SpacetimeN n) ℂ) :=
    schwartzPolynormableSpace (SpacetimeN n)
  let cNN : ℝ≥0 := ⟨C, hC⟩
  let p : Seminorm ℂ (SchwartzMap (SpacetimeN n) ℂ) :=
    cNN • s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)
  have hp_cont : Continuous p :=
    (Seminorm.continuous_finsetSup fun i _ ↦
      (schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).continuous_seminorm i).const_smul cNN
  have hp_eq : ∀ G : SchwartzMap (SpacetimeN n) ℂ,
      p G = C * (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) G := fun G ↦ by
    change cNN • (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) G) = _
    rw [NNReal.smul_def, smul_eq_mul]
    rfl
  have hdom : ∀ F : OffDiagSchwartzSubmodule n, ‖S F‖ ≤ p F.1 := fun F ↦ by
    rw [hp_eq]
    exact hbdd F
  obtain ⟨g, hge, hgle⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm (OffDiagSchwartzSubmodule n) S hp_cont hdom
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ g, fun F ↦ hge F, fun F ↦ ?_⟩
  rw [← hp_eq]
  exact hgle F

/-- Origin Dirac evaluation `δ₀ : 𝓢'((ℝ⁴)^n, ℂ)` (`F ↦ F 0`). -/
def originDiracTempered (n : ℕ) : TemperedDistribution (SpacetimeN n) ℂ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    { toFun := fun F : SchwartzMap (SpacetimeN n) ℂ ↦ F 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        refine WithSeminorms.continuous_normedSpace_rng ℂ
          (schwartz_withSeminorms ℂ (SpacetimeN n) ℂ)
          ({ toFun := fun F : SchwartzMap (SpacetimeN n) ℂ ↦ F 0
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : SchwartzMap (SpacetimeN n) ℂ →ₗ[ℂ] ℂ)
          ⟨{(0, 0)}, 1, fun F ↦ ?_⟩
        simpa [schwartzSeminormFamily] using SchwartzMap.norm_le_seminorm ℂ F 0 }

/-- Explicit nonzero Schwartz test function on `(ℝ⁴)^n` taking value `1` at the origin `0`
    (product of `cubeBump4D 1` centered at `0`). -/
def originUnitBumpN (n : ℕ) : SchwartzMap (SpacetimeN n) ℂ :=
  schwartzProdOfCpt n 2 (fun _ ↦ cubeBump4D 1 one_pos 0) (by norm_num) fun _ v hv ↦ by
    have hlt := cubeBump4DRaw_coord_lt_of_ne_zero (r := 1) one_pos (c := 0) (v := v) hv
    have hsq : euclidNormSq4 v ≤ 4 := by
      unfold euclidNormSq4
      rw [Fin.sum_univ_four]
      have h0 : (v 0) ^ 2 < 1 := by
        have h := hlt 0
        rw [Pi.zero_apply, sub_zero] at h
        nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
      have h1 : (v 1) ^ 2 < 1 := by
        have h := hlt 1
        rw [Pi.zero_apply, sub_zero] at h
        nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
      have h2 : (v 2) ^ 2 < 1 := by
        have h := hlt 2
        rw [Pi.zero_apply, sub_zero] at h
        nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
      have h3 : (v 3) ^ 2 < 1 := by
        have h := hlt 3
        rw [Pi.zero_apply, sub_zero] at h
        nlinarith [sq_abs (v 3), abs_nonneg (v 3)]
      linarith
    linarith

lemma originUnitBumpN_zero (n : ℕ) : originUnitBumpN n 0 = 1 := by
  unfold originUnitBumpN
  rw [schwartzProdOfCpt_apply]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  change cubeBump4DRaw 1 one_pos 0 0 = 1
  unfold cubeBump4DRaw
  simp [bump1DRad, ContDiffBump.one_of_mem_closedBall]

/-- **Two-Sided Control (`zeroFreeSchwartz_extension_nonunique_dirac_diagonal`):**
    For every `n ≥ 2`:
    1. `ZeroFreeSchwartzSubmodule n ≠ ⊤` (`originUnitBumpN n ∉ °S(ℝ^{4n})`);
    2. `originDiracTempered n` is a NON-ZERO `TemperedDistribution (SpacetimeN n) ℂ` that vanishes
       identically on `ZeroFreeSchwartzSubmodule n`;
    3. Consequently, bare Hahn–Banach tempered extension from `°S(ℝ^{4n})` is strictly NON-UNIQUE
       (both `0` and `originDiracTempered n` extend the zero functional on `°S(ℝ^{4n})`!) —
       precisely witnessing Osterwalder–Schrader contact-term ambiguity on the coincident diagonal. -/
theorem zeroFreeSchwartz_extension_nonunique_dirac_diagonal {n : ℕ} (hn : 2 ≤ n) :
    ZeroFreeSchwartzSubmodule n ≠ ⊤ ∧
    originDiracTempered n ≠ 0 ∧
    (∀ F : ZeroFreeSchwartzSubmodule n, originDiracTempered n F.1 = 0) ∧
    (∃ T₁ T₂ : TemperedDistribution (SpacetimeN n) ℂ,
      T₁ ≠ T₂ ∧ ∀ F : ZeroFreeSchwartzSubmodule n, T₁ F.1 = T₂ F.1) := by
  have h0_diag : (0 : SpacetimeN n) ∈ CoincidentDiag4D n := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  have hvanish : ∀ F : ZeroFreeSchwartzSubmodule n, originDiracTempered n F.1 = 0 := by
    intro F
    change F.1 0 = 0
    have h0 := F.2 0 0 h0_diag
    have happ := congrArg (fun m ↦ m Fin.elim0) h0
    simpa [iteratedFDeriv_zero_apply] using happ
  have hne0 : originDiracTempered n ≠ 0 := by
    intro hzero
    have hval := congrArg (fun T : TemperedDistribution (SpacetimeN n) ℂ ↦ T (originUnitBumpN n)) hzero
    change originUnitBumpN n 0 = 0 at hval
    rw [originUnitBumpN_zero] at hval
    exact one_ne_zero hval
  refine ⟨fun htop ↦ ?_, hne0, hvanish, 0, originDiracTempered n, hne0.symm, fun F ↦ ?_⟩
  · have hmem : originUnitBumpN n ∈ ZeroFreeSchwartzSubmodule n := by rw [htop]; trivial
    have h1 := hvanish ⟨originUnitBumpN n, hmem⟩
    change originUnitBumpN n 0 = 0 at h1
    rw [originUnitBumpN_zero] at h1
    exact one_ne_zero h1
  · simp [hvanish F]


/-! ## Section 5. Law-51 Clean Typing of Open Step I.3 Wilson Lattice Input & Conditional Synthesis -/

/-- **Law-51 Clean Typing of Open Step I.3 Wilson Lattice Continuum-Limit Input
    (`StepI3ContinuumInput4D`):**
    Packages the open non-perturbative 4D Yang–Mills Wilson lattice continuum-limit inputs directly
    against `latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)`
    (summable spacings, positive even box sizes, exponential IR summability forcing physical volume
    `N_lat m * a_lat m → ∞`, local continuous cell-reflection- and 24-axis-permutation-covariant
    observables `φ_lat`, uniform off-diagonal shell `L¹` bounds, Symanzik UV + uniform-`Δ₀` IR
    Cauchy increment bounds, asymptotic `R_{3,4,5}` rotational defect decay, and uniform positive
    `ursellCumulant4` lower bound). Zero unused fields; zero unproved lattice inputs claimed. -/
structure StepI3ContinuumInput4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  N_lat : ℕ → ℕ
  hN_pos : ∀ m : ℕ, 0 < N_lat m
  hN_even : ∀ m : ℕ, Even (N_lat m)
  a_lat : ℕ → ℝ
  β_lat : ℕ → ℝ
  hβ_top : Tendsto β_lat atTop atTop
  ha_pos : ∀ m : ℕ, 0 < a_lat m
  ha_sum : Summable a_lat
  q_log : ℕ
  Δ₀ : ℝ
  hΔ₀_pos : 0 < Δ₀
  hIR_sum : Summable (fun m : ℕ ↦ Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m)))
  φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ
  r_loc : ℕ → ℕ
  hr_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0)
  hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (U V : Link4D (cube4 (N_lat m)) → G),
    (∀ e : Link4D (cube4 (N_lat m)),
      SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
    φ_lat m x U = φ_lat m x V
  hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x)
  hφ_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
    (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U
  hφ_cell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U)
  hφ_perm : ∀ (m : ℕ) (σ : Equiv.Perm (Fin 4))
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m (actSite (SignedPerm4.ofPerm σ)
      (by haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
          exact isoCompat (N_lat m) (SignedPerm4.ofPerm σ)) x)
      (actConfIso G (SignedPerm4.ofPerm σ) U) = φ_lat m x U
  ρ_lat : ℕ → ℝ
  hρ_top : Tendsto ρ_lat atTop atTop
  C₀ : ℝ
  hC₀ : 1 ≤ C₀
  hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
    ∀ᶠ m : ℕ in atTop,
      haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      ∀ x ∈ Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ,
        x ∈ Aperanton.OffDiagOSDatum.ballN n (ρ_lat m) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))
  C_UV : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ
  C_IR : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ
  hC_UV_nn : ∀ n F, 0 ≤ C_UV n F
  hC_IR_nn : ∀ n F, 0 ≤ C_IR n F
  hstep : ∀ (m n : ℕ) (F : OffDiagSchwartzSubmodule n),
    haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    haveI : NeZero (N_lat (m + 1)) := ⟨(hN_pos (m + 1)).ne'⟩
    ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat (m + 1)) (cube4 (N_lat (m + 1))) (a_lat (m + 1))
        (φ_lat (m + 1)) n F.1 -
      latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (φ_lat m) n F.1‖ ≤
      C_UV n F * symanzikUVWeight q_log (a_lat m) +
        C_IR n F * Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m))
  hrot345_decay : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Tendsto (fun m : ℕ ↦
      haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n
          (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
      atTop (𝓝 0)
  T_quad : SeparatedTestQuadruple4D
  δ₄ : ℝ
  hδ₄_pos : 0 < δ₄
  hUrsell4_lb : ∀ᶠ m in atTop,
    haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    δ₄ ≤ ‖ursellCumulant4
      (fun n ↦ (latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (a_lat m) (φ_lat m) n).toLinearMap.comp (OffDiagSchwartzSubmodule n).subtype) T_quad‖

/-- **Conditional Step I.3 Synthesis (`stepI3ContinuumInput_gives_unique_o4_gapped_limit`):**
    Any `StepI3ContinuumInput4D G L` unconditionally yields a **UNIQUE** full-sequence continuum
    Schwinger limit `S_cont` (with NO subsequence extraction!) of the real 4D Wilson lattice
    Schwinger functionals `latticeSchwinger L.carrier.wilsonPlaq ...`, simultaneously deriving:
    1. Full-sequence convergence at every order `n` and test function `F ∈ OffDiagSchwartzSubmodule n`;
    2. Complete **`OffDiagLimitLaws I.C₀ S_cont`** (`zero`, `tempered`, `l1`, `shift`, `perm`,
       `rp2`, and ALL-ORDER time-ordered OS reflection positivity `pos`, via
       `OffDiagOSDatum.exists_subseq_offDiag_laws_ball` collapsed to the full sequence by uniqueness);
    3. **Full continuous `O(4)` AND `SO(4)` rotational invariance**
       `∀ n Q F, S_cont n (offDiagO4N n Q F) = S_cont n F`
       (welded directly through `ContinuumO4Restoration4D.continuum_o4_of_lattice_perm_and_asymptotic_rot01`);
    4. **Non-Gaussianity** `ursellCumulant4 S_cont I.T_quad ≠ 0`!
    This output feeds directly into `OffDiagLimitLaws.euclideanFields`, `OffDiagLimitLaws.osHyp`,
    and Blueprint Module 6 (`Aperanton.OSReconstructionAndJost4D`). -/
theorem stepI3ContinuumInput_gives_unique_o4_gapped_limit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (I : StepI3ContinuumInput4D G L) :
    ∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ n F, Tendsto (fun m : ℕ ↦
        haveI : NeZero (I.N_lat m) := ⟨(I.hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) (cube4 (I.N_lat m))
          (I.a_lat m) (I.φ_lat m) n F.1) atTop (𝓝 (S_cont n F))) ∧
      Aperanton.OffDiagOSDatum.OffDiagLimitLaws I.C₀ S_cont ∧
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S_cont n (offDiagO4N n Q F) = S_cont n F) ∧
      (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S_cont n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S_cont n F) ∧
      ursellCumulant4 S_cont I.T_quad ≠ 0 := by
  haveI : ∀ m : ℕ, NeZero (I.N_lat m) := fun m ↦ ⟨(I.hN_pos m).ne'⟩
  let S_lat : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun m n ↦
    (latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) (cube4 (I.N_lat m))
      (I.a_lat m) (I.φ_lat m) n).toLinearMap.comp (OffDiagSchwartzSubmodule n).subtype
  obtain ⟨S_cont, ⟨hconv, _, _, _, _, _, _, _, hurs⟩, _⟩ :=
    symanzik_ir_unique_continuum_limit S_lat I.a_lat
      (fun m ↦ (I.N_lat m : ℝ) * I.a_lat m) I.q_log I.hΔ₀_pos I.ha_pos I.ha_sum I.hIR_sum
      I.C_UV I.C_IR I.hC_UV_nn I.hC_IR_nn I.hstep
  have ha_zero : Tendsto I.a_lat atTop (𝓝 0) := I.ha_sum.tendsto_atTop_zero
  have hIR_atTop : Tendsto (fun m : ℕ ↦ (I.N_lat m : ℝ) * I.a_lat m) atTop atTop := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-I.Δ₀ * ((I.N_lat m : ℝ) * I.a_lat m)))
        atTop (𝓝 0) := I.hIR_sum.tendsto_atTop_zero
    rw [Filter.tendsto_atTop]
    intro M
    have hpos : 0 < Real.exp (-I.Δ₀ * M) := Real.exp_pos _
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hexp0 (Real.exp (-I.Δ₀ * M)) hpos
    filter_upwards [Filter.eventually_ge_atTop N₀] with m hm
    have hdist := hN₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hdist
    have hlt : -I.Δ₀ * ((I.N_lat m : ℝ) * I.a_lat m) < -I.Δ₀ * M :=
      Real.exp_lt_exp.mp hdist
    nlinarith [I.hΔ₀_pos]
  obtain ⟨ν, hν, S_sub, hconv_sub, hlaws_sub⟩ :=
    Aperanton.OffDiagOSDatum.exists_subseq_offDiag_laws_ball I.N_lat I.hN_even I.a_lat I.ha_pos
      ha_zero hIR_atTop I.β_lat L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv I.φ_lat I.r_loc I.hr_zero I.hφ_local I.hφ_cont I.hφ_cov I.hφ_cell
      I.ρ_lat I.hρ_top I.C₀ I.hC₀ I.hoffB
  have hEq_sub : S_sub = S_cont := by
    funext n
    ext F
    exact tendsto_nhds_unique (hconv_sub n F) ((hconv n F).comp hν.tendsto_atTop)
  have hlaws : Aperanton.OffDiagOSDatum.OffDiagLimitLaws I.C₀ S_cont := hEq_sub ▸ hlaws_sub
  have hL1_cont : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 →
        x ∈ Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) →
      ‖S_cont n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
    intro n δ hδ
    have hC0 : 0 ≤ I.C₀ := zero_le_one.trans I.hC₀
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    exact ⟨I.C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))), by positivity,
      fun F hsupp ↦ hlaws.l1 n hδ F hsupp⟩
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S_cont n (offDiagO4N n Q F) = S_cont n F :=
    continuum_o4_of_lattice_perm_and_asymptotic_rot01 I.N_lat I.a_lat I.β_lat
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv I.φ_lat I.hφ_perm id S_cont
      hconv hL1_cont I.hrot345_decay
  refine ⟨S_cont, ⟨hconv, hlaws, ho4, fun n Q F ↦ ho4 n ⟨Q.1, Q.2.1⟩ F,
    (hurs I.T_quad I.hδ₄_pos I.hUrsell4_lb).2⟩, fun S' hS' ↦ ?_⟩
  funext n
  ext F
  exact tendsto_nhds_unique (hS'.1 n F) (hconv n F)

/-- **Two-Sided Non-Vacuity Control on `StepI3ContinuumInput4D` (`const_field_not_StepI3ContinuumInput4D`):**
    Because `StepI3ContinuumInput4D G L` binds every rung directly to the Wilson lattice Schwinger
    functional `latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)`
    with weak-coupling schedule `β_lat → ∞` and uniform non-Gaussianity `0 < δ₄ ≤ ‖ursellCumulant4‖`,
    no configuration-independent (constant) lattice field `φ_lat m x U = c m` can EVER satisfy
    `StepI3ContinuumInput4D G L` (its 4-point Ursell cumulant vanishes identically at every rung!).
    Likewise, decoupled non-lattice toy models (such as a 1-bit fair-sign sequence) do not inhabit
    `StepI3ContinuumInput4D G L` because no abstract `S_lat` slot exists. -/
theorem const_field_not_StepI3ContinuumInput4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (I : StepI3ContinuumInput4D G L) :
    ¬ (∀ᶠ m : ℕ in atTop, ∃ c : ℝ,
      ∀ (x : Site4D (cube4 (I.N_lat m))) (U : Link4D (cube4 (I.N_lat m)) → G),
        I.φ_lat m x U = c) := by
  intro hconst
  have hboth := I.hUrsell4_lb.and hconst
  obtain ⟨m, hlb, c, hc⟩ := hboth.exists
  haveI : NeZero (I.N_lat m) := ⟨(I.hN_pos m).ne'⟩
  let N := cube4 (I.N_lat m)
  let M : Fin 4 → ℂ := fun r ↦ (c : ℂ) * ∑ x : Site4D N,
    cellCoeff N (I.a_lat m) (I.T_quad.f r) x
  let S_m : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun n ↦
    (latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) N
      (I.a_lat m) (I.φ_lat m) n).toLinearMap.comp (OffDiagSchwartzSubmodule n).subtype
  have hprod : ∀ {k : ℕ} (emb : Fin k ↪ Fin 4),
      S_m k (I.T_quad.subProd emb) = ∏ i : Fin k, M (emb i) := by
    intro k emb
    change latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) N (I.a_lat m) (I.φ_lat m) k
        (schwartzProdOfCpt k I.T_quad.R (fun i ↦ I.T_quad.f (emb i)) I.T_quad.hR
          (fun i v hv ↦ I.T_quad.hf_bdd (emb i) v hv)) = _
    rw [Aperanton.ClaySpecSmearedField4D.latticeSchwinger_prod]
    have hconst_exp : ∀ σ : Fin k → Site4D N,
        ymExpect4D G L.carrier.wilsonPlaq (I.β_lat m) N (fun U ↦ ∏ i : Fin k, I.φ_lat m (σ i) U) =
          c ^ k := fun σ ↦ by
      have hf : (fun U : Link4D N → G ↦ ∏ i : Fin k, I.φ_lat m (σ i) U) = fun _ ↦ c ^ k := by
        funext U
        simp [hc]
      rw [hf]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq
        (I.β_lat m) N (c ^ k)
    simp_rw [hconst_exp]
    rw [← Finset.sum_mul, ← Fintype.prod_sum]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hu0 : ursellCumulant4 S_m I.T_quad = 0 := by
    unfold ursellCumulant4
    simp_rw [hprod]
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_four,
      mul_assoc]
    change ursellPoly4 (M 0) (M 1) (M 2) (M 3)
      (M 0 * M 1) (M 0 * M 2) (M 0 * M 3) (M 1 * M 2) (M 1 * M 3) (M 2 * M 3)
      (M 0 * (M 1 * M 2)) (M 0 * (M 1 * M 3)) (M 0 * (M 2 * M 3)) (M 1 * (M 2 * M 3))
      (M 0 * (M 1 * (M 2 * M 3))) = 0
    unfold ursellPoly4
    ring
  change I.δ₄ ≤ ‖ursellCumulant4 S_m I.T_quad‖ at hlb
  rw [hu0, norm_zero] at hlb
  linarith [I.hδ₄_pos]

end

end Aperanton.UniqueCauchyLimitAndFlow4D

#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.gradientFlowSemigroup_norm_antitone
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.flowHeatKernel_semigroup_and_uv_bound
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.flowVar_finite_of_temperate_uv_growth
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.flowVar_antitone_and_hasDerivAt_neg_two_energy
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.bounded_seq_with_summable_increments_has_unique_limit
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.bare_t0_uv_divergence_vs_flow_regularization
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.symanzik_a_sq_log_pow_le
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.summable_symanzik_a_sq_log_pow
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.summable_symanzik_of_geometric_spacing
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.symanzik_ir_unique_continuum_limit
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.symanzik_cauchy_preserves_spectral_gap_ge_delta0
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.subsequential_nonunique_alternating_control
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.centralInversion4_mem_specialOrthogonalGroup
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.ymExpect4D_eq_zero_of_odd_actConf
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.ymExpect4D_sum_eq_zero_of_odd_covariant
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.chebyshev_three_fifths_and_irrational_arccos
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.irrational_arccos_three_fifths_div_pi
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.card_evenSignedPerm4
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.so4_six_generators_commutator_closure_and_even_conjugation
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.dense_subgroup_SO4_of_signedPermEven_and_rot345
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.even_hyperoctahedral_not_dense_SO4
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.offDiagSchwartzSubmodule_le_zeroFreeSchwartzSubmodule
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.zeroFreeSchwartzSubmodule_isClosed
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.schwartzPolynormableSpace
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.zeroFreeSchwartz_hahnBanach_tempered_extension
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.zeroFreeSchwartz_continuous_extension_exists
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.offDiagSchwartz_hahnBanach_tempered_extension
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.zeroFreeSchwartz_extension_nonunique_dirac_diagonal
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.stepI3ContinuumInput_gives_unique_o4_gapped_limit
#print axioms Aperanton.UniqueCauchyLimitAndFlow4D.const_field_not_StepI3ContinuumInput4D
