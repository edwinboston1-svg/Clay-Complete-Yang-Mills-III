/-
  Aperanton/OneSidedRayleighRatesUnboundedCold4D.lean -- THE ONE-SIDED WELD: (UNB) AND THE FINISH
  LINE FROM THE ONE-SIDED RELATIVE RATE OF THE LEVELS OF THE TRUNCATED GRAM SLICES AT THE LAST COLD
  COUPLINGS; ONE COMPLETED-SQUARE CERTIFICATE IN THE PLACE OF TWO (OS0 TO OS7).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DP (staked before this module, commit 0368d06530).  2026-12-05.

  What was on file.  The one-sided slope theorems (`KE2`, `TQ3`, `TR2`) are about a finite real
  matrix with every eigenvalue positive and a spectral decomposition handed in.  The theorems
  that bind the truncated defect of the Gram slice (`GSTR2`, `GSTR3`; section 9DO's RL1 to RL4)
  ask the rate from BOTH sides (`γ_dn` and `γ_up`).  This module binds the one-sided rate to the
  Gram slice, whose eigenvalues may vanish, and carries it to (UNB) and to the finish line.

    OS0 `oneSided_weighted_defect_slope_le`: the scalar inequality.  Where the excited trace at
        the time `2L` is at most `1`, every weight `q^(2L)/(1+S₂) - q^(4L)/(1+S₄)` is nonnegative
        (`(1+S₄) - u(1+S₂) ≥ (1-u)²`), so only the upper bound of the rates is used.
    OS1 `rayleigh_defect_deriv_le_of_oneSided`: for a Hermitian family, the derivative of the
        defect at the time `2L` is at most `2γ` times the defect at the time `L`.
    OS2 `GramSliceOneSidedRates`, `gramSliceOneSidedRates_of_rayleighRates`,
        `gramDefectDeriv_le_of_oneSided`: the same on the Gram slice.
    OS3 `polyAxis0Defect_interval_stretch_of_oneSided`; OS4
        `exactAxis0Defect_of_eventually_oneSided_stretch`,
        `swapDefect4D_step_of_eventually_oneSided_stretch`: the stretch and the step.
    OS5 `OneSidedStretchOn`, `OneSidedRatesAtLastColdHyp`,
        `oneSidedRatesAtLastColdHyp_of_rayleighRates`,
        `unboundedCold_of_oneSidedRates_at_lastCold`,
        `unboundedCold_iff_oneSidedRates_at_lastCold`.
    OS6 `gramSliceOneSidedRates_of_generatorForm`: ONE completed-square certificate.
    OS7 the finish line: `CFP1` with (UNB) from OS5.

  WHAT THIS IS NOT.  No rate is proved on any lattice.  The half-time budget stays in the
  hypothesis: `2γ` times the truncated defect at the time `N` over the slice `(4N)³` at most
  `S_max` on the stretch.  The direction from (UNB) of the equivalence in OS5 is by the
  hypothesis's own left side; it says the hypothesis is not stronger than (UNB), nothing more.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RayleighRatesAtLastColdUnboundedCold4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.OneSidedRayleighRatesUnboundedCold4D

noncomputable section

section Weld

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.RayleighRatesAtLastColdUnboundedCold4D

/-! ## Part 0. OS0: the scalar inequality -/

/-- **OS0 (`oneSided_weighted_defect_slope_le`).** For `0 < q i ≤ 1` on a finite set with
    `Σ q^(2L) ≤ 1`, and `δ i ≤ γ log(1 / q i)` (`γ ≥ 0`, `L ≥ 1`):
    `(4L/(1+Σq^(2L))) Σ q^(2L) δ - (4L/(1+Σq^(4L))) Σ q^(4L) δ ≤
      2γ (2 log(1+Σq^L) - log(1+Σq^(2L)))`. No lower bound of `δ` is asked. -/
theorem oneSided_weighted_defect_slope_le {I : Type*} (E : Finset I) (q δ : I → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) {L : ℕ} (hL : 1 ≤ L)
    (hq0 : ∀ i ∈ E, 0 < q i) (hq1 : ∀ i ∈ E, q i ≤ 1)
    (hS : ∑ i ∈ E, (q i) ^ (2 * L) ≤ 1)
    (hδ : ∀ i ∈ E, δ i ≤ γ * Real.log (1 / q i)) :
    (4 * (L : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (2 * L))) * ∑ i ∈ E, (q i) ^ (2 * L) * δ i -
        (4 * (L : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (4 * L))) * ∑ i ∈ E, (q i) ^ (4 * L) * δ i ≤
      2 * γ * (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ L) -
        Real.log (1 + ∑ i ∈ E, (q i) ^ (2 * L))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2L : (2 * (L : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hLpos.ne'
  have hsq : ∀ i, (q i) ^ (4 * L) = ((q i) ^ (2 * L)) ^ 2 := fun i ↦ by ring
  have hhalf : ∀ i, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i ↦ by ring
  have hu0 : ∀ i ∈ E, 0 < (q i) ^ (2 * L) := fun i hi ↦ pow_pos (hq0 i hi) _
  have hS₄sum : ∑ i ∈ E, (q i) ^ (4 * L) = ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hsq i
  rw [hS₄sum]
  set S₂ : ℝ := ∑ i ∈ E, (q i) ^ (2 * L) with hS₂
  set S₄ : ℝ := ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 with hS₄
  have hS₂nn : 0 ≤ S₂ := by
    rw [hS₂]
    exact Finset.sum_nonneg fun i hi ↦ (hu0 i hi).le
  have hS₄nn : 0 ≤ S₄ := by
    rw [hS₄]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have h1S₄ : 0 < 1 + S₄ := by linarith
  have h1ne : (1 + S₂) ≠ 0 := h1S₂.ne'
  have hS₄ge : ∀ i ∈ E, ((q i) ^ (2 * L)) ^ 2 ≤ S₄ := by
    intro i hi
    rw [hS₄]
    exact Finset.single_le_sum (f := fun j ↦ ((q j) ^ (2 * L)) ^ 2)
      (fun j _ ↦ sq_nonneg _) hi
  have hc0 : ∀ i ∈ E,
      0 ≤ (q i) ^ (2 * L) / (1 + S₂) - ((q i) ^ (2 * L)) ^ 2 / (1 + S₄) := by
    intro i hi
    have hu := hu0 i hi
    have hkey : (q i) ^ (2 * L) * (1 + S₂) ≤ 1 + S₄ := by
      nlinarith [sq_nonneg (1 - (q i) ^ (2 * L)), hS₄ge i hi,
        mul_nonneg hu.le (sub_nonneg.mpr hS)]
    rw [sub_nonneg, div_le_div_iff₀ h1S₄ h1S₂]
    nlinarith [mul_le_mul_of_nonneg_left hkey hu.le]
  have hℓ0 : ∀ i ∈ E, 0 ≤ Real.log (1 / q i) := fun i hi ↦
    Real.log_nonneg ((one_le_div (hq0 i hi)).mpr (hq1 i hi))
  have hterm : ∀ i ∈ E,
      ((q i) ^ (2 * L) / (1 + S₂) - ((q i) ^ (2 * L)) ^ 2 / (1 + S₄)) * δ i ≤
        (q i) ^ (2 * L) / (1 + S₂) * (γ * Real.log (1 / q i)) := by
    intro i hi
    refine (mul_le_mul_of_nonneg_left (hδ i hi) (hc0 i hi)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (div_nonneg (sq_nonneg _) h1S₄.le)) (mul_nonneg hγ (hℓ0 i hi))
  have hform : (4 * (L : ℝ) / (1 + S₂)) * ∑ i ∈ E, (q i) ^ (2 * L) * δ i -
      (4 * (L : ℝ) / (1 + S₄)) * ∑ i ∈ E, (q i) ^ (4 * L) * δ i =
      4 * (L : ℝ) * ∑ i ∈ E,
        ((q i) ^ (2 * L) / (1 + S₂) - ((q i) ^ (2 * L)) ^ 2 / (1 + S₄)) * δ i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsq i]
    ring
  have hsum : ∑ i ∈ E,
      ((q i) ^ (2 * L) / (1 + S₂) - ((q i) ^ (2 * L)) ^ 2 / (1 + S₄)) * δ i ≤
      γ / (1 + S₂) * ∑ i ∈ E, (q i) ^ (2 * L) * Real.log (1 / q i) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hent : ∑ i ∈ E, (q i) ^ (2 * L) * Real.log (1 / q i) =
      1 / (2 * (L : ℝ)) * ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlog : Real.log (1 / ((q i) ^ L) ^ 2) = 2 * (L : ℝ) * Real.log (1 / q i) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hlog, hhalf i]
    calc ((q i) ^ L) ^ 2 * Real.log (1 / q i)
        = (2 * (L : ℝ))⁻¹ * (2 * (L : ℝ)) * (((q i) ^ L) ^ 2 * Real.log (1 / q i)) := by
          rw [inv_mul_cancel₀ h2L, one_mul]
      _ = 1 / (2 * (L : ℝ)) * (((q i) ^ L) ^ 2 * (2 * (L : ℝ) * Real.log (1 / q i))) := by
          ring
  have hkl := (renyiHalf_weighted_log_le E (fun i ↦ (q i) ^ L)
    (fun i hi ↦ pow_pos (hq0 i hi) L)).2
  have hS_2L : ∑ i ∈ E, ((q i) ^ L) ^ 2 = S₂ := by
    rw [hS₂]
    exact Finset.sum_congr rfl fun i _ ↦ (hhalf i).symm
  rw [hS_2L] at hkl
  have he : 4 * (L : ℝ) * (1 / (2 * (L : ℝ))) = 2 := by
    rw [mul_one_div, div_eq_iff h2L]
    ring
  have h4L : 0 ≤ 4 * (L : ℝ) := mul_nonneg (by norm_num) hLpos.le
  have hcoef : 0 ≤ 2 * γ / (1 + S₂) := div_nonneg (mul_nonneg (by norm_num) hγ) h1S₂.le
  rw [hform]
  calc 4 * (L : ℝ) * ∑ i ∈ E,
        ((q i) ^ (2 * L) / (1 + S₂) - ((q i) ^ (2 * L)) ^ 2 / (1 + S₄)) * δ i
      ≤ 4 * (L : ℝ) * (γ / (1 + S₂) * ∑ i ∈ E, (q i) ^ (2 * L) * Real.log (1 / q i)) :=
        mul_le_mul_of_nonneg_left hsum h4L
    _ = 4 * (L : ℝ) * (1 / (2 * (L : ℝ))) * (γ / (1 + S₂) *
          ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2)) := by
        rw [hent]
        ring
    _ = 2 * γ / (1 + S₂) * ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2) := by
        rw [he]
        ring
    _ ≤ 2 * γ / (1 + S₂) * ((1 + S₂) *
          (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ L) - Real.log (1 + S₂))) :=
        mul_le_mul_of_nonneg_left hkl hcoef
    _ = 2 * γ * ((1 + S₂)⁻¹ * (1 + S₂)) *
          (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ L) - Real.log (1 + S₂)) := by ring
    _ = 2 * γ * (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ L) - Real.log (1 + S₂)) := by
        rw [inv_mul_cancel₀ h1ne, mul_one]

/-! ## Part 1. OS1: a Hermitian family -/

/-- **OS1 (`rayleigh_defect_deriv_le_of_oneSided`).** In the setting of `GSTR2`: if the defect at
    the time `2L` is at most `log 2` and the one-sided rate
    `μ_i/λ_i - μ_0/λ_0 ≤ γ log(λ_0/λ_i)` holds on the positive excited modes, the derivative of
    the defect at the time `2L` is at most `2γ` times the defect at the time `L`. -/
theorem rayleigh_defect_deriv_le_of_oneSided {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀)
    (htop : ∀ i : I, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    {L : ℕ} (hL : 1 ≤ L) {γ : ℝ} (hγ : 0 ≤ γ)
    (hD : tracePowDefect (T β) (2 * L) ≤ Real.log 2)
    (hdn : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀ ≤
        γ * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) :
    HasDerivAt (fun b ↦ tracePowDefect (T b) (2 * L)) (rayleighDefectDeriv hT T' i₀ L) β ∧
    rayleighDefectDeriv hT T' i₀ L ≤ 2 * γ * tracePowDefect (T β) L := by
  obtain ⟨-, -, hdef_L, hdef_2L, hhd⟩ :=
    hasDerivAt_log_trace_pow_and_vacuum_cancel hderiv hT hnn hi₀ hL
  refine ⟨hhd, ?_⟩
  have hq0 : ∀ i ∈ excitedPosModes hT i₀, 0 < hT.eigenvalues i / hT.eigenvalues i₀ :=
    fun i hi ↦ div_pos (Finset.mem_filter.mp hi).2 hi₀
  have hq1 : ∀ i ∈ excitedPosModes hT i₀, hT.eigenvalues i / hT.eigenvalues i₀ ≤ 1 :=
    fun i _ ↦ (div_le_one hi₀).mpr (htop i)
  have hS2nn : 0 ≤ excitedNormSum hT i₀ (2 * L) := by
    unfold excitedNormSum
    exact Finset.sum_nonneg fun i hi ↦ (pow_pos (hq0 i hi) _).le
  have hS4nn : 0 ≤ excitedNormSum hT i₀ (4 * L) := by
    unfold excitedNormSum
    exact Finset.sum_nonneg fun i hi ↦ (pow_pos (hq0 i hi) _).le
  have hS4le : excitedNormSum hT i₀ (4 * L) ≤ excitedNormSum hT i₀ (2 * L) := by
    unfold excitedNormSum
    exact Finset.sum_le_sum fun i hi ↦
      pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hS : excitedNormSum hT i₀ (2 * L) ≤ 1 := by
    have h1 : Real.log (1 + excitedNormSum hT i₀ (4 * L)) ≤
        Real.log (1 + excitedNormSum hT i₀ (2 * L)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [hdef_2L] at hD
    have h2 : Real.log (1 + excitedNormSum hT i₀ (2 * L)) ≤ Real.log 2 := by linarith
    have h3 := (Real.log_le_log_iff (by linarith) (by norm_num)).mp h2
    linarith
  have hδ : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀ ≤
        γ * Real.log (1 / (hT.eigenvalues i / hT.eigenvalues i₀)) := by
    intro i hi
    rw [one_div_div]
    exact hdn i hi
  have h := oneSided_weighted_defect_slope_le (excitedPosModes hT i₀)
    (fun i ↦ hT.eigenvalues i / hT.eigenvalues i₀)
    (fun i ↦ rayleighDiag hT T' i / hT.eigenvalues i -
      rayleighDiag hT T' i₀ / hT.eigenvalues i₀) hγ hL hq0 hq1 hS hδ
  rw [hdef_L]
  unfold rayleighDefectDeriv excitedNormSum
  exact h

/-! ## Part 2. OS2: the Gram slice -/

/-- **The one-sided rates of the Gram slice (`GramSliceOneSidedRates`).** The first clause of
    `GramSliceRayleighRates`: some top mode `i₀`, and on every positive excited mode the relative
    rate closes the gap no faster than `γ` times the gap. Nothing is asked of gaps that open. -/
def GramSliceOneSidedRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (γ : ℝ) : Prop :=
  ∃ i₀ : SliceMode M d K,
    gramEig G M R β K i₀ = gramTopEig G M R β K ∧
    ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          γ * Real.log (gramTopEig G M R β K / gramEig G M R β K i)

/-- The two-sided predicate gives the one-sided one. -/
theorem gramSliceOneSidedRates_of_rayleighRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) {γ_dn γ_up : ℝ} (h : GramSliceRayleighRates G M R β K γ_dn γ_up) :
    GramSliceOneSidedRates G M R β K γ_dn := by
  obtain ⟨i₀, htop, hdn, -⟩ := h
  exact ⟨i₀, htop, hdn⟩

private lemma polyPartition4D_eq_gramSlice_trace_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R hb0 m M

/-- **OS2 (`gramDefectDeriv_le_of_oneSided`).** OS1 on the Gram slice: where the truncated defect
    at the time `2L` is at most `log 2`, the one-sided rates give
    `gramDefectDeriv ≤ 2γ · polyAxis0Defect … L`, for any top mode `i₀`. -/
theorem gramDefectDeriv_le_of_oneSided (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {i₀ : SliceMode M d K} (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    {γ : ℝ} (hγ : 0 ≤ γ) (hD : polyAxis0Defect G R β K (2 * L) M ≤ Real.log 2)
    (hrates : GramSliceOneSidedRates G M R β K γ) :
    gramDefectDeriv G M R β K L i₀ ≤ 2 * γ * polyAxis0Defect G R β K L M := by
  let hdec : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (NeZero.pos L)
  have htr_eq :
      polyAxis0Defect G R β K L M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R β (K := K)) L ∧
      polyAxis0Defect G R β K (2 * L) M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R β (K := K)) (2 * L) := by
    have : NeZero (2 * (2 * L)) := ⟨by omega⟩
    have hpL := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hβ.le L
      (hdec := hdec)
    have hp2 := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hβ.le (2 * L)
      (hdec := hdec)
    have hp4 := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hβ.le (2 * (2 * L))
      (hdec := hdec)
    refine ⟨?_, ?_⟩
    · unfold polyAxis0Defect tracePowDefect
      rw [hpL, hp2, RCLike.re_to_real, RCLike.re_to_real]
    · unfold polyAxis0Defect tracePowDefect
      rw [hp2, hp4, RCLike.re_to_real, RCLike.re_to_real]
  obtain ⟨j₀, hj₀_top, hdn⟩ := hrates
  have htop_pos : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ.le M K
  have hj₀_pos : 0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues j₀ := by
    change 0 < gramEig G M R β K j₀
    rwa [hj₀_top]
  have hnn : ∀ i : SliceMode M d K,
      0 ≤ (gramSlice_isHermitian G M R β (K := K)).eigenvalues i :=
    fun i ↦ gramEig_nonneg G M R β K i
  have hj₀_max : ∀ i : SliceMode M d K,
      (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues j₀ := by
    intro i
    change gramEig G M R β K i ≤ gramEig G M R β K j₀
    rw [hj₀_top]
    exact gramEig_le_top G M R β K i
  have hentry := (hasDerivAt_gramSlice_entry G M R (K := K) hβ).2
  have heq_ij : gramDefectDeriv G M R β K L i₀ = gramDefectDeriv G M R β K L j₀ :=
    (gramSlice_hasDerivAt_polyAxis0Defect G M R hβ K L hi₀).1.unique
      (gramSlice_hasDerivAt_polyAxis0Defect G M R hβ K L hj₀_top).1
  obtain ⟨heqL, heq2L⟩ := htr_eq
  have hD' : @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
      (gramSlice G M R β (K := K)) (2 * L) ≤ Real.log 2 := by
    rw [← heq2L]
    exact hD
  have hray := (@rayleigh_defect_deriv_le_of_oneSided ℝ _ (SliceMode M d K) inferInstance hdec
    (fun b ↦ gramSlice G M R b (K := K)) (gramSliceDeriv G M R β (K := K)) β
    hentry (gramSlice_isHermitian G M R β (K := K)) hnn j₀ hj₀_pos hj₀_max L hL1 γ hγ hD'
    (fun i hi ↦ by
      change gramRayleighDiag G M R β K i / gramEig G M R β K i -
          gramRayleighDiag G M R β K j₀ / gramEig G M R β K j₀ ≤
        γ * Real.log (gramEig G M R β K j₀ / gramEig G M R β K i)
      rw [hj₀_top]
      exact hdn i hi)).2
  rw [heq_ij, heqL]
  exact hray

/-! ## Part 3. OS3, OS4: the stretch and the step -/

/-- **OS3 (`polyAxis0Defect_interval_stretch_of_oneSided`).** `GSTR3c` with the one-sided
    hypothesis: on `[β₀, β₁]` the truncated defect at the time `2L` stays at most `c₁ ≤ log 2`
    if it starts at most `c₀`, `S_max (β₁ - β₀) ≤ c₁ - c₀`, and on the sublevel the budget
    `2γ · (defect at the time L) ≤ S_max` and the one-sided rates hold. -/
theorem polyAxis0Defect_interval_stretch_of_oneSided (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ c₀ c₁ γ S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hc : c₀ ≤ c₁) (hc₁ : c₁ ≤ Real.log 2) (hγ : 0 ≤ γ) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ c₁ - c₀) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    (h0 : polyAxis0Defect G R β₀ K (2 * L) M ≤ c₀)
    (hsub : ∀ b ∈ Set.Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ →
      2 * γ * polyAxis0Defect G R b K L M ≤ S_max ∧ GramSliceOneSidedRates G M R b K γ) :
    ∀ b ∈ Set.Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ := by
  set i₀_of : ℝ → SliceMode M d K := fun b ↦
    Classical.choose (exists_gramEig_eq_top G M R b K)
  have hi₀_of : ∀ b : ℝ, gramEig G M R b K (i₀_of b) = gramTopEig G M R b K := fun b ↦
    Classical.choose_spec (exists_gramEig_eq_top G M R b K)
  refine sublevel_stretch_Icc hS hβ hc hstep
    (f := fun b ↦ polyAxis0Defect G R b K (2 * L) M)
    (f' := fun b ↦ gramDefectDeriv G M R b K L (i₀_of b))
    (fun b hb ↦ (gramSlice_hasDerivAt_polyAxis0Defect G M R
      (lt_of_lt_of_le hβ₀ hb.1) K L (hi₀_of b)).1)
    h0
    (fun b hb hfb ↦ ?_)
  have hb_pos : 0 < b := lt_of_lt_of_le hβ₀ hb.1
  obtain ⟨hbud, hr⟩ := hsub b hb hfb
  exact (gramDefectDeriv_le_of_oneSided G M R hb_pos K L (hi₀_of b) hγ
    (le_trans hfb hc₁) hr).trans hbud

/-- **OS4a (`exactAxis0Defect_of_eventually_oneSided_stretch`).** `GSTR3d` with the one-sided
    hypothesis: the limit of the truncations. -/
theorem exactAxis0Defect_of_eventually_oneSided_stretch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ c₀ c₁ γ S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hc : c₀ ≤ c₁) (hc₁ : c₁ ≤ Real.log 2) (hγ : 0 ≤ γ) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ c₁ - c₀) (L : ℕ) [NeZero L] [NeZero (2 * L)]
    (h0_ev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β₀ K (2 * L) M ≤ c₀)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * L) M ≤ c₁ →
        2 * γ * polyAxis0Defect G R b K L M ≤ S_max ∧ GramSliceOneSidedRates G M R b K γ) :
    exactAxis0Defect G R β₁ (2 * L) M ≤ c₁ := by
  have hev_end : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β₁ K (2 * L) M ≤ c₁ := by
    filter_upwards [h0_ev, hsub_ev] with K h0K hsubK
    exact polyAxis0Defect_interval_stretch_of_oneSided G M R hβ₀ hβ hc hc₁ hγ hS hstep K L
      h0K hsubK β₁ ⟨hβ, le_rfl⟩
  exact le_of_tendsto (tendsto_polyAxis0Defect G R (lt_of_lt_of_le hβ₀ hβ).le (2 * L) M)
    hev_end

/-- **OS4b (`swapDefect4D_step_of_eventually_oneSided_stretch`).** RL1 with the one-sided
    hypothesis: a box of side `2N` with defect at most `1 / 80` at `β₀`, and on `[β₀, β₁]` at
    every large truncation the budget `2γ · (truncated defect at the time N) ≤ S_max` with the
    one-sided rates, `S_max (β₁ - β₀) ≤ 1 / 1950`, give defect at most `1 / 75` at `β₁`. -/
theorem swapDefect4D_step_of_eventually_oneSided_stretch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ γ S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (hγ : 0 ≤ γ) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 1 / 1950) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ * polyAxis0Defect G R b K N (slice4 N) ≤ S_max ∧
          GramSliceOneSidedRates G (slice4 N) R b K γ) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 75 := by
  obtain ⟨hdbl₀, -, -⟩ := kernel_box_facts G R hβ₀.le N
  rw [hdbl₀] at hA₀
  have h0_ev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β₀ K (2 * N) (slice4 N) ≤ 1 / 78 :=
    (tendsto_polyAxis0Defect G R hβ₀.le (2 * N) (slice4 N)).eventually
      (Iic_mem_nhds (lt_of_le_of_lt hA₀ (by norm_num)))
  have hlog2 : (1 / 75 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num : (1 / 75 : ℝ) ≤ 0.6931471803) Real.log_two_gt_d9.le
  have hexact : exactAxis0Defect G R β₁ (2 * N) (slice4 N) ≤ 1 / 75 :=
    exactAxis0Defect_of_eventually_oneSided_stretch G (slice4 N) R hβ₀ hβ
      (by norm_num : (1 / 78 : ℝ) ≤ 1 / 75) hlog2 hγ hS
      (le_trans hstep (by norm_num)) N h0_ev hsub_ev
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R (lt_of_lt_of_le hβ₀ hβ).le N
  rwa [hdbl]

/-! ## Part 4. OS5: (UNB) from the one-sided rates at the last cold couplings -/

/-- **The hypothesis of OS4b at one side (`OneSidedStretchOn`).** At every large truncation, at
    every coupling `b` of `[β₀, β₁]` where the truncated defect at the time `2N` over the slice
    `slice4 N` is at most `1 / 75`: the budget `2γ D_K(N) ≤ S_max` and the one-sided rates.
    (Asked for every instance of `NeZero N`; at `N = 0` it asks nothing.) -/
def OneSidedStretchOn (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (N : ℕ) (β₀ β₁ γ S_max : ℝ) : Prop :=
  ∀ [NeZero N],
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ * polyAxis0Defect G R b K N (slice4 N) ≤ S_max ∧
          GramSliceOneSidedRates G (slice4 N) R b K γ

/-- **The one-sided hypothesis (`OneSidedRatesAtLastColdHyp`).** Below every ceiling `B` there
    are `γ ≥ 0`, `S_max > 0` and a step `δ > 0` with `S_max δ ≤ 1 / 1950`, the same for all
    sides, such that at infinitely many `k` either the last cold coupling of the side
    `2 ^ k (2 M)` is at least `B`, or `OneSidedStretchOn` holds for `N = 2 ^ k M` on the interval
    of length `δ` that starts at that last cold coupling. -/
def OneSidedRatesAtLastColdHyp (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) : Prop :=
  ∀ {B : ℝ}, 0 < B →
    ∃ γ S_max δ : ℝ, 0 ≤ γ ∧ 0 < S_max ∧ 0 < δ ∧ S_max * δ ≤ 1 / 1950 ∧
      ∃ᶠ k : ℕ in atTop,
        B ≤ lastColdOf G L (2 ^ k * (2 * M)) ∨
          OneSidedStretchOn G L.carrier.rep (2 ^ k * M)
            (lastColdOf G L (2 ^ k * (2 * M))) (lastColdOf G L (2 ^ k * (2 * M)) + δ)
            γ S_max

/-- The two-sided stretch hypothesis of section 9DO gives the one-sided one. -/
theorem oneSidedStretchOn_of_rayleighStretchOn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (N : ℕ) {β₀ β₁ γ_dn γ_up S_max : ℝ}
    (hγ_up : 0 ≤ γ_up) (h : RayleighStretchOn G R N β₀ β₁ γ_dn γ_up S_max) :
    OneSidedStretchOn G R N β₀ β₁ γ_dn S_max := by
  unfold RayleighStretchOn at h
  unfold OneSidedStretchOn
  intro _inst
  filter_upwards [h] with K hK b hb hD
  obtain ⟨h1, h2⟩ := hK b hb hD
  have h3 : 0 ≤ γ_up * (1 / 75) := mul_nonneg hγ_up (by norm_num)
  exact ⟨by linarith, gramSliceOneSidedRates_of_rayleighRates G (slice4 N) R b K h2⟩

/-- **OS5a (`oneSidedRatesAtLastColdHyp_of_rayleighRates`).** The hypothesis of RL2 gives the
    one-sided hypothesis: this module asks less. -/
theorem oneSidedRatesAtLastColdHyp_of_rayleighRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ)
    (h : RayleighRatesAtLastColdHyp G L M) : OneSidedRatesAtLastColdHyp G L M := by
  unfold RayleighRatesAtLastColdHyp at h
  unfold OneSidedRatesAtLastColdHyp
  intro B hB
  obtain ⟨γ_dn, γ_up, S_max, δ, hγd, hγu, hS, hδ, hSδ, hfreq⟩ := h hB
  refine ⟨γ_dn, S_max, δ, hγd, hS, hδ, hSδ, hfreq.mono fun k hk ↦ ?_⟩
  rcases hk with hk | hk
  · exact Or.inl hk
  · exact Or.inr (oneSidedStretchOn_of_rayleighStretchOn G L.carrier.rep _ hγu hk)

/-- **OS5b (`unboundedCold_of_oneSidedRates_at_lastCold`).** The one-sided rates at the last cold
    couplings give (UNB): OS4b on `[lastColdOf, lastColdOf + δ]` at the side `2 (2 ^ k M)`, then
    `FCWN1d`. -/
theorem unboundedCold_of_oneSidedRates_at_lastCold (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hrates : OneSidedRatesAtLastColdHyp G L M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  unfold OneSidedRatesAtLastColdHyp at hrates
  refine (unboundedCold_iff_frequent_compact_ceiling_step G L (Nat.mul_pos two_pos hM)).mpr
    fun {B} hB ↦ ?_
  obtain ⟨γ, S_max, δ, hγ, hS, hδ, hSδ, hfreq⟩ := hrates hB
  refine ⟨δ, hδ, hfreq.mono fun k hk ↦ ?_⟩
  rcases hk with hk | hk
  · exact Or.inl hk
  · refine Or.inr ?_
    have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    have hNN : 0 < 2 ^ k * (2 * M) :=
      Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
    have : NeZero (2 ^ k * M) := ⟨hN.ne'⟩
    have : NeZero (2 * (2 ^ k * M)) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
    have hside : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
    have hpos : 0 < lastColdOf G L (2 ^ k * (2 * M)) := lastColdOf_pos G L hNN
    have hcold : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * (2 * M)))
        (2 ^ k * (2 * M)) ≤ 1 / 80 := lastColdOf_mem G L hNN
    unfold OneSidedStretchOn at hk
    have hev := hk
    generalize lastColdOf G L (2 ^ k * (2 * M)) = β₀ at hcold hev hpos ⊢
    rw [hside] at hcold ⊢
    have hlen : S_max * (β₀ + δ - β₀) ≤ 1 / 1950 := by
      have e : β₀ + δ - β₀ = δ := by ring
      rw [e]
      exact hSδ
    exact swapDefect4D_step_of_eventually_oneSided_stretch G L.carrier.rep hpos
      (le_add_of_nonneg_right hδ.le) hγ hS hlen (2 ^ k * M) hcold hev

/-- **OS5c (`unboundedCold_iff_oneSidedRates_at_lastCold`).** The one-sided hypothesis is
    equivalent to (UNB). The direction from (UNB) is by the hypothesis's own left side (the last
    cold couplings pass every ceiling): it says the hypothesis is not stronger than (UNB). -/
theorem unboundedCold_iff_oneSidedRates_at_lastCold (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔ OneSidedRatesAtLastColdHyp G L M := by
  refine ⟨fun hunb ↦ ?_, unboundedCold_of_oneSidedRates_at_lastCold G L hM⟩
  unfold OneSidedRatesAtLastColdHyp
  intro B _
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * (2 * M))) atTop atTop := by
    have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * (2 * M) := fun k ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos hM))
    exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
      (tendsto_atTop_mono h2_ge tendsto_id)
  exact ⟨0, 1, 1 / 1950, le_rfl, one_pos, by norm_num, by norm_num,
    ((tendsto_atTop.mp htend B).mono fun k hk ↦ Or.inl hk).frequently⟩

/-! ## Part 5. OS6: one completed-square certificate gives the one-sided rates -/

open scoped Classical in
/-- **OS6 (`gramSliceOneSidedRates_of_generatorForm`).** For a top mode `i₀` of the Gram slice
    with positive eigenvalue and a matrix `W` whose diagonal is the Rayleigh diagonal of the
    slice's derivative, ONE completed-square certificate `GeneratorFormAt` of the compression of
    `W` to the levels with positive eigenvalue gives `GramSliceOneSidedRates`. -/
theorem gramSliceOneSidedRates_of_generatorForm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {γ : ℝ} (i₀ : SliceMode M d K)
    (htop : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (hpos₀ : 0 < gramEig G M R β K i₀)
    (W : Matrix (SliceMode M d K) (SliceMode M d K) ℝ)
    (hW : ∀ i, W i i = gramRayleighDiag G M R β K i)
    (hdn : GeneratorFormAt
      (W.submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ) :
    GramSliceOneSidedRates G M R β K γ := by
  refine ⟨i₀, htop, fun i hi ↦ ?_⟩
  have hmem := hi
  unfold gramExcitedPosModes excitedPosModes at hmem
  have hne : i ≠ i₀ :=
    @Finset.ne_of_mem_erase _ (Classical.decEq _) _ _ _ (Finset.mem_filter.mp hmem).1
  have hposi : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hmem).2
  have h : W i i / gramEig G M R β K i - W i₀ i₀ / gramEig G M R β K i₀ ≤
      γ * Real.log (gramEig G M R β K i₀ / gramEig G M R β K i) :=
    oneSided_of_generatorFormAt _ _ _ hdn ⟨i, hposi⟩
      (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩)
  rw [hW i, hW i₀, htop] at h
  exact h

end Weld

/-! ## Part 6. OS7: the finish line from the one-sided rates -/

section Finish

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverClusterFreeLatticeLimitCorrelatorWeld4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D

/-- **OS7.** `CFP1` with (UNB) from OS5b: for a simply connected compact simple group with a
    faithful carrier, the ONE-SIDED rates at the last cold couplings
    (`OneSidedRatesAtLastColdHyp` at some base side `M > 0`), the bundle
    `CoverFarGeometryTwoLoopLayer2AHyp` along the dyadic last-cold schedule, and the cluster-free
    form or the spectral form of the Layer-3B hypothesis at every lattice limit give the
    Clay-complete statement on the correlators. -/
theorem
    clayCompleteCorrelator_of_oneSidedRates_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        Aperanton.OneSidedRayleighRatesUnboundedCold4D.OneSidedRatesAtLastColdHyp G L M →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          PrimitiveLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
              (dyadicLastColdSchedule G L M₀) ∨
            SpectralLayer3BAtLatticeLimitHyp L
              (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
              (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_primitive_or_spectral_layer3B
      L hfaith
  refine ⟨A_G, hAG, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM hR hfg h3B ↦ ?_⟩
  exact h F_faith hℓ
    (Aperanton.OneSidedRayleighRatesUnboundedCold4D.unboundedCold_of_oneSidedRates_at_lastCold
      G L hM hR) hfg h3B

end Finish

end

end Aperanton.OneSidedRayleighRatesUnboundedCold4D
