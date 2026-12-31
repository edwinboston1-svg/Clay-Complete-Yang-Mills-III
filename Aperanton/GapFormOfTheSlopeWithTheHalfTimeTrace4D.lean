/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# The gap form of the slope with the half-time trace, and the sign of the slope from falling gaps
(`Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D`, `HTT1` to `HTT4`)

Root 690 bounds the slope of the swap defect, from a spectral form with gaps `m_i` whose rate of
fall is at most `γ` times the gap, by `2 γ Σ x_i log (1 / x_i)` with `x_i = exp (- L m_i)`. Root
696 bounds that sum through the number of levels. Here the same sum is bounded with no count of
levels: by the excited trace at half the time extent.

## What it binds

`defectSlope`, `swapDefect4D`, `excitedSpectralDefect`, `defectSlope_le_of_log_gap_beta`,
`defectSlope_eq_excited_eigenvalue_deriv` of root 690.

## What it proves

1. **`HTT1` (`sum_mul_log_inv_le_half_time`).** For positive `x_i` over a finite set:
   `Σ x_i log (1 / x_i) ≤ 2 (Σ x_i) log ((Σ √x_i) / Σ x_i)`. The number of terms does not appear.
2. **`HTT2` (`defectSlope_le_of_log_gap_beta_half_time`).** THE GAP FORM WITH NO MODE COUNT: under
   root 690's hypotheses, `slope ≤ 4 γ S log (H / S)` with `S = Σ exp (- L m_i)` the excited
   trace and `H = Σ exp (- (L / 2) m_i)` the excited trace at half the time extent.
3. **`HTT3` (`defectSlope_nonneg_of_gaps_fall`).** THE SIGN: under the same spectral form with
   the excited trace at most `1 / 2`, if no gap rises (`m_i' ≤ 0`), the slope is not negative.

4. **`HTT4` (`neg_rising_rates_le_defectSlope`).** THE LOWER BOUND THAT TOLERATES RISING LEVELS:
   under the same spectral form, `slope ≥ - 2 L Σ_i max(m_i', 0) x_i`. On the exact twin of
   `bed_gap_form` most levels rise above the critical coupling, with a share of the excited
   trace below `3e-8`: `HTT3` does not apply there and `HTT4` does.

## Its strength

`HTT1` takes no hypothesis beyond positivity. `HTT2` and `HTT3` keep the hypotheses of root 690:
the spectral form of the swap defect near the coupling over a finite family of gaps, the trace
bound, and for `HTT2` the rate `γ`; none of these is derived here. For one level `HTT1` is an
equality. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys
open Aperanton.DefectCurvatureSeamCovariance4D

noncomputable section

/-- **`HTT1` (`sum_mul_log_inv_le_half_time`).** For positive numbers over a finite set,
    `Σ x log (1 / x) ≤ 2 (Σ x) log ((Σ √x) / Σ x)`. -/
theorem sum_mul_log_inv_le_half_time {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ I, 0 < x i) (hS : 0 < ∑ i ∈ I, x i) :
    ∑ i ∈ I, x i * Real.log (1 / x i) ≤
      2 * (∑ i ∈ I, x i) * Real.log ((∑ i ∈ I, Real.sqrt (x i)) / ∑ i ∈ I, x i) := by
  have hS0 : (∑ i ∈ I, x i) ≠ 0 := hS.ne'
  have hJ := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn (t := I)
    (w := fun i ↦ x i / ∑ j ∈ I, x j) (p := fun i ↦ (Real.sqrt (x i))⁻¹)
    (fun i hi ↦ div_nonneg (hx i hi).le hS.le)
    (by rw [← Finset.sum_div]; exact div_self hS0)
    (fun i hi ↦ Set.mem_Ioi.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (hx i hi))))
  have e1 : ∑ i ∈ I, (x i / ∑ j ∈ I, x j) • Real.log (Real.sqrt (x i))⁻¹ =
      (∑ i ∈ I, x i * Real.log (1 / x i)) / (2 * ∑ j ∈ I, x j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [smul_eq_mul, Real.log_inv, Real.log_sqrt (hx i hi).le, one_div, Real.log_inv]
    ring
  have e2 : ∑ i ∈ I, (x i / ∑ j ∈ I, x j) • (Real.sqrt (x i))⁻¹ =
      (∑ i ∈ I, Real.sqrt (x i)) / ∑ j ∈ I, x j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [smul_eq_mul, div_mul_eq_mul_div, ← div_eq_mul_inv, Real.div_sqrt]
  rw [e1, e2] at hJ
  have h2S : 0 < 2 * ∑ j ∈ I, x j := mul_pos two_pos hS
  rw [div_le_iff₀ h2S] at hJ
  linarith

/-- **`HTT2` (`defectSlope_le_of_log_gap_beta_half_time`).** THE GAP FORM WITH NO MODE COUNT:
    under root 690's hypotheses the slope is at most `4 γ S log (H / S)`, with `S` the excited
    trace and `H` the excited trace at half the time extent. -/
theorem defectSlope_le_of_log_gap_beta_half_time
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] [Nonempty ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G s b L = excitedSpectralDefect L m b)
    (hm_pos : ∀ i : ι, 0 < m i β)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 / 2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hbeta : ∀ i : ι, -m' i ≤ γ * m i β) :
    defectSlope s β L ≤
      4 * γ * (∑ i : ι, Real.exp (-(L : ℝ) * m i β)) *
        Real.log ((∑ i : ι, Real.exp (-((L : ℝ) / 2) * m i β)) /
          ∑ i : ι, Real.exp (-(L : ℝ) * m i β)) := by
  have h : defectSlope s β L ≤ 2 * γ * ∑ i : ι,
      Real.exp (-(L : ℝ) * m i β) * Real.log (1 / Real.exp (-(L : ℝ) * m i β)) :=
    defectSlope_le_of_log_gap_beta hs hβ hL hm hspec hm_pos htrace hγ hbeta
  have hS : 0 < ∑ i : ι, Real.exp (-(L : ℝ) * m i β) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hT := sum_mul_log_inv_le_half_time Finset.univ
    (fun i : ι ↦ Real.exp (-(L : ℝ) * m i β)) (fun i _ ↦ Real.exp_pos _) hS
  have hsqrt : ∀ i : ι, Real.sqrt (Real.exp (-(L : ℝ) * m i β)) =
      Real.exp (-((L : ℝ) / 2) * m i β) := fun i ↦ by
    rw [← Real.exp_half]
    congr 1
    ring
  simp only [hsqrt] at hT
  have h2 := mul_le_mul_of_nonneg_left hT (mul_nonneg two_pos.le hγ)
  linarith

/-- **`HTT3` (`defectSlope_nonneg_of_gaps_fall`).** THE SIGN: under the spectral form with the
    excited trace at most `1 / 2`, if no gap rises, the slope is not negative. -/
theorem defectSlope_nonneg_of_gaps_fall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G s b L = excitedSpectralDefect L m b)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 / 2)
    (hfall : ∀ i : ι, m' i ≤ 0) :
    0 ≤ defectSlope s β L := by
  have e : defectSlope s β L =
      ∑ i : ι, 2 * (L : ℝ) * (-m' i) * Real.exp (-(L : ℝ) * m i β) *
        (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
          Real.exp (-(L : ℝ) * m i β) /
            (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2)) :=
    defectSlope_eq_excited_eigenvalue_deriv hs hβ hL hm hspec
  rw [e]
  have hS₁ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hS₂ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  have hx0 : 0 < Real.exp (-(L : ℝ) * m i β) := Real.exp_pos _
  have hxi : Real.exp (-(L : ℝ) * m i β) ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) :=
    Finset.single_le_sum (f := fun j : ι ↦ Real.exp (-(L : ℝ) * m j β))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hxhalf : Real.exp (-(L : ℝ) * m i β) ≤ 1 / 2 := hxi.trans htrace
  have hprod : Real.exp (-(L : ℝ) * m i β) * (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤
      1 / 2 * (1 + 1 / 2) :=
    mul_le_mul hxhalf (by linarith) (by linarith) (by norm_num)
  have hw : 0 ≤ 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
      Real.exp (-(L : ℝ) * m i β) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2) := by
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h1 : 0 ≤ 2 * (L : ℝ) * (-m' i) :=
    mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg L)) (neg_nonneg.mpr (hfall i))
  exact mul_nonneg (mul_nonneg h1 hx0.le) hw


/-- **`HTT4` (`neg_rising_rates_le_defectSlope`).** THE LOWER BOUND THAT TOLERATES RISING LEVELS:
    under the spectral form with the excited trace at most `1 / 2`, the slope is at least minus
    `2 L` times the sum, over the levels, of the positive part of the gap's rate times its
    weight. Levels whose gap falls contribute nothing to the bound. -/
theorem neg_rising_rates_le_defectSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G s b L = excitedSpectralDefect L m b)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 / 2) :
    -(2 * (L : ℝ) * ∑ i : ι, max (m' i) 0 * Real.exp (-(L : ℝ) * m i β)) ≤
      defectSlope s β L := by
  have e : defectSlope s β L =
      ∑ i : ι, 2 * (L : ℝ) * (-m' i) * Real.exp (-(L : ℝ) * m i β) *
        (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
          Real.exp (-(L : ℝ) * m i β) /
            (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2)) :=
    defectSlope_eq_excited_eigenvalue_deriv hs hβ hL hm hspec
  rw [e, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hS₁ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hS₂ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have hx0 : 0 < Real.exp (-(L : ℝ) * m i β) := Real.exp_pos _
  have hxi : Real.exp (-(L : ℝ) * m i β) ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j β) :=
    Finset.single_le_sum (f := fun j : ι ↦ Real.exp (-(L : ℝ) * m j β))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hxhalf : Real.exp (-(L : ℝ) * m i β) ≤ 1 / 2 := hxi.trans htrace
  have hprod : Real.exp (-(L : ℝ) * m i β) * (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤
      1 / 2 * (1 + 1 / 2) :=
    mul_le_mul hxhalf (by linarith) (by linarith) (by norm_num)
  have hw0 : 0 ≤ 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
      Real.exp (-(L : ℝ) * m i β) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2) := by
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hw1 : 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
      Real.exp (-(L : ℝ) * m i β) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2) ≤ 1 := by
    have h1 : 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h2 : 0 ≤ Real.exp (-(L : ℝ) * m i β) /
        (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2) := div_nonneg hx0.le (by linarith)
    linarith
  have hL0 : 0 ≤ 2 * (L : ℝ) := mul_nonneg two_pos.le (Nat.cast_nonneg L)
  generalize (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β)) -
    Real.exp (-(L : ℝ) * m i β) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j β) ^ 2)) = w
    at hw0 hw1 ⊢
  generalize Real.exp (-(L : ℝ) * m i β) = x at hx0 ⊢
  rcases le_total (m' i) 0 with hneg | hpos
  · rw [max_eq_right hneg]
    have h3 : 0 ≤ 2 * (L : ℝ) * (-m' i) * x * w :=
      mul_nonneg (mul_nonneg (mul_nonneg hL0 (neg_nonneg.mpr hneg)) hx0.le) hw0
    linarith
  · rw [max_eq_left hpos]
    have h4 : 2 * (L : ℝ) * (m' i * x) * w ≤ 2 * (L : ℝ) * (m' i * x) * 1 :=
      mul_le_mul_of_nonneg_left hw1 (mul_nonneg hL0 (mul_nonneg hpos hx0.le))
    nlinarith [h4]

end

end Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D
