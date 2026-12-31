/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D
import Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D

/-!
# The slope of the exact defect from the gap rate and the half-time trace of the truncations
(`Aperanton.TruncatedDefectSlopeFromTheGapRateAndTheHalfTimeTrace4D`, `TGR1` to `TGR3`)

The gap road with its hypotheses on objects that exist. Root 1140 passes a bound of the
truncated defects, uniform in the truncation, to the slope of the exact defect. At a truncation
the defect is a finite sum over levels, so root 690's derivative and root 1136's half-time bound
apply. Together: the slope of the exact defect is at most `C` if, for every large truncation,
the truncated defect is near every coupling of a right neighbourhood a finite level defect whose
gaps fall no faster than `γ` times themselves and whose traces satisfy `4 γ S log (H / S) ≤ C`.

## What it binds

`excitedSpectralDefect`, `hasDerivAt_excitedSpectralDefect` of root 690;
`sum_mul_log_inv_le_half_time` of root 1136; `deriv_le_of_tendsto_of_deriv_le` of root 1140;
`polyAxis0Defect`, `tendsto_polyAxis0Defect`, `kernel_box_facts`, `slice4`, `charPlaq`,
`defectSlope`, `hasDerivAt_swapDefect4D`.

## What it proves

1. **`TGR1` (`excitedSpectralDefect_deriv_le_half_time`).** A STATEMENT ON LEVELS ALONE: if the
   gaps `m_i` are differentiable at `b` and positive, the excited trace `S = Σ exp (- L m_i)` is
   at most `1 / 2`, and `- m_i' ≤ γ m_i`, then `excitedSpectralDefect L m` has at `b` a
   derivative at most `4 γ S log (H / S)`, `H = Σ exp (- (L / 2) m_i)`. Gaps that rise are
   allowed.
2. **`TGR2` (`defectSlope_le_of_truncated_derivs`).** The slope of the exact swap defect on the
   side `2 N` is at most `C` if, for every large truncation, the truncated defect has on
   `[β, β + ε)` a derivative at most `C`.
3. **`TGR3` (`defectSlope_le_of_truncated_level_forms`).** THE GAP ROAD ON THE TRUNCATIONS: the
   slope is at most `C` if, for every large truncation and every coupling `b` of `[β, β + ε)`,
   the truncated defect is near `b` a finite level defect that meets the hypotheses of `TGR1`
   with `4 γ S log (H / S) ≤ C`.

## Its strength

`TGR1` takes no hypothesis beyond the ones named and no lattice. `TGR2`, `TGR3` take the bounds
on the truncations as hypotheses; the level form of a truncation in the normalised traces is on
file (`polyAxis0Defect_eq_normTrace`), and the rate `γ` and the half-time ratio of the Gram
slice are not derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.TruncatedDefectSlopeFromTheGapRateAndTheHalfTimeTrace4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys Aperanton.TraceRung
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.GapFormOfTheSlopeWithTheHalfTimeTrace4D
open Aperanton.SlopeOfTheExactDefectFromTheTruncatedDefects4D

noncomputable section

/-- **`TGR1` (`excitedSpectralDefect_deriv_le_half_time`).** The derivative of a finite level
    defect is at most `4 γ S log (H / S)`: the gap rate times the excited trace times the log of
    the ratio of the half-time excited trace to it. -/
theorem excitedSpectralDefect_deriv_le_half_time {ι : Type*} [Fintype ι] [Nonempty ι] (L : ℕ)
    {m : ι → ℝ → ℝ} {m' : ι → ℝ} {b γ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) b) (hm_pos : ∀ i : ι, 0 < m i b)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j b)) ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hrate : ∀ i : ι, -m' i ≤ γ * m i b) :
    ∃ d : ℝ, HasDerivAt (excitedSpectralDefect L m) d b ∧
      d ≤ 4 * γ * (∑ i : ι, Real.exp (-(L : ℝ) * m i b)) *
        Real.log ((∑ i : ι, Real.exp (-((L : ℝ) / 2) * m i b)) /
          ∑ i : ι, Real.exp (-(L : ℝ) * m i b)) := by
  have hd : HasDerivAt (excitedSpectralDefect L m)
      (∑ i : ι, 2 * (L : ℝ) * (-m' i) * Real.exp (-(L : ℝ) * m i b) *
        (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
          Real.exp (-(L : ℝ) * m i b) /
            (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2))) b :=
    hasDerivAt_excitedSpectralDefect L hm
  refine ⟨_, hd, ?_⟩
  have hS₁ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j b) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hS₂ : 0 ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm : (∑ i : ι, 2 * (L : ℝ) * (-m' i) * Real.exp (-(L : ℝ) * m i b) *
      (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
        Real.exp (-(L : ℝ) * m i b) /
          (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2))) ≤
      2 * γ * ∑ i : ι, Real.exp (-(L : ℝ) * m i b) *
        Real.log (1 / Real.exp (-(L : ℝ) * m i b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    have hx0 : 0 < Real.exp (-(L : ℝ) * m i b) := Real.exp_pos _
    have hxi : Real.exp (-(L : ℝ) * m i b) ≤ ∑ j : ι, Real.exp (-(L : ℝ) * m j b) :=
      Finset.single_le_sum (f := fun j : ι ↦ Real.exp (-(L : ℝ) * m j b))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    have hxhalf : Real.exp (-(L : ℝ) * m i b) ≤ 1 / 2 := hxi.trans htrace
    have hprod : Real.exp (-(L : ℝ) * m i b) * (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) ≤
        1 / 2 * (1 + 1 / 2) :=
      mul_le_mul hxhalf (by linarith) (by linarith) (by norm_num)
    have hw0 : 0 ≤ 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
        Real.exp (-(L : ℝ) * m i b) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2) := by
      rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hw1 : 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
        Real.exp (-(L : ℝ) * m i b) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2) ≤ 1 := by
      have h1 : 1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h2 : 0 ≤ Real.exp (-(L : ℝ) * m i b) /
          (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2) := div_nonneg hx0.le (by linarith)
      linarith
    have hlog : Real.log (1 / Real.exp (-(L : ℝ) * m i b)) = (L : ℝ) * m i b := by
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    rw [hlog]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    generalize (1 / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b)) -
      Real.exp (-(L : ℝ) * m i b) / (1 + ∑ j : ι, Real.exp (-(L : ℝ) * m j b) ^ 2)) = w
      at hw0 hw1 ⊢
    generalize Real.exp (-(L : ℝ) * m i b) = x at hx0 ⊢
    have h3 : (L : ℝ) * x * w * (-m' i) ≤ (L : ℝ) * x * w * (γ * m i b) :=
      mul_le_mul_of_nonneg_left (hrate i) (mul_nonneg (mul_nonneg hL0 hx0.le) hw0)
    have h4 : (L : ℝ) * x * (γ * m i b) * w ≤ (L : ℝ) * x * (γ * m i b) * 1 :=
      mul_le_mul_of_nonneg_left hw1
        (mul_nonneg (mul_nonneg hL0 hx0.le) (mul_nonneg hγ (hm_pos i).le))
    linarith [h3, h4]
  have hS : 0 < ∑ i : ι, Real.exp (-(L : ℝ) * m i b) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hT := sum_mul_log_inv_le_half_time Finset.univ
    (fun i : ι ↦ Real.exp (-(L : ℝ) * m i b)) (fun i _ ↦ Real.exp_pos _) hS
  have hsqrt : ∀ i : ι, Real.sqrt (Real.exp (-(L : ℝ) * m i b)) =
      Real.exp (-((L : ℝ) / 2) * m i b) := fun i ↦ by
    rw [← Real.exp_half]
    congr 1
    ring
  simp only [hsqrt] at hT
  have h2 := mul_le_mul_of_nonneg_left hT (mul_nonneg two_pos.le hγ)
  linarith

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`TGR2` (`defectSlope_le_of_truncated_derivs`).** The slope of the exact swap defect on the
    side `2 N` is at most `C` if, for every large truncation, the truncated defect has on
    `[β, β + ε)` a derivative at most `C`. -/
theorem defectSlope_le_of_truncated_derivs {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] {C ε : ℝ} (hε : 0 < ε)
    (hder : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε), ∃ dd : ℝ,
        HasDerivAt (fun b' : ℝ ↦ polyAxis0Defect G R b' K (2 * N) (slice4 N)) dd b ∧ dd ≤ C) :
    defectSlope (charPlaq G R) β (2 * N) ≤ C := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hN2 : 0 < 2 * N := Nat.pos_of_ne_zero (NeZero.ne (2 * N))
  have hf := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ hN2
  refine deriv_le_of_tendsto_of_deriv_le
    (F := fun K b ↦ polyAxis0Defect G R b K (2 * N) (slice4 N)) hε hf ?_ hder
  intro b hb
  have hb0 : 0 ≤ b := le_trans hβ.le hb.1
  have h1 := tendsto_polyAxis0Defect G R hb0 (2 * N) (slice4 N)
  rw [← (kernel_box_facts G R hb0 N).1] at h1
  exact h1

/-- **`TGR3` (`defectSlope_le_of_truncated_level_forms`).** THE GAP ROAD ON THE TRUNCATIONS. The
    slope of the exact swap defect on the side `2 N` is at most `C` if, for every large
    truncation and every coupling `b` of `[β, β + ε)`, the truncated defect is near `b` a finite
    level defect whose gaps are differentiable and positive, fall no faster than `γ` times
    themselves, with excited trace at most `1 / 2` and `4 γ S log (H / S) ≤ C`. -/
theorem defectSlope_le_of_truncated_level_forms {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] {C γ ε : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hlev : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      ∀ᶠ K in atTop, ∀ b ∈ Set.Ico β (β + ε),
        ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m : ι → ℝ → ℝ) (m' : ι → ℝ),
          (∀ᶠ b' in 𝓝 b, polyAxis0Defect G R b' K (2 * N) (slice4 N) =
            excitedSpectralDefect (2 * N) m b') ∧
          (∀ i : ι, HasDerivAt (m i) (m' i) b) ∧ (∀ i : ι, 0 < m i b) ∧
          (∑ j : ι, Real.exp (-((2 * N : ℕ) : ℝ) * m j b)) ≤ 1 / 2 ∧
          (∀ i : ι, -m' i ≤ γ * m i b) ∧
          4 * γ * (∑ i : ι, Real.exp (-((2 * N : ℕ) : ℝ) * m i b)) *
            Real.log ((∑ i : ι, Real.exp (-(((2 * N : ℕ) : ℝ) / 2) * m i b)) /
              ∑ i : ι, Real.exp (-((2 * N : ℕ) : ℝ) * m i b)) ≤ C) :
    defectSlope (charPlaq G R) β (2 * N) ≤ C := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  refine defectSlope_le_of_truncated_derivs G R hβ N hε ?_
  filter_upwards [hlev] with K hK b hb
  obtain ⟨ι, hF, hNe, m, m', hform, hm, hpos, htr, hrate, hC⟩ := hK b hb
  obtain ⟨dd, hdd, hle⟩ := excitedSpectralDefect_deriv_le_half_time (2 * N) hm hpos htr hγ hrate
  exact ⟨dd, hdd.congr_of_eventuallyEq hform, hle.trans hC⟩

end

end Aperanton.TruncatedDefectSlopeFromTheGapRateAndTheHalfTimeTrace4D
