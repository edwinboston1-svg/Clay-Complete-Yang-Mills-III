/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectAnalytic4D
import Aperanton.RungOrbitUnboundedCold4D

/-!
# The slope of the swap defect from its curvature, and the unbounded cold statement from a
  curvature ratio on short windows (`Aperanton.DefectCurvatureSlopeBound4D`)

Serves `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
section 9AC (staked at `2b2ce59156` before this file existed).

`W = 0`: Landau's inequality for a non-negative function with a second derivative bounded above.

## What this file holds

`SwapDefectAnalytic4D` defines the curvature of the swap defect in the coupling,
`defectCurvature s β L = 2 Var_half(S) - Var_full(S)`, and proves that it is the derivative of
the slope. Before this file nothing consumed it: the kernel's bounds of the slope
(`defectSlope_le_window`, `su2Slope_le_of_specific_heat`) use the variance of the half box alone.

* `CV0` (`lastColdOf_le_dyadic`): the last cold coupling does not fall along the dyadic sides.
* `CV1` (`defectSlope_le_of_curvature_window`): if the curvature is at most `M` on
  `[β - h, β]`, the slope at `β` is at most `A(β)/h + M h/2`.
* `CV2` (`defectSlope_le_ratio_of_curvature`): if the curvature is at most `(K²/2) A(β)` on
  `[β - 2/K, β]`, the slope at `β` is at most `K A(β)`.
* `CV3` (`unboundedCold_of_curvature_ratio`): the conclusion of
  `RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes` from the curvature ratio
  `((75 c (k+1))²/2) A(β)` on the windows of length `2/(75 c (k+1))` below the couplings of the
  sublevels past the last cold couplings of the dyadic sides.

## What this file does not prove

No bound of the curvature, no bound of the slope, no cold box. The hypothesis of `CV3` is not
proved. `(UNB)` is not proved; `hoffB` is not proved. The statements hold for every compact
connected simple Lie group: they are a form of the slope hypothesis, not a mechanism.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSlopeBound4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`CV0` (`lastColdOf_le_dyadic`).** The last cold coupling of the side `2^k * M` is at least
    the one of the side `M`: the kernel's doubling at the bar, iterated. -/
theorem lastColdOf_le_dyadic {M : ℕ} (hM : 0 < M) (k : ℕ) :
    lastColdOf G L M ≤ lastColdOf G L (2 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    have hbar : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * M) + 0)
        (2 ^ k * M) ≤ 1 / 75 := by
      rw [add_zero, lastColdOf_bar G L hN]
      norm_num
    have hstep := lastColdOf_add_le_double G L hN hbar
    rw [add_zero] at hstep
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    rw [e]
    exact ih.trans hstep

/-- **`CV1` (`defectSlope_le_of_curvature_window`).** Landau's inequality for the swap defect:
    if its curvature is at most `M` on the window `[β - h, β]`, `0 < h < β`, then its slope at
    `β` is at most `A(β)/h + M h/2`. The sign of the defect at `β - h` is the only other input. -/
theorem defectSlope_le_of_curvature_window {N : ℕ} (hN : 0 < N) {β h M : ℝ}
    (hh : 0 < h) (hhβ : h < β)
    (hcurv : ∀ b ∈ Icc (β - h) β, defectCurvature L.carrier.wilsonPlaq b N ≤ M) :
    defectSlope L.carrier.wilsonPlaq β N ≤
      swapDefect4D G L.carrier.wilsonPlaq β N / h + M * h / 2 := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hlo : 0 < β - h := sub_pos.mpr hhβ
  -- the auxiliary function `ψ = A' - A'(β) - M (b - β)` and its derivative
  have hψ : ∀ b : ℝ, HasDerivAt
      (fun x : ℝ ↦ defectSlope L.carrier.wilsonPlaq x N - defectSlope L.carrier.wilsonPlaq β N -
        M * (x - β))
      (defectCurvature L.carrier.wilsonPlaq b N - M) b := by
    intro b
    have h1 := (hasDerivAt_defectSlope hs b N).sub_const (defectSlope L.carrier.wilsonPlaq β N)
    have hid : HasDerivAt (fun x : ℝ ↦ x - β) 1 b := (hasDerivAt_id' b).sub_const β
    have h2 : HasDerivAt (fun x : ℝ ↦ M * (x - β)) (M * 1) b := hid.const_mul M
    exact ((h1.sub h2).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ rfl)
  have hψ_anti : AntitoneOn
      (fun x : ℝ ↦ defectSlope L.carrier.wilsonPlaq x N - defectSlope L.carrier.wilsonPlaq β N -
        M * (x - β)) (Icc (β - h) β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hψ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hψ x).deriv]
    have := hcurv x ⟨hx.1.le, hx.2.le⟩
    linarith
  have hψ_nonneg : ∀ b ∈ Icc (β - h) β,
      0 ≤ defectSlope L.carrier.wilsonPlaq b N - defectSlope L.carrier.wilsonPlaq β N -
        M * (b - β) := by
    intro b hb
    have hβmem : β ∈ Icc (β - h) β := ⟨by linarith, le_rfl⟩
    have := hψ_anti hb hβmem hb.2
    simpa using this
  -- the function `φ = A - A'(β) (b - β) - (M/2) (b - β)²` and its derivative `ψ`
  have hφ : ∀ b : ℝ, 0 < b → HasDerivAt
      (fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N -
        defectSlope L.carrier.wilsonPlaq β N * (x - β) - M / 2 * (x - β) ^ 2)
      (defectSlope L.carrier.wilsonPlaq b N - defectSlope L.carrier.wilsonPlaq β N -
        M * (b - β)) b := by
    intro b hb
    have h1 := hasDerivAt_swapDefect4D hs hb hN
    have hid : HasDerivAt (fun x : ℝ ↦ x - β) 1 b := (hasDerivAt_id' b).sub_const β
    have h2 : HasDerivAt (fun x : ℝ ↦ defectSlope L.carrier.wilsonPlaq β N * (x - β))
        (defectSlope L.carrier.wilsonPlaq β N * 1) b :=
      hid.const_mul (defectSlope L.carrier.wilsonPlaq β N)
    have h3 : HasDerivAt (fun x : ℝ ↦ M / 2 * ((x - β) * (x - β)))
        (M / 2 * (1 * (b - β) + (b - β) * 1)) b := (hid.mul hid).const_mul (M / 2)
    refine (((h1.sub h2).sub h3).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change swapDefect4D G L.carrier.wilsonPlaq x N -
        defectSlope L.carrier.wilsonPlaq β N * (x - β) - M / 2 * (x - β) ^ 2 =
      swapDefect4D G L.carrier.wilsonPlaq x N -
        defectSlope L.carrier.wilsonPlaq β N * (x - β) - M / 2 * ((x - β) * (x - β))
    ring
  have hφ_mono : MonotoneOn
      (fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N -
        defectSlope L.carrier.wilsonPlaq β N * (x - β) - M / 2 * (x - β) ^ 2)
      (Icc (β - h) β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hφ x (lt_of_lt_of_le hlo hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) ?_
    · rw [interior_Icc] at hx
      exact (hφ x (lt_trans hlo hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφ x (lt_trans hlo hx.1)).deriv]
      exact hψ_nonneg x ⟨hx.1.le, hx.2.le⟩
  have hleft : (β - h) ∈ Icc (β - h) β := ⟨le_rfl, by linarith⟩
  have hright : β ∈ Icc (β - h) β := ⟨by linarith, le_rfl⟩
  have hcmp : swapDefect4D G L.carrier.wilsonPlaq (β - h) N -
        defectSlope L.carrier.wilsonPlaq β N * (β - h - β) - M / 2 * (β - h - β) ^ 2 ≤
      swapDefect4D G L.carrier.wilsonPlaq β N -
        defectSlope L.carrier.wilsonPlaq β N * (β - β) - M / 2 * (β - β) ^ 2 :=
    hφ_mono hleft hright (by linarith)
  have hA0 : 0 ≤ swapDefect4D G L.carrier.wilsonPlaq (β - h) N :=
    (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg (β - h) N
  have key : defectSlope L.carrier.wilsonPlaq β N * h ≤
      swapDefect4D G L.carrier.wilsonPlaq β N + M / 2 * h ^ 2 := by
    have e1 : β - h - β = -h := by ring
    have e2 : β - β = 0 := sub_self β
    rw [e1, e2] at hcmp
    nlinarith [hcmp, hA0]
  have e : (swapDefect4D G L.carrier.wilsonPlaq β N / h + M * h / 2) * h =
      swapDefect4D G L.carrier.wilsonPlaq β N + M / 2 * h ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hh.ne']
    ring
  exact le_of_mul_le_mul_right (by rw [e]; exact key) hh

/-- **`CV2` (`defectSlope_le_ratio_of_curvature`).** If on the window `[β - 2/K, β]` the
    curvature of the defect is at most `(K²/2)` times the defect at `β`, then the slope at `β`
    is at most `K` times the defect at `β`. -/
theorem defectSlope_le_ratio_of_curvature {N : ℕ} (hN : 0 < N) {β K : ℝ}
    (hK : 0 < K) (hKβ : 2 / K < β)
    (hcurv : ∀ b ∈ Icc (β - 2 / K) β, defectCurvature L.carrier.wilsonPlaq b N ≤
      K ^ 2 / 2 * swapDefect4D G L.carrier.wilsonPlaq β N) :
    defectSlope L.carrier.wilsonPlaq β N ≤ K * swapDefect4D G L.carrier.wilsonPlaq β N := by
  have h2K : (0 : ℝ) < 2 / K := div_pos two_pos hK
  have h := defectSlope_le_of_curvature_window G L hN h2K hKβ hcurv
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = swapDefect4D G L.carrier.wilsonPlaq β N := ⟨_, rfl⟩
  rw [← hAdef] at h ⊢
  have hK' : K ≠ 0 := hK.ne'
  have e1 : A / (2 / K) = K * A / 2 := by
    rw [div_div_eq_mul_div]
    ring
  have hKK : K ^ 2 * (1 / K) = K := by
    rw [pow_two, mul_assoc, mul_one_div_cancel hK', mul_one]
  have e2 : K ^ 2 / 2 * A * (2 / K) / 2 = K * A / 2 := by
    calc K ^ 2 / 2 * A * (2 / K) / 2 = K ^ 2 * (1 / K) * A / 2 := by ring
      _ = K * A / 2 := by rw [hKK]
  calc defectSlope L.carrier.wilsonPlaq β N
      ≤ A / (2 / K) + K ^ 2 / 2 * A * (2 / K) / 2 := h
    _ = K * A := by rw [e1, e2]; ring

/-- **`CV3` (`unboundedCold_of_curvature_ratio`).** The conclusion of
    `unboundedCold_of_linear_slopes` from a ratio of the curvature to the defect: on the
    sublevels past the last cold couplings of the dyadic sides, and on the window of length
    `2/(75 c (k+1))` below each of their couplings, the curvature is at most
    `((75 c (k+1))²/2)` times the defect. THE HYPOTHESIS `hcurv` IS NOT PROVED. -/
theorem unboundedCold_of_curvature_ratio {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf G L M)
    (hcurv : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        defectCurvature L.carrier.wilsonPlaq b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / 2 *
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes (G := G) (L := L)
    hM hc ?_
  intro k β hβ hA
  have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hK : (0 : ℝ) < 75 * c * ((k : ℝ) + 1) := by positivity
  have hwin : 2 / (75 * c * ((k : ℝ) + 1)) < β := by
    have h75 : (0 : ℝ) < 75 * c := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 2 / (75 * c * ((k : ℝ) + 1)) ≤ 2 / (75 * c) := by
      apply div_le_div_of_nonneg_left (by norm_num) h75
      nlinarith [mul_nonneg h75.le hk0]
    have h2 := lastColdOf_le_dyadic G L hM k
    linarith
  have hslope := defectSlope_le_ratio_of_curvature G L hN hK hwin (hcurv k β hβ hA)
  have hA0 : 0 ≤ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) :=
    (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg β (2 ^ k * M)
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M)
      ≤ 75 * c * ((k : ℝ) + 1) * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) := hslope
    _ ≤ 75 * c * ((k : ℝ) + 1) * (1 / 75) := mul_le_mul_of_nonneg_left hA hK.le
    _ = c * ((k : ℝ) + 1) := by ring

end

#print axioms lastColdOf_le_dyadic
#print axioms defectSlope_le_of_curvature_window
#print axioms defectSlope_le_ratio_of_curvature
#print axioms unboundedCold_of_curvature_ratio

end Aperanton.DefectCurvatureSlopeBound4D
