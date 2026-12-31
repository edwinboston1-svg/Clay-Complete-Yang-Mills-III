/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComplexCouplingStripTwoConstants4D

/-!
# Probe of `ComplexCouplingStripTwoConstants4D`

Instantiates `CCZ1`–`CCZ4` on `SU2Group` (`su2GaugeCarrier`), verifying entirety and modulus
bounds of `wilsonPartition4DComplex`, the `768 L^4` Borel-Carathéodory disc bound, the
Möbius-square slit-disc two-constants theorem, the Hadamard `normTrace` bridge, and Row 20 `(UNB)`.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4DProbe

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.ComplexCouplingStripTwoConstants4D

local notation "s_su2" => su2GaugeCarrier.wilsonPlaq
local notation "Asu2" => swapDefect4D SU2Group s_su2

/-- P1: `CCZ1` entirety, real-axis agreement, `Z(0) = 1`, and modulus bound at `SU(2)`. -/
theorem p1_su2_entire_and_modulus (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β : ℝ) (z : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ wilsonPartition4DComplex SU2Group s_su2 w N) ∧
    wilsonPartition4DComplex SU2Group s_su2 0 N = 1 ∧
    wilsonPartition4DComplex SU2Group s_su2 (β : ℂ) N =
      (wilsonPartition4D SU2Group s_su2 β N : ℂ) ∧
    ‖wilsonPartition4DComplex SU2Group s_su2 z N‖ ≤
      Real.exp (|z.re| * 2 * (6 * ∏ μ : Fin 4, (N μ : ℝ))) := by
  have hB : ∀ g : SU2Group, |s_su2 g| ≤ (2 : ℝ) := fun g ↦ by
    have hdim := abs_charPlaq_le_dim SU2Group su2GaugeCarrier.rep g
    change |charPlaq SU2Group su2GaugeCarrier.rep g| ≤ (2 : ℝ)
    norm_num at hdim
    exact hdim
  exact ⟨differentiable_wilsonPartition4DComplex su2GaugeCarrier.continuous_wilsonPlaq hB N,
    wilsonPartition4DComplex_zero SU2Group s_su2 N,
    wilsonPartition4DComplex_ofReal SU2Group s_su2 β N,
    (norm_wilsonPartition4DComplex_le su2GaugeCarrier.continuous_wilsonPlaq hB z N).2⟩

/-- P2: `CCZ2` Borel-Carathéodory zero-free disc bound at `SU(2)` (`384 * 2 = 768`). -/
theorem p2_su2_borelCaratheodory {β₀ R r : ℝ} (hβ₀ : 0 ≤ β₀) (hR : 0 < R) (hr0 : 0 ≤ r)
    (hrR : r < R) (L : ℕ) [NeZero L]
    (P : ZeroFreeLogPairOnBall SU2Group s_su2 β₀ R L)
    {z : ℂ} (hz : z ∈ Metric.closedBall (β₀ : ℂ) r) :
    ‖P.complexDefect z - (Asu2 β₀ L : ℂ)‖ ≤
      768 * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
  have h := borelCaratheodory_complexDefect_ball su2GaugeCarrier hβ₀ hR hr0 hrR L P z hz
  have heq : 384 * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) =
      768 * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
    push_cast
    ring
  rwa [heq] at h

/-- P3: `CCZ3` Möbius-square slit-disc hit at `β₀ = 1`, `r = 1`, `β₁ = 5 / 4`. -/
theorem p3_slitDisc_hit_kat :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt (((5 / 4 : ℝ) - 1) / 1))
    θ ∈ Ioo 0 1 ∧ slitDiscMap 1 1 (θ : ℂ) = ((5 / 4 : ℝ) : ℂ) :=
  slitDiscMap_real_hit 1 one_pos ⟨by norm_num, by norm_num⟩

/-- P4: `CCZ3` Hadamard vertical-strip excited-trace bridge at `SU(2)`. -/
theorem p4_su2_hadamard_trace
    {β β₀ β' β₂ : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (h02 : β₀ < β₂) (hβ'mem : β' ∈ Icc β₀ β₂)
    (N : ℕ) [NeZero N] (hA : Asu2 β N ≤ 1 / 900)
    (E : ℕ → ℂ → ℂ) (a_bd b_bd : ℕ → ℝ)
    (hstrip : ∀ᶠ K : ℕ in atTop,
      DiffContOnCl ℂ (E K) (Complex.HadamardThreeLines.verticalStrip β₀ β₂) ∧
      BddAbove ((norm ∘ E K) '' Complex.HadamardThreeLines.verticalClosedStrip β₀ β₂) ∧
      E K (β' : ℂ) =
        ((normTrace SU2Group (slice4 N) su2GaugeCarrier.rep β' K (2 * N) - 1 : ℝ) : ℂ) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₀}, ‖E K z‖ ≤ a_bd K) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₂}, ‖E K z‖ ≤ b_bd K) ∧
      a_bd K ^ (1 - (β' - β₀) / (β₂ - β₀)) * b_bd K ^ ((β' - β₀) / (β₂ - β₀)) ≤
        normTrace SU2Group (slice4 N) su2GaugeCarrier.rep β K N - 1) :
    Asu2 β' (2 * N) ≤ 1 / 80 :=
  swapDefect4D_cold_of_hadamard_excitedTrace SU2Group su2GaugeCarrier.rep hβ hβ' h02 hβ'mem N hA E
    a_bd b_bd hstrip

/-- P5: `CCZ4` Row 20 `(UNB)` at `SU(2)` from frequent zero-free discs. -/
theorem p5_su2_row20
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Ioo β₀ (β₀ + r) ∧
        J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          Nonempty (ZeroFreeLogPairOnBall SU2Group s_su2 β₀ R (2 ^ k * M))) :
    UnboundedCold Asu2 :=
  unboundedCold_of_frequent_zeroFree_discs su2GaugeCarrier hdisc

end Aperanton.ComplexCouplingStripTwoConstants4DProbe
