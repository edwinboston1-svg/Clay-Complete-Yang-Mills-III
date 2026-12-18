/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D

/-!
# Thin Bridge: Repaired Wall 1 → `ClayCompleteYangMills4D` & Last-Cold Summable-Step Weld

Namespace `Aperanton.RepairedWall1ClayCompleteBridge4D`.

Connects the repaired Wall 1 (`GroundedSection5RGPolymerStep4D`, single-anchor fixed-length RG
transfer, finite crossover handoff, power-tolerant UV orbit, cold orbit, or direct summable
two-loop cold chain) directly into the library's finish line using ONLY the two imports
`Aperanton.ClayCompleteJaffeWittenTarget4D` and
`Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D`.

## What it proves
* `swapDefect4D_nonneg_of_carrier`, `swapDefect4D_double68_of_carrier`: discharges nonnegativity
  and the `68 A²` fixed-coupling doubling law directly from
  `interfaceICrit_swapDefect4D_char G F.rep`.
* `coldOrbit_of_grounded_power_tolerant_step`, `groundedColdChain_of_single_anchor_and_rgStep`,
  `groundedColdChain_of_wall1`: every constructor of `Wall1GroundedColdRoute4D F` produces a
  `GroundedSummableTwoLoopColdChain F`.
* `transmutation_and_unboundedCold_of_groundedColdChain`: produces `UnboundedCold`, convergence of
  `twoLoopRGInvariant`, unique dimensional transmutation `∃! Λ > 0`, and a cold
  `faithfulTwoLoopBetaSchedule`.
* `clayComplete4D_of_groundedColdChain`, `clayComplete4D_of_exact_repaired_wall1_chain`,
  `clayComplete4D_of_repaired_wall1`: welds any repaired Wall-1 route (or all-rung chain fields),
  together with `CoverSpanningCutSetLayer2AHyp` and
  `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp`, into `UnboundedCold`, `∃! Λ > 0`,
  `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`, and
  `ClayCompleteFaithfulYangMills4D G F_faith`.
* `clayComplete4D_of_lastCold_and_repaired_rgStep`: welds a single anchor above the active
  Kotecký–Preiss threshold and the repaired two-loop step along `dyadicLastColdSchedule G L M₀`
  directly into `UnboundedCold`, `∃! Λ > 0`, `GroundedYangMills4D G L`,
  `ClayCompleteYangMills4D G L`, and `ClayCompleteFaithfulYangMills4D G F_faith`.
* `not_wall1Grounded_of_terminal_hot`: refutes `Wall1GroundedColdRoute4D F` for any carrier whose
  comparison exceeds `1 / 80` above a finite coupling `β_c`.

## From which hypotheses
Each statement takes the hypotheses it names and no other: `clayComplete4D_of_repaired_wall1` takes
`Wall1GroundedColdRoute4D F_sc` plus `CoverSpanningCutSetLayer2AHyp` and
`Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp`; `clayComplete4D_of_lastCold_and_repaired_rgStep`
takes the single anchor and repaired two-loop step along `dyadicLastColdSchedule G L M₀` plus those
same two layer hypotheses.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Aperanton.RepairedWall1ClayCompleteBridge4D

open Filter Set Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
open Aperanton.UnboundedCold

noncomputable section

/-! ## Section 1. Carrier-Grounded Repaired Wall 1 Definitions -/

section TwoLoopOps

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- Caswell–Jones two-loop dyadic step `T_F(y) = y + c₁ log 2 + (51/121) c₁² log 2 / y`
at `c₁ = faithfulOneLoopSlope F`. -/
def twoLoopStepOf (F : FaithfulGaugeCarrier G d) (y : ℝ) : ℝ :=
  y + faithfulOneLoopSlope F * Real.log 2 +
    ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y

/-- Two-loop orbit `T_F^[j](x)`. -/
def twoLoopOrbitOf (F : FaithfulGaugeCarrier G d) (x : ℝ) (j : ℕ) : ℝ :=
  (twoLoopStepOf F)^[j] x

/-- Explicit UV threshold above which `y ≥ max β_uv₀ c₁`, `C_β / y² ≤ (c₁ log 2) / 2`,
the Kotecký–Preiss radius `2 C₂ / y^{3/2} < κ_KP` holds, and the cumulative fixed-length RG
defect drift `∑ C_bd (2 C₂ / (B₀ + j a / 2)^{3/2}) ≤ 3 / 1600` fits inside the single-doubling
slack `1/80 - 68 (1/80)² = 3/1600`. -/
def section5ThresholdOf (F : FaithfulGaugeCarrier G d) (β_uv₀ C_β C₂ C_bd κ_KP : ℝ) : ℝ :=
  let c₁ : ℝ := faithfulOneLoopSlope F
  let a : ℝ := c₁ * Real.log 2
  max (max (max β_uv₀ c₁) (max 1 (a / 2)))
      (max (Real.sqrt (2 * C_β / a) + 1)
           (max (2 * C₂ / κ_KP + 1) ((12800 * C_bd * C₂ / a) ^ 2 + 1)))

lemma faithfulOneLoopSlope_pos_bridge (F : FaithfulGaugeCarrier G d) :
    0 < faithfulOneLoopSlope F := by
  unfold faithfulOneLoopSlope
  have := F.hc_R_pos
  positivity

private lemma sub_twoLoopStepOf_eq (F : FaithfulGaugeCarrier G d) (y y' : ℝ) :
    y' - twoLoopStepOf F y =
      y' - y - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y := by
  unfold twoLoopStepOf; ring

private lemma twoLoopOrbitOf_succ (F : FaithfulGaugeCarrier G d) (x : ℝ) (j : ℕ) :
    twoLoopOrbitOf F x (j + 1) = twoLoopStepOf F (twoLoopOrbitOf F x j) := by
  simp only [twoLoopOrbitOf, Function.iterate_succ_apply']

private lemma twoLoopOrbitOf_pos (F : FaithfulGaugeCarrier G d) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < twoLoopOrbitOf F x j := by
  have hc₁ : 0 < faithfulOneLoopSlope F := faithfulOneLoopSlope_pos_bridge F
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [twoLoopOrbitOf_succ, twoLoopStepOf]
    positivity

private lemma twoLoopOrbitOf_ge_linear (F : FaithfulGaugeCarrier G d) {x : ℝ} (hx : 0 < x)
    (j : ℕ) :
    x + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ≤ twoLoopOrbitOf F x j := by
  have hc₁ : 0 < faithfulOneLoopSlope F := faithfulOneLoopSlope_pos_bridge F
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  induction j with
  | zero => simp [twoLoopOrbitOf]
  | succ j ih =>
    rw [twoLoopOrbitOf_succ, twoLoopStepOf]
    have hpos : 0 < twoLoopOrbitOf F x j := twoLoopOrbitOf_pos F hx j
    have hb : 0 < ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) /
        twoLoopOrbitOf F x j := by positivity
    push_cast; linarith

end TwoLoopOps

section GroundedWall1Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- Kernel-discharged nonnegativity of `swapDefect4D G F.wilsonPlaq`. -/
lemma swapDefect4D_nonneg_of_carrier (F : FaithfulGaugeCarrier G d) (β : ℝ) (N : ℕ) :
    0 ≤ swapDefect4D G F.wilsonPlaq β N :=
  (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N

/-- Kernel-discharged 4D fixed-coupling doubling law `A ≤ 1/80 → A(β, 2N) ≤ 68 * A²`. -/
lemma swapDefect4D_double68_of_carrier (F : FaithfulGaugeCarrier G d) (β : ℝ) (N : ℕ)
    (hc : swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G F.wilsonPlaq β (2 * N) ≤ 68 * (swapDefect4D G F.wilsonPlaq β N) ^ 2 :=
  (interfaceICrit_swapDefect4D_char G F.rep).hdoub β N hc

/-- Grounded output of repaired Wall 1 on `F`: a positive base side `M`, couplings `y`, and
summable deviations `err` tracking `twoLoopStepOf F` while keeping the dyadic boxes
`(y m, dyadicConfBase M m)` cold (`≤ 1 / 80`) eventually. -/
structure GroundedSummableTwoLoopColdChain (F : FaithfulGaugeCarrier G d) where
  M : ℕ
  hM : 0 < M
  y : ℕ → ℝ
  err : ℕ → ℝ
  herr_sum : Summable err
  hy_ge : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ y m
  hstep : ∀ᶠ m : ℕ in atTop, |y (m + 1) - twoLoopStepOf F (y m)| ≤ err m
  hcold : ∀ᶠ m : ℕ in atTop,
    swapDefect4D G F.wilsonPlaq (y m) (dyadicConfBase M m) ≤ 1 / 80

/-- One-line adapter from an all-rung `SummableTwoLoopColdChain` (as output by the standalone
repaired Wall 1 theorem `TwoWallsToClayMillennium4D.wall1_gives_coldChain_and_physical_length`)
into `GroundedSummableTwoLoopColdChain F`. -/
def GroundedSummableTwoLoopColdChain.ofAllRungs (F : FaithfulGaugeCarrier G d)
    (M : ℕ) (hM : 1 ≤ M) (y err : ℕ → ℝ) (herr_sum : Summable err)
    (hy_ge : ∀ m : ℕ, faithfulOneLoopSlope F ≤ y m)
    (hcold : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (y m) (2 ^ m * M) ≤ 1 / 80)
    (hstep : ∀ m : ℕ, |y (m + 1) - twoLoopStepOf F (y m)| ≤ err m) :
    GroundedSummableTwoLoopColdChain F where
  M := M
  hM := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  y := y
  err := err
  herr_sum := herr_sum
  hy_ge := Eventually.of_forall hy_ge
  hstep := Eventually.of_forall hstep
  hcold := Eventually.of_forall hcold

/-- Adapter from summable two-loop steps of `dyadicLastColdSchedule G L M₀` (the hypothesis of
`ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D`) into
`GroundedSummableTwoLoopColdChain F_sc`. -/
def GroundedSummableTwoLoopColdChain.ofLastColdSummableSteps
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G d)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (err : ℕ → ℝ) (hsum : Summable err)
    (hfloor : ∀ᶠ m : ℕ in atTop,
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m) :
    GroundedSummableTwoLoopColdChain F_sc where
  M := M₀
  hM := hM₀
  y := dyadicLastColdSchedule G L M₀
  err := err
  herr_sum := hsum
  hy_ge := hfloor
  hstep := hstep.mono fun m hm ↦ by rwa [sub_twoLoopStepOf_eq F_sc]
  hcold := Eventually.of_forall fun m ↦ by
    rw [hplaq]
    exact dyadicLastColdSchedule_cold G L hM₀ m

/-- Repaired Section 5 fixed-length RG polymer step directly on `swapDefect4D G F.wilsonPlaq`.
* Physically consistent fixed-length additive preservation `A(y', 2N) ≤ A(y, N) + C_bd (2 C₂ / y^{3/2})`
  (preserving finite continuum glueball mass `m < ∞`).
* Active Kotecký–Preiss convergence premise `2 C₂ / y^{3/2} < κ_KP`.
* Zero redundant `hA_nn` / `hA_doub68` hypotheses (both are discharged unconditionally by
  `interfaceICrit_swapDefect4D_char G F.rep`). -/
structure GroundedSection5RGPolymerStep4D (F : FaithfulGaugeCarrier G d)
    (β_uv₀ C_β C₂ C_bd κ_KP : ℝ) : Prop where
  hβ₀ : 0 < β_uv₀
  hCβ : 0 ≤ C_β
  hC₂ : 0 ≤ C₂
  hCbd : 0 ≤ C_bd
  hκ : 0 < κ_KP
  hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP →
    swapDefect4D G F.wilsonPlaq y N ≤ 1 / 80 →
    ∃ y' : ℝ,
      |y' - twoLoopStepOf F y| ≤ C_β / y ^ 2 ∧
      swapDefect4D G F.wilsonPlaq y' (2 * N) ≤
        swapDefect4D G F.wilsonPlaq y N + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))

/-- Grounded power-tolerant UV orbit step on `swapDefect4D G F.wilsonPlaq` (again without
redundant `hA_nn` / `hA_doub68` hypotheses). -/
structure GroundedPowerTolerantOrbitStep4D (F : FaithfulGaugeCarrier G d)
    (x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ) : Prop where
  hx : 0 < x
  hM₀ : 1 ≤ M₀
  hcold₀ : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80
  hθ : 0 < θ
  hρ_bounds : ∀ j, 0 < ρ j ∧ ρ j ≤ 1
  hK_ge_one : ∀ j, 1 ≤ K j
  hprod_ρ : ∀ n, θ ≤ ∏ j ∈ Finset.range n, ρ j
  hprod_K : ∀ n, (∏ j ∈ Finset.range n, K j) ≤ P
  hstep : ∀ (r j : ℕ),
    swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
    swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x (j + 1)) (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
      K j * (swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * (2 ^ r * M₀))) ^ (ρ j)

/-- Repaired Wall 1 grounded directly on `swapDefect4D G F.wilsonPlaq` across all five routes:
1. `from_crossover_anchor_and_rgStep`: ONE cold anchor `(y₀, M₀)` above `section5ThresholdOf`
   + `GroundedSection5RGPolymerStep4D` (no circular `UnboundedCold`);
2. `from_signed_window_handoff_68`: ANY finite non-perturbative crossover sequence `β : ℕ → ℝ`
   (no `twoLoopStepOf` pole at small coupling) with proved `68` doubling slack `3/1600`,
   handing off above `section5ThresholdOf` to Section 5;
3. `from_power_tolerant_uv_orbit`: bounded total power/factor loss along a UV two-loop orbit;
4. `from_cold_orbit`: direct all-scale cold orbit;
5. `from_summable_cold_chain`: direct `GroundedSummableTwoLoopColdChain F`. -/
inductive Wall1GroundedColdRoute4D (F : FaithfulGaugeCarrier G d) : Prop where
  | from_crossover_anchor_and_rgStep (β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ) (M₀ : ℕ)
      (hM₀ : 1 ≤ M₀) (hcold₀ : swapDefect4D G F.wilsonPlaq y₀ M₀ ≤ 1 / 80)
      (hanchor : section5ThresholdOf F β_uv₀ C_β C₂ C_bd κ_KP ≤ y₀)
      (hsec5 : GroundedSection5RGPolymerStep4D F β_uv₀ C_β C₂ C_bd κ_KP)
  | from_signed_window_handoff_68 (β_uv₀ C_β C₂ C_bd κ_KP : ℝ) (β : ℕ → ℝ) (M₀ k_cross : ℕ)
      (hM₀ : 1 ≤ M₀) (hcold₀ : swapDefect4D G F.wilsonPlaq (β 0) M₀ ≤ 1 / 80)
      (hwin : ∀ j < k_cross,
        |swapDefect4D G F.wilsonPlaq (β (j + 1)) (2 ^ (j + 1) * M₀) -
         swapDefect4D G F.wilsonPlaq (β j) (2 ^ (j + 1) * M₀)| ≤ 3 / 1600)
      (hcross : section5ThresholdOf F β_uv₀ C_β C₂ C_bd κ_KP ≤ β k_cross)
      (hsec5 : GroundedSection5RGPolymerStep4D F β_uv₀ C_β C₂ C_bd κ_KP)
  | from_power_tolerant_uv_orbit (x θ P : ℝ) (M₀ : ℕ) (ρ K : ℕ → ℝ)
      (h : GroundedPowerTolerantOrbitStep4D F x θ P M₀ ρ K)
  | from_cold_orbit (M : ℕ) (x : ℝ) (hM : 1 ≤ M) (hx : 0 < x)
      (horb : ∀ j : ℕ, swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M) ≤ 1 / 80)
  | from_summable_cold_chain (h : Nonempty (GroundedSummableTwoLoopColdChain F))

end GroundedWall1Defs

/-! ## Section 2. Repaired Wall 1 → `GroundedSummableTwoLoopColdChain F` -/

section RepairedWall1ToColdChain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- Elementary telescoping tail bound: for `0 < h ≤ B₀`,
`∑_{j < n} 1 / (B₀ + j h)^{3/2} ≤ 6 / (h √B₀)`. -/
private lemma sum_rpow_neg_three_halves_le {B₀ h : ℝ} (hh : 0 < h) (hB : h ≤ B₀) (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (B₀ + (j : ℝ) * h) ^ (3 / 2 : ℝ) ≤
      6 / (h * Real.sqrt B₀) := by
  let u : ℕ → ℝ := fun j ↦ B₀ + (j : ℝ) * h
  have hu_ge_h : ∀ j : ℕ, h ≤ u j := fun j ↦ by
    dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j ↦ lt_of_lt_of_le hh (hu_ge_h j)
  have hterm : ∀ j : ℕ,
      (1 : ℝ) / (u j) ^ (3 / 2 : ℝ) ≤
        (6 / h) * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := by
    intro j
    have hu0 : 0 < u j := hu_pos j
    have hu1 : 0 < u (j + 1) := hu_pos (j + 1)
    have hs0 : 0 < Real.sqrt (u j) := Real.sqrt_pos.mpr hu0
    have hs1 : 0 < Real.sqrt (u (j + 1)) := Real.sqrt_pos.mpr hu1
    have hstep : u (j + 1) = u j + h := by dsimp [u]; push_cast; ring
    have hs1_le : Real.sqrt (u (j + 1)) ≤ 2 * Real.sqrt (u j) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hu0.le]
      linarith [hu_ge_h j]
    have hrpow : (u j) ^ (3 / 2 : ℝ) = u j * Real.sqrt (u j) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hdiff : 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)) =
        h / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
          (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by
      have hsq : (Real.sqrt (u (j + 1)) - Real.sqrt (u j)) *
          (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) = h := by
        calc (Real.sqrt (u (j + 1)) - Real.sqrt (u j)) *
              (Real.sqrt (u (j + 1)) + Real.sqrt (u j))
            = (Real.sqrt (u (j + 1))) ^ 2 - (Real.sqrt (u j)) ^ 2 := by ring
          _ = u (j + 1) - u j := by rw [Real.sq_sqrt hu1.le, Real.sq_sqrt hu0.le]
          _ = h := by linarith
      have hden_ne : Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
          (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≠ 0 := by positivity
      rw [div_sub_div _ _ hs0.ne' hs1.ne', eq_div_iff hden_ne]
      have hden0 : Real.sqrt (u j) * Real.sqrt (u (j + 1)) ≠ 0 := by positivity
      field_simp [hden0]
      linarith
    have hden_le : Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
        (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≤ 6 * (u j * Real.sqrt (u j)) := by
      have h1 : Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j)) ≤
          (2 * Real.sqrt (u j)) * (3 * Real.sqrt (u j)) :=
        mul_le_mul hs1_le (by linarith) (by positivity) (by positivity)
      have h2 : (2 * Real.sqrt (u j)) * (3 * Real.sqrt (u j)) = 6 * u j := by
        have := Real.sq_sqrt hu0.le; nlinarith
      calc Real.sqrt (u j) * Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))
          = Real.sqrt (u j) * (Real.sqrt (u (j + 1)) * (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by ring
        _ ≤ Real.sqrt (u j) * (6 * u j) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hs0.le
        _ = 6 * (u j * Real.sqrt (u j)) := by ring
    rw [hrpow, hdiff]
    have hsimp : (6 / h) * (h / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
        (Real.sqrt (u (j + 1)) + Real.sqrt (u j)))) =
        6 / (Real.sqrt (u j) * Real.sqrt (u (j + 1)) *
          (Real.sqrt (u (j + 1)) + Real.sqrt (u j))) := by
      field_simp [hh.ne']
    rw [hsimp]
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) hden_le
    have hcancel : (6 : ℝ) / (6 * (u j * Real.sqrt (u j))) = 1 / (u j * Real.sqrt (u j)) := by
      field_simp [(by positivity : u j * Real.sqrt (u j) ≠ 0)]
    linarith
  calc ∑ j ∈ Finset.range n, (1 : ℝ) / (u j) ^ (3 / 2 : ℝ)
      ≤ ∑ j ∈ Finset.range n, (6 / h) * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (6 / h) * ∑ j ∈ Finset.range n, (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := by
        rw [← Finset.mul_sum]
    _ = (6 / h) * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u n)) := by
        congr 1; exact Finset.sum_range_sub' (fun j ↦ 1 / Real.sqrt (u j)) n
    _ ≤ (6 / h) * (1 / Real.sqrt (u 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [div_nonneg zero_le_one (Real.sqrt_nonneg (u n))]
    _ = 6 / (h * Real.sqrt B₀) := by
        dsimp [u]; simp only [Nat.cast_zero, zero_mul, add_zero]; ring

/-- Power-tolerant UV orbit step on `swapDefect4D G F.wilsonPlaq` yields an all-scale cold orbit
on `2 ^ r * M₀` (using `interfaceICrit_swapDefect4D_char G F.rep` unconditionally). -/
theorem coldOrbit_of_grounded_power_tolerant_step (F : FaithfulGaugeCarrier G d)
    {x θ P : ℝ} {M₀ : ℕ} {ρ K : ℕ → ℝ}
    (hpt : GroundedPowerTolerantOrbitStep4D F x θ P M₀ ρ K) :
    ∃ r : ℕ, ∀ j : ℕ,
      swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 := by
  have hA_nn := swapDefect4D_nonneg_of_carrier F
  have hA_doub := swapDefect4D_double68_of_carrier F
  have hdoub_r : ∀ r : ℕ,
      swapDefect4D G F.wilsonPlaq x (2 ^ r * M₀) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero => have h := hpt.hcold₀; norm_num at h ⊢; linarith
    | succ r ih =>
      have hle1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 17 / 20 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 17 / 20)
          (by norm_num : (17 / 20 : ℝ) ≤ 1) (Nat.one_le_pow r 2 two_pos)
      have hcold_r : swapDefect4D G F.wilsonPlaq x (2 ^ r * M₀) ≤ 1 / 80 := by linarith
      have hstep := hA_doub x (2 ^ r * M₀) hcold_r
      have hpow : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by rw [pow_succ]; ring
      rw [hpow]
      have hsq := pow_le_pow_left₀ (hA_nn _ _) ih 2
      calc swapDefect4D G F.wilsonPlaq x (2 * (2 ^ r * M₀))
          ≤ 68 * (swapDefect4D G F.wilsonPlaq x (2 ^ r * M₀)) ^ 2 := hstep
        _ ≤ 68 * ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ (r + 1)) := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
  set P₁ : ℝ := max P 1
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le zero_lt_one (le_max_right P 1)
  have hP_le : P ≤ P₁ := le_max_left P 1
  set δ : ℝ := (1 / (80 * P₁)) ^ (θ⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hzero : Tendsto (fun r : ℕ ↦ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      (1 / 68 : ℝ)
  obtain ⟨r, hr⟩ := (hzero.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨r, ?_⟩
  set M : ℕ := 2 ^ r * M₀
  set a₀ : ℝ := swapDefect4D G F.wilsonPlaq x M
  have ha₀_nn : 0 ≤ a₀ := hA_nn x M
  have ha₀_le_δ : a₀ ≤ δ := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ (17 / 20 : ℝ) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self (n := r)).le
    have h2 : a₀ ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ r :=
      (hdoub_r r).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    exact h2.trans hr.le
  have ha₀_le_one : a₀ ≤ 1 := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hdoub_r r]
  have hP_ge1 : 1 ≤ P := by simpa using hpt.hprod_K 0
  have hPa₀_le : P * a₀ ^ θ ≤ 1 / 80 := by
    have hpow : a₀ ^ θ ≤ δ ^ θ := Real.rpow_le_rpow ha₀_nn ha₀_le_δ hpt.hθ.le
    have hδθ : δ ^ θ = 1 / (80 * P₁) := by
      dsimp [δ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpt.hθ.ne', Real.rpow_one]
    rw [hδθ] at hpow
    have h1 : P * a₀ ^ θ ≤ P₁ * (1 / (80 * P₁)) :=
      mul_le_mul hP_le hpow (Real.rpow_nonneg ha₀_nn θ) hP₁_pos.le
    have h2 : P₁ * (1 / (80 * P₁)) = 1 / 80 := by field_simp [hP₁_pos.ne']
    linarith
  have hprod_K_ge1 : ∀ n : ℕ, 1 ≤ ∏ i ∈ Finset.range n, K i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ]; nlinarith [hpt.hK_ge_one n]
  have hind : ∀ j : ℕ,
      swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M) ≤
        (∏ i ∈ Finset.range j, K i) * a₀ ^ (∏ i ∈ Finset.range j, ρ i) ∧
      swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      have h1 : a₀ ^ (1 : ℝ) ≤ a₀ ^ θ := by
        rcases ha₀_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow one_ne_zero, Real.zero_rpow hpt.hθ.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpos ha₀_le_one (by simpa using hpt.hprod_ρ 0)
      refine ⟨by simp [twoLoopOrbitOf, a₀], ?_⟩
      simp only [twoLoopOrbitOf, Function.iterate_zero, id_eq, pow_zero, one_mul]
      have h2 : a₀ ≤ P * a₀ ^ θ := by
        calc a₀ = 1 * a₀ ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
          _ ≤ P * a₀ ^ θ := mul_le_mul hP_ge1 h1 (Real.rpow_nonneg ha₀_nn _) (by linarith)
      exact h2.trans hPa₀_le
    | succ j ih =>
      obtain ⟨hAj_le, hAj_cold⟩ := ih
      have hstep := hpt.hstep r j hAj_cold
      set Pj : ℝ := ∏ i ∈ Finset.range j, K i
      set Rj : ℝ := ∏ i ∈ Finset.range j, ρ i
      have hPj_ge1 : 1 ≤ Pj := hprod_K_ge1 j
      have hpow_step : (swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M)) ^ (ρ j) ≤
          Pj * a₀ ^ (Rj * ρ j) := by
        have h1 : (swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M)) ^ (ρ j) ≤
            (Pj * a₀ ^ Rj) ^ (ρ j) :=
          Real.rpow_le_rpow (hA_nn _ _) hAj_le (hpt.hρ_bounds j).1.le
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg ha₀_nn Rj), ← Real.rpow_mul ha₀_nn] at h1
        have hPj_pow : Pj ^ (ρ j) ≤ Pj := by
          have h := Real.rpow_le_rpow_of_exponent_le hPj_ge1 (hpt.hρ_bounds j).2
          rwa [Real.rpow_one] at h
        exact h1.trans (mul_le_mul_of_nonneg_right hPj_pow (Real.rpow_nonneg ha₀_nn _))
      have hbound : swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x (j + 1)) (2 ^ (j + 1) * M) ≤
          (∏ i ∈ Finset.range (j + 1), K i) * a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hKj_nn : 0 ≤ K j := by linarith [hpt.hK_ge_one j]
        have hmul := mul_le_mul_of_nonneg_left hpow_step hKj_nn
        have heq : K j * (Pj * a₀ ^ (Rj * ρ j)) = Pj * K j * a₀ ^ (Rj * ρ j) := by ring
        exact hstep.trans (hmul.trans_eq heq)
      have ha₀_pow_le : a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) ≤ a₀ ^ θ := by
        rcases ha₀_nn.eq_or_lt with h0 | hpos
        · have hR1_pos : 0 < ∏ i ∈ Finset.range (j + 1), ρ i :=
            Finset.prod_pos fun i _ ↦ (hpt.hρ_bounds i).1
          rw [← h0, Real.zero_rpow hR1_pos.ne', Real.zero_rpow hpt.hθ.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpos ha₀_le_one (hpt.hprod_ρ (j + 1))
      have hcold1 : swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x (j + 1)) (2 ^ (j + 1) * M) ≤
          1 / 80 := by
        have h1 : (∏ i ∈ Finset.range (j + 1), K i) * a₀ ^ (∏ i ∈ Finset.range (j + 1), ρ i) ≤
            P * a₀ ^ θ :=
          mul_le_mul (hpt.hprod_K (j + 1)) ha₀_pow_le (Real.rpow_nonneg ha₀_nn _) (by linarith)
        exact hbound.trans (h1.trans hPa₀_le)
      exact ⟨hbound, hcold1⟩
  exact fun j ↦ (hind j).2

/-- Single cold anchor `(y₀, M₀)` above `section5ThresholdOf` + ONE kernel-proved `68 A²`
doubling (`1/80 → 17/1600`) + repaired fixed-length RG step `GroundedSection5RGPolymerStep4D`
constructs a `GroundedSummableTwoLoopColdChain F` with `2 C₂ / y^{3/2} < κ_KP` discharged at
every step. -/
theorem groundedColdChain_of_single_anchor_and_rgStep (F : FaithfulGaugeCarrier G d)
    {β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ} {M₀ : ℕ}
    (hsec5 : GroundedSection5RGPolymerStep4D F β_uv₀ C_β C₂ C_bd κ_KP)
    (hM₀ : 1 ≤ M₀) (hcold₀ : swapDefect4D G F.wilsonPlaq y₀ M₀ ≤ 1 / 80)
    (hy₀_ge : section5ThresholdOf F β_uv₀ C_β C₂ C_bd κ_KP ≤ y₀) :
    Nonempty (GroundedSummableTwoLoopColdChain F) := by
  set c₁ : ℝ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := faithfulOneLoopSlope_pos_bridge F
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a : ℝ := c₁ * Real.log 2
  have ha : 0 < a := mul_pos hc₁ hlog2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hb : 0 < b := by positivity
  set B₀ : ℝ := section5ThresholdOf F β_uv₀ C_β C₂ C_bd κ_KP
  have hB₀_uv : β_uv₀ ≤ B₀ :=
    ((le_max_left β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB₀_c₁ : c₁ ≤ B₀ :=
    ((le_max_right β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB₀_one : 1 ≤ B₀ :=
    ((le_max_left 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₀_a2 : a / 2 ≤ B₀ :=
    ((le_max_right 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₀_sq : Real.sqrt (2 * C_β / a) < B₀ := by
    have h1 : Real.sqrt (2 * C_β / a) + 1 ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hB₀_kp : 2 * C₂ / κ_KP < B₀ := by
    have h1 : 2 * C₂ / κ_KP + 1 ≤ B₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hB₀_tail : (12800 * C_bd * C₂ / a) ^ 2 < B₀ := by
    have h1 : (12800 * C_bd * C₂ / a) ^ 2 + 1 ≤ B₀ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_one
  have hsqrt_B₀ : 12800 * C_bd * C₂ / a ≤ Real.sqrt B₀ := by
    rw [Real.le_sqrt (by have := hsec5.hCbd; have := hsec5.hC₂; positivity) hB₀_pos.le]
    exact hB₀_tail.le
  have hkp_ok : ∀ y : ℝ, B₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP := fun y hy ↦ by
    have hy_one : 1 ≤ y := hB₀_one.trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_one
    have hy_le_rpow : y ≤ y ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hy_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at h1
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hsec5.hC₂]) hy_pos hy_le_rpow
    have h2 : (2 * C₂) / y < κ_KP := by
      rw [div_lt_iff₀ hy_pos]
      have h3 : 2 * C₂ / κ_KP < y := lt_of_lt_of_le hB₀_kp hy
      have h4 := (div_lt_iff₀ hsec5.hκ).mp h3
      linarith
    exact lt_of_le_of_lt h1 h2
  have hrem_half : ∀ y : ℝ, B₀ ≤ y → C_β / y ^ 2 ≤ a / 2 := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB₀_one.trans hy)
    have hsq_lt : 2 * C_β / a < y ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * C_β / a)])
        (lt_of_lt_of_le hB₀_sq hy)
      rwa [Real.sq_sqrt (by have := hsec5.hCβ; positivity)] at h1
    have hmul : 2 * C_β < y ^ 2 * a := (div_lt_iff₀ ha).mp hsq_lt
    rw [div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htail_le : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) ≤
        3 / 1600 := by
    intro m
    have hfact :
        ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) =
        (2 * C_bd * C₂) *
          ∑ j ∈ Finset.range m, (1 : ℝ) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hfact]
    have hsum := sum_rpow_neg_three_halves_le (by positivity : (0 : ℝ) < a / 2) hB₀_a2 m
    have h1 : (2 * C_bd * C₂) * (6 / ((a / 2) * Real.sqrt B₀)) ≤ 3 / 1600 := by
      have heq : (2 * C_bd * C₂) * (6 / ((a / 2) * Real.sqrt B₀)) =
          (24 * C_bd * C₂) / (a * Real.sqrt B₀) := by
        field_simp [ha.ne', (Real.sqrt_pos.mpr hB₀_pos).ne']; ring
      rw [heq, div_le_iff₀ (mul_pos ha (Real.sqrt_pos.mpr hB₀_pos))]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_B₀ ha.le
      have hcancel : a * (12800 * C_bd * C₂ / a) = 12800 * C_bd * C₂ := mul_div_cancel₀ _ ha.ne'
      rw [hcancel] at hmul
      linarith
    exact (mul_le_mul_of_nonneg_left hsum
      (by have := hsec5.hCbd; have := hsec5.hC₂; positivity)).trans h1
  set M : ℕ := 2 * M₀
  have hM1 : 1 ≤ M := by omega
  have hcold_init : swapDefect4D G F.wilsonPlaq y₀ M ≤ 17 / 1600 := by
    have hdoub := swapDefect4D_double68_of_carrier F y₀ M₀ hcold₀
    have hsq : (swapDefect4D G F.wilsonPlaq y₀ M₀) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (swapDefect4D_nonneg_of_carrier F y₀ M₀) hcold₀ 2
    nlinarith
  let State : ℕ → Type := fun m ↦
    { y : ℝ // B₀ + (m : ℝ) * (a / 2) ≤ y ∧
        swapDefect4D G F.wilsonPlaq y (2 ^ m * M) ≤
          17 / 1600 +
            ∑ j ∈ Finset.range m, C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) }
  have hnext : ∀ (m : ℕ) (st : State m),
      { st' : State (m + 1) // |st'.1 - twoLoopStepOf F st.1| ≤ C_β / st.1 ^ 2 } := by
    intro m st
    have hm_nn : 0 ≤ (m : ℝ) * (a / 2) := mul_nonneg (Nat.cast_nonneg m) (by positivity)
    have hy_B₀ : B₀ ≤ st.1 := by linarith [st.2.1]
    have hy_pos : 0 < st.1 := lt_of_lt_of_le zero_lt_one (hB₀_one.trans hy_B₀)
    have hcold_m : swapDefect4D G F.wilsonPlaq st.1 (2 ^ m * M) ≤ 1 / 80 := by
      linarith [st.2.2, htail_le m]
    have hside : 1 ≤ 2 ^ m * M :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos m) (by omega)).ne'
    have hex :=
      hsec5.hstep (2 ^ m * M) st.1 hside (hB₀_uv.trans hy_B₀) (hkp_ok st.1 hy_B₀) hcold_m
    let y' : ℝ := Classical.choose hex
    have hy'_spec := Classical.choose_spec hex
    have hlo : twoLoopStepOf F st.1 - C_β / st.1 ^ 2 ≤ y' := by
      linarith [(abs_le.mp hy'_spec.1).1]
    have hT_eq : twoLoopStepOf F st.1 = st.1 + a + b / st.1 := rfl
    have hy'_ge : B₀ + ((m + 1 : ℕ) : ℝ) * (a / 2) ≤ y' := by
      push_cast; linarith [st.2.1, hT_eq, hrem_half st.1 hy_B₀, hlo, div_pos hb hy_pos]
    have hcold' : swapDefect4D G F.wilsonPlaq y' (2 ^ (m + 1) * M) ≤
        17 / 1600 + ∑ j ∈ Finset.range (m + 1),
          C_bd * ((2 * C₂) / (B₀ + (j : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) := by
      have hpow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [hpow, Finset.sum_range_succ]
      have hbase_pos : 0 < B₀ + (m : ℝ) * (a / 2) := by linarith
      have hrpow_le : (B₀ + (m : ℝ) * (a / 2)) ^ (3 / 2 : ℝ) ≤ st.1 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hbase_pos.le st.2.1 (by norm_num)
      have hterm_le : C_bd * ((2 * C₂) / st.1 ^ (3 / 2 : ℝ)) ≤
          C_bd * ((2 * C₂) / (B₀ + (m : ℝ) * (a / 2)) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by linarith [hsec5.hC₂])
            (Real.rpow_pos_of_pos hbase_pos _) hrpow_le) hsec5.hCbd
      linarith [hy'_spec.2, st.2.2, hterm_le]
    exact ⟨⟨y', hy'_ge, hcold'⟩, hy'_spec.1⟩
  let seq : (m : ℕ) → State m :=
    Nat.rec ⟨y₀, by simpa [B₀] using hy₀_ge, by simpa using hcold_init⟩
      (fun m st ↦ (hnext m st).1)
  have herr_sum : Summable (fun m : ℕ ↦ C_β / (seq m).1 ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
    have hp_sh : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg hsec5.hCβ (sq_nonneg _)) (fun m ↦ ?_)
      (hp_sh.mul_left (C_β / (a / 2) ^ 2))
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlin_pos : (0 : ℝ) < (a / 2) * ((m : ℝ) + 1) := by positivity
    have hlin_le : (a / 2) * ((m : ℝ) + 1) ≤ (seq m).1 := by linarith [(seq m).2.1, hB₀_a2]
    have hdiv := div_le_div_of_nonneg_left hsec5.hCβ (sq_pos_of_pos hlin_pos)
      (pow_le_pow_left₀ hlin_pos.le hlin_le 2)
    have heq : C_β / ((a / 2) * ((m : ℝ) + 1)) ^ 2 =
        (C_β / (a / 2) ^ 2) * (1 / ((m : ℝ) + 1) ^ 2) := by
      rw [mul_pow]; field_simp [(by positivity : (a / 2) ≠ 0), hm1_pos.ne']
    rwa [heq] at hdiv
  exact ⟨GroundedSummableTwoLoopColdChain.ofAllRungs F M hM1
    (fun m ↦ (seq m).1) (fun m ↦ C_β / (seq m).1 ^ 2) herr_sum
    (fun m ↦ by
      have hm_nn : 0 ≤ (m : ℝ) * (a / 2) := mul_nonneg (Nat.cast_nonneg m) (by positivity)
      linarith [(seq m).2.1, hB₀_c₁])
    (fun m ↦ by linarith [(seq m).2.2, htail_le m])
    (fun m ↦ (hnext m (seq m)).2)⟩

/-- Every constructor of `Wall1GroundedColdRoute4D F` yields a
`GroundedSummableTwoLoopColdChain F`. -/
theorem groundedColdChain_of_wall1 (F : FaithfulGaugeCarrier G d)
    (hW1 : Wall1GroundedColdRoute4D F) :
    Nonempty (GroundedSummableTwoLoopColdChain F) := by
  have hc₁ : 0 < faithfulOneLoopSlope F := faithfulOneLoopSlope_pos_bridge F
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc₁ hlog2
  have hchain_of_orbit : ∀ {M : ℕ} {x : ℝ}, 1 ≤ M → 0 < x →
      (∀ j : ℕ, swapDefect4D G F.wilsonPlaq (twoLoopOrbitOf F x j) (2 ^ j * M) ≤ 1 / 80) →
      Nonempty (GroundedSummableTwoLoopColdChain F) := by
    intro M x hM hx horb
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (faithfulOneLoopSlope F / (faithfulOneLoopSlope F * Real.log 2))
    refine ⟨{
      M := M
      hM := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
      y := fun m ↦ twoLoopOrbitOf F x m
      err := fun _ ↦ 0
      herr_sum := summable_zero
      hy_ge := eventually_atTop.mpr ⟨j₀, fun m hm ↦ by
        have hmR : (j₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : faithfulOneLoopSlope F < (j₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2) :=
          (div_lt_iff₀ ha).mp hj₀
        have h2 := mul_le_mul_of_nonneg_right hmR ha.le
        linarith [twoLoopOrbitOf_ge_linear F hx m]⟩
      hstep := Eventually.of_forall fun m ↦ by
        rw [twoLoopOrbitOf_succ, sub_self, abs_zero]
      hcold := Eventually.of_forall horb
    }⟩
  rcases hW1 with
    ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, y₀, M₀, hM₀, hcold₀, hanchor, hsec5⟩ |
    ⟨β_uv₀, C_β, C₂, C_bd, κ_KP, β, M₀, k_cross, hM₀, hcold₀, hwin, hcross, hsec5⟩ |
    ⟨x, θ, P, M₀, ρ, K, hpt⟩ |
    ⟨M, x, hM, hx, horb⟩ |
    hch
  · exact groundedColdChain_of_single_anchor_and_rgStep F hsec5 hM₀ hcold₀ hanchor
  · have hwalk : ∀ j ≤ k_cross, swapDefect4D G F.wilsonPlaq (β j) (2 ^ j * M₀) ≤ 1 / 80 := by
      intro j
      induction j with
      | zero => intro _; simpa using hcold₀
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hdoub := swapDefect4D_double68_of_carrier F (β j) (2 ^ j * M₀) hprev
        have hsq : (swapDefect4D G F.wilsonPlaq (β j) (2 ^ j * M₀)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (swapDefect4D_nonneg_of_carrier F _ _) hprev 2
        have hpow : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by rw [pow_succ]; ring
        have hdrop : swapDefect4D G F.wilsonPlaq (β j) (2 ^ (j + 1) * M₀) ≤ 17 / 1600 := by
          rw [hpow]; nlinarith [hdoub, hsq]
        have hinc := (abs_le.mp (hwin j (Nat.lt_of_succ_le hj))).2
        linarith
    exact groundedColdChain_of_single_anchor_and_rgStep F hsec5
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos k_cross) (by omega)).ne')
      (hwalk k_cross le_rfl) hcross
  · obtain ⟨r, hr⟩ := coldOrbit_of_grounded_power_tolerant_step F hpt
    exact hchain_of_orbit
      (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_pos (pow_pos two_pos r) (Nat.lt_of_lt_of_le Nat.zero_lt_one hpt.hM₀)).ne')
      hpt.hx hr
  · exact hchain_of_orbit hM hx horb
  · exact hch

end RepairedWall1ToColdChain

/-! ## Section 3. Direct Weld to Transmutation, `(UNB)`, and `ClayCompleteYangMills4D G L` -/

section DirectClayCompleteWeld

/-- Direct bridge from any `GroundedSummableTwoLoopColdChain F` into Aperanton's
`exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps`, `UnboundedCold`, and a cold
`faithfulTwoLoopBetaSchedule`. -/
theorem transmutation_and_unboundedCold_of_groundedColdChain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (ch : GroundedSummableTwoLoopColdChain F) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    (∃ I_lim : ℝ, Tendsto (twoLoopRGInvariant F ch.y) atTop (𝓝 I_lim)) ∧
    Tendsto ch.y atTop atTop ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          ch.y m / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf ch.M m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf ch.M m))))
        atTop (𝓝 0)) ∧
    (∃ (m₀ : ℕ) (β₀ : ℝ) (δβ : ℕ → ℝ),
      2 * faithfulOneLoopSlope F ≤ β₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) ∧
      Tendsto δβ atTop (𝓝 0) ∧
      ∀ m : ℕ,
        swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₀ δβ m)
          (dyadicConfBase (dyadicConfBase ch.M m₀) m) ≤ 1 / 80) := by
  have hstep' : ∀ᶠ m : ℕ in atTop,
      |ch.y (m + 1) - ch.y m - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / ch.y m| ≤ ch.err m :=
    ch.hstep.mono fun m hm ↦ by rwa [← sub_twoLoopStepOf_eq F]
  obtain ⟨hI, hy_top, hΛ_uniq⟩ :=
    exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F hℓ ch.hM ch.y ch.err
      ch.hy_ge hstep' ch.herr_sum
  have hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    obtain ⟨m, hmB, hmc⟩ := ((hy_top.eventually_ge_atTop B).and ch.hcold).exists
    exact ⟨ch.y m, hmB, dyadicConfBase ch.M m, dyadicConfBase_pos ch.hM m, hmc⟩
  have hΛ_copy := hΛ_uniq
  obtain ⟨Λ, ⟨hΛ_pos, hasymp⟩, -⟩ := hΛ_copy
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, -, -, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F hℓ ch.hM hΛ_pos ch.y hasymp ch.hcold
  exact ⟨hunb, hI, hy_top, hΛ_uniq, ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, hcold_sc⟩⟩

/-- Direct weld: any `GroundedSummableTwoLoopColdChain F_sc` + Layer 2A span + Layer 3B
cluster-free identity cover yields `UnboundedCold`, unique transmuted `Λ > 0`,
`GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`, and
`ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem clayComplete4D_of_groundedColdChain
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (ch : GroundedSummableTwoLoopColdChain F_sc)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          ch.y m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf ch.M m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf ch.M m))))
        atTop (𝓝 0)) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨hunbF, _, _, hΛ_uniq, _⟩ :=
    transmutation_and_unboundedCold_of_groundedColdChain F_sc hℓ ch
  have hunbL : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    rwa [← hplaq]
  have hΛ_copy := hΛ_uniq
  obtain ⟨Λ, ⟨hΛ_pos, hasymp⟩, -⟩ := hΛ_copy
  have : NeZero ch.M := ⟨ch.hM.ne'⟩
  obtain ⟨hgnd, hclay, hfaith⟩ :=
    clayComplete4D_of_coldTwoLoopAsymptotic_schedule L F_sc hplaq hcR hℓ hΛ_pos ch.y hasymp
      ch.hcold hlayer2A_span hlayer3B_cf
  exact ⟨hunbL, hΛ_uniq, hgnd, hclay, hfaith⟩

/-- One-line direct entry point for the exact all-rung fields of
`TwoWallsToClayMillennium4D.SummableTwoLoopColdChain` (no cyclic imports). -/
theorem clayComplete4D_of_exact_repaired_wall1_chain
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} (hM : 1 ≤ M) (y err : ℕ → ℝ) (herr_sum : Summable err)
    (hy_ge : ∀ m : ℕ, faithfulOneLoopSlope F_sc ≤ y m)
    (hcold : ∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq (y m) (2 ^ m * M) ≤ 1 / 80)
    (hstep : ∀ m : ℕ, |y (m + 1) - twoLoopStepOf F_sc (y m)| ≤ err m)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          y m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M m))))
        atTop (𝓝 0)) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  clayComplete4D_of_groundedColdChain L F_sc hplaq hcR hℓ
    (GroundedSummableTwoLoopColdChain.ofAllRungs F_sc M hM y err herr_sum hy_ge hcold hstep)
    hlayer2A_span hlayer3B_cf

/-- **HEADLINE BRIDGE THEOREM (`clayComplete4D_of_repaired_wall1`).**
Any of the five routes in the repaired Wall 1 (`Wall1GroundedColdRoute4D F_sc`) plus Layer 2A span
and Layer 3B cluster-free identity cover feeds directly into the repository's full Clay-complete
finish line (`UnboundedCold`, unique transmuted scale `Λ > 0`, `GroundedYangMills4D G L`,
`ClayCompleteYangMills4D G L`, and `ClayCompleteFaithfulYangMills4D G F_faith`). -/
theorem clayComplete4D_of_repaired_wall1
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hWall1 : Wall1GroundedColdRoute4D F_sc)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ (M : ℕ) (y : ℕ → ℝ), 0 < M ∧
      ∃! Λ : ℝ, 0 < Λ ∧
        Tendsto
          (fun m : ℕ ↦
            y m / F_sc.c_R -
              (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M m)) -
              (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
                Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M m))))
          atTop (𝓝 0)) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨ch⟩ := groundedColdChain_of_wall1 F_sc hWall1
  obtain ⟨hunb, hΛ, hgnd, hclay, hfaith⟩ :=
    clayComplete4D_of_groundedColdChain L F_sc hplaq hcR hℓ ch hlayer2A_span hlayer3B_cf
  exact ⟨hunb, ⟨ch.M, ch.y, ch.hM, hΛ⟩, hgnd, hclay, hfaith⟩

/-- **DIRECT LAST-COLD WELD (`clayComplete4D_of_lastCold_and_repaired_rgStep`).**
When `dyadicLastColdSchedule G L M₀` enters above the active-Kotecký–Preiss UV threshold at a
single anchor index `m_anchor` and satisfies the repaired Section 5 two-loop step
`|L(m + 1) - twoLoopStepOf F_sc (L m)| ≤ C_β / (L m)²` whenever `β_uv₀ ≤ L m` and
`2 C₂ / (L m)^{3/2} < κ_KP`, it feeds directly into
`unboundedCold_and_transmutation_of_lastCold_summable_steps` and
`clayComplete4D_of_lastCold_forward_twoLoop_summable_steps` from
`Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D`. -/
theorem clayComplete4D_of_lastCold_and_repaired_rgStep
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv₀ C_β C₂ κ_KP : ℝ} {m_anchor : ℕ}
    (hCβ : 0 ≤ C_β) (hC₂ : 0 ≤ C₂) (hκ : 0 < κ_KP)
    (hanchor :
      let c₁ := faithfulOneLoopSlope F_sc
      let a := c₁ * Real.log 2
      max (max (max β_uv₀ c₁) (max 1 (a / 2)))
          (max (Real.sqrt (2 * C_β / a) + 1) (2 * C₂ / κ_KP + 1)) ≤
        dyadicLastColdSchedule G L M₀ m_anchor)
    (hstep_lc : ∀ m : ℕ, m_anchor ≤ m →
      β_uv₀ ≤ dyadicLastColdSchedule G L M₀ m →
      (2 * C₂) / (dyadicLastColdSchedule G L M₀ m) ^ (3 / 2 : ℝ) < κ_KP →
      |dyadicLastColdSchedule G L M₀ (m + 1) -
        twoLoopStepOf F_sc (dyadicLastColdSchedule G L M₀ m)| ≤
          C_β / (dyadicLastColdSchedule G L M₀ m) ^ 2)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0)) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  set c₁ : ℝ := faithfulOneLoopSlope F_sc
  have hc₁ : 0 < c₁ := faithfulOneLoopSlope_pos_bridge F_sc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set a : ℝ := c₁ * Real.log 2
  have ha : 0 < a := mul_pos hc₁ hlog2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hb : 0 < b := by positivity
  set B_lc : ℝ :=
    max (max (max β_uv₀ c₁) (max 1 (a / 2)))
        (max (Real.sqrt (2 * C_β / a) + 1) (2 * C₂ / κ_KP + 1))
  have hB_uv : β_uv₀ ≤ B_lc :=
    ((le_max_left β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB_c₁ : c₁ ≤ B_lc :=
    ((le_max_right β_uv₀ c₁).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB_one : 1 ≤ B_lc :=
    ((le_max_left 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB_a2 : a / 2 ≤ B_lc :=
    ((le_max_right 1 (a / 2)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB_sq : Real.sqrt (2 * C_β / a) < B_lc := by
    have h1 : Real.sqrt (2 * C_β / a) + 1 ≤ B_lc := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hB_kp : 2 * C₂ / κ_KP < B_lc := by
    have h1 : 2 * C₂ / κ_KP + 1 ≤ B_lc := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hkp_ok : ∀ y : ℝ, B_lc ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP := fun y hy ↦ by
    have hy_one : 1 ≤ y := hB_one.trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_one
    have hy_rpow : y ≤ y ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hy_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at h1
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith) hy_pos hy_rpow
    have h2 : (2 * C₂) / y < κ_KP := by
      rw [div_lt_iff₀ hy_pos]
      have h3 := (div_lt_iff₀ hκ).mp (lt_of_lt_of_le hB_kp hy)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hrem_half : ∀ y : ℝ, B_lc ≤ y → C_β / y ^ 2 ≤ a / 2 := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB_one.trans hy)
    have hsq_lt : 2 * C_β / a < y ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * C_β / a)])
        (lt_of_lt_of_le hB_sq hy)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : 2 * C_β < y ^ 2 * a := (div_lt_iff₀ ha).mp hsq_lt
    rw [div_le_div_iff₀ (sq_pos_of_pos hy_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hgrow : ∀ k : ℕ,
      B_lc + (k : ℝ) * (a / 2) ≤ dyadicLastColdSchedule G L M₀ (m_anchor + k) := by
    intro k
    induction k with
    | zero => simpa [B_lc, c₁, a] using hanchor
    | succ k ih =>
      set y := dyadicLastColdSchedule G L M₀ (m_anchor + k)
      have hy_B : B_lc ≤ y := by
        have hnn : 0 ≤ (k : ℝ) * (a / 2) := mul_nonneg (Nat.cast_nonneg k) (by positivity)
        linarith
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hB_one.trans hy_B)
      have hst := hstep_lc (m_anchor + k) (Nat.le_add_right m_anchor k) (hB_uv.trans hy_B)
        (hkp_ok y hy_B)
      have hlo : twoLoopStepOf F_sc y - C_β / y ^ 2 ≤
          dyadicLastColdSchedule G L M₀ (m_anchor + k + 1) := by
        linarith [(abs_le.mp hst).1]
      have hT : twoLoopStepOf F_sc y = y + a + b / y := rfl
      have hidx : m_anchor + (k + 1) = m_anchor + k + 1 := by omega
      rw [hidx]; push_cast
      linarith [hrem_half y hy_B, div_pos hb hy_pos]
  let err : ℕ → ℝ := fun m ↦
    if m_anchor ≤ m then C_β / (dyadicLastColdSchedule G L M₀ m) ^ 2 else 0
  have hsum : Summable err := by
    rw [← summable_nat_add_iff m_anchor]
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)
    have hp_sh : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp
    refine Summable.of_nonneg_of_le
      (fun k ↦ by dsimp [err]; split_ifs <;> positivity)
      (fun k ↦ ?_) (hp_sh.mul_left (C_β / (a / 2) ^ 2))
    have hge : m_anchor ≤ k + m_anchor := Nat.le_add_left m_anchor k
    dsimp [err]
    simp only [hge, ↓reduceIte]
    rw [Nat.add_comm k m_anchor]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlin_pos : (0 : ℝ) < (a / 2) * ((k : ℝ) + 1) := by positivity
    have hlin_le : (a / 2) * ((k : ℝ) + 1) ≤ dyadicLastColdSchedule G L M₀ (m_anchor + k) := by
      linarith [hgrow k, hB_a2]
    have hdiv := div_le_div_of_nonneg_left hCβ (sq_pos_of_pos hlin_pos)
      (pow_le_pow_left₀ hlin_pos.le hlin_le 2)
    have heq : C_β / ((a / 2) * ((k : ℝ) + 1)) ^ 2 =
        (C_β / (a / 2) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [mul_pow]; field_simp [(by positivity : (a / 2) ≠ 0), hk1_pos.ne']
    rwa [heq] at hdiv
  have hfloor : ∀ᶠ m : ℕ in atTop,
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m :=
    eventually_atTop.mpr ⟨m_anchor, fun m hm ↦ by
      have hm_eq : m_anchor + (m - m_anchor) = m := Nat.add_sub_of_le hm
      have h1 := hgrow (m - m_anchor)
      rw [hm_eq] at h1
      have hnn : 0 ≤ ((m - m_anchor : ℕ) : ℝ) * (a / 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by positivity)
      linarith [hB_c₁]⟩
  have hstep_ev : ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m :=
    eventually_atTop.mpr ⟨m_anchor, fun m hm ↦ by
      have hm_eq : m_anchor + (m - m_anchor) = m := Nat.add_sub_of_le hm
      have h1 := hgrow (m - m_anchor)
      rw [hm_eq] at h1
      have hnn : 0 ≤ ((m - m_anchor : ℕ) : ℝ) * (a / 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by positivity)
      have hy_B : B_lc ≤ dyadicLastColdSchedule G L M₀ m := by linarith
      have hst := hstep_lc m hm (hB_uv.trans hy_B) (hkp_ok _ hy_B)
      rw [sub_twoLoopStepOf_eq F_sc] at hst
      dsimp [err]
      simpa only [hm, ↓reduceIte] using hst⟩
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨hunb, hΛ⟩ :=
    unboundedCold_and_transmutation_of_lastCold_summable_steps L F_sc hℓ hM₀ err hsum
      hfloor hstep_ev
  obtain ⟨hgnd, hclay, hfaith⟩ :=
    clayComplete4D_of_lastCold_forward_twoLoop_summable_steps L F_sc hplaq hcR hℓ err hsum
      hfloor hstep_ev hlayer2A_span hlayer3B_cf
  exact ⟨hunb, hΛ, hgnd, hclay, hfaith⟩

end DirectClayCompleteWeld

/-! ## Section 4. Kill-Switch Control (Separating Repaired Wall 1 from Terminal-Hot Models) -/

section KillSwitch

/-- Any model with a finite terminal hot cutoff `β_c` (such as 4D compact `U(1)` above its
deconfining transition) refutes `Wall1GroundedColdRoute4D F` outright. -/
theorem not_wall1Grounded_of_terminal_hot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β_c : ℝ}
    (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < swapDefect4D G F.wilsonPlaq β N) :
    ¬ Wall1GroundedColdRoute4D F := by
  intro hW1
  obtain ⟨ch⟩ := groundedColdChain_of_wall1 F hW1
  obtain ⟨hunb, -⟩ := transmutation_and_unboundedCold_of_groundedColdChain F one_pos ch
  obtain ⟨β, hβ, N, hN, hcold⟩ := hunb β_c
  exact not_le.mpr (hhot β hβ N hN) hcold

end KillSwitch

end

end Aperanton.RepairedWall1ClayCompleteBridge4D
