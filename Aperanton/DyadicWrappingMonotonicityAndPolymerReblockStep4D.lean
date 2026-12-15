/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D

/-!
# Dyadic Wrapping Envelope Monotonicity, Explicit `M_wrap` Cutoff Threshold, Two-Channel
`(c_rect, Φ_loc)` RG Invariance, and `DyadicGradedTower` Step Assembly (`DWPR1`–`DWPR4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 45
(staked at `f774e28fa5` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`DWPR1` (`dyadicWrapEnvelope`, `sixteen_mul_exp_neg_four_lt_one`,
   `dyadicWrapEnvelope_antitone_of_four_le`, `quartic_mul_exp_neg_le_inv_side`,
   `exists_dyadic_wrapping_side_threshold`):**
   Proves `16 * Real.exp (-4) < 1` and proves that whenever `0 < α` and `4 ≤ α * (M₀ : ℝ)`, the
   4D torus wrapping envelope `dyadicWrapEnvelope α M₀ j := (2 ^ j * M₀) ^ 4 * exp(-α * 2 ^ j * M₀)`
   is **strictly geometric-antitone in `j : ℕ`** (`dyadicWrapEnvelope α M₀ (j + 1) ≤
   (16 * exp(-4)) * dyadicWrapEnvelope α M₀ j ≤ dyadicWrapEnvelope α M₀ 0`). Using the elementary
   5th-order bound `((α * x) / 5) ^ 5 ≤ exp(α * x)` (`⟹ x ^ 4 * exp(-α * x) ≤ (5 / α) ^ 5 / x`),
   proves **unconditionally** for any `κ > 0`, `B_banach ≥ 0`, and `η_cap > 0` the existence of a
   finite side threshold `M_wrap : ℕ` above which **every** level `j : ℕ` of `DyadicGradedTower`
   satisfies `|Site4D (boxHalf4D (2 ^ j * M₀))| * B_banach * exp(-(κ / 2) * (2 ^ j * M₀)) ≤ η_cap`
   and `|Site4D (boxFull4D (2 ^ j * M₀))| * B_banach * exp(-(κ / 2) * (2 ^ j * M₀)) ≤ 2 * η_cap`
   simultaneously!
2. **`DWPR2` (`symanzikRect_and_patch_twoChannel_contraction`,
   `detRem3_wrapping_and_short_split`):**
   Proves the scale-invariant two-channel RG tube contraction law keeping `|c'_rect| ≤ C_rect` and
   `|Φ'_loc p| ≤ B_Φ` across arbitrarily many downward steps above `β_target`, and proves exact
   conservation splitting `CTLD1`'s `detRem3Polymer K N_ord` at span threshold `L_wrap` into
   short polymers (`torusSpan4D Nc X < L_wrap`) plus wrapping remainder bounded by
   `|Site4D Nc| * B_rem3 * exp(-(κ / 2) * L_wrap)`.
3. **`DWPR3` (`dyadicGradedTower_step_from_level_mayer`):**
   Assembles a complete `DyadicGradedTower` downward step (`W → W'` across all `j : ℕ`,
   `2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) → 2 ^ j * M₀`) from `DWPR1` + `DWPR2` + `SSCP3c`
   (`cellCustom_mayer_smoothed_step_and_gradedBudget`), automatically deriving `η'_w ≤ 1 / 2560`
   across all `j : ℕ` whenever `M₀ ≥ M_wrap`!
4. **`DWPR4` (`faithful_derivedWrapping_and_betaIndexed_unboundedCold`):**
   Eliminates `η'_w ≤ 1 / 2560` as an assumed per-step ceiling in `SSCP4c` by choosing
   `M₀ = max M_min (max M_wrap (max N_min 1))` via `DWPR1b`
   (`exists_dyadic_wrapping_side_threshold`), closing `UnboundedCold` across
   `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac
   included, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`).

## Classical tools (`W = 0`)

Exponential Taylor domination, Combes–Thomas polymer tail bounds, and Banach contraction on
renormalization tubes carry `W = 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  In `DWPR3` and `DWPR4` the small-field (`Λ = ∅`)
action match into `(β'_eff, c'_rect, Φ'_loc, R'_wrap)` with the Banach wrapping constant
`B_banach` and the Poincaré lower bound `γ₀ > 0` of `dressedCutMidBoltzmann4D` on the crossover
`[β_floor, β_target]` are hypotheses.  Per `Reading Log §62.41 (2)`, an unconstrained
`∀ Φ, ‖Φ‖_∞ ≤ B_Φ` window Poincaré hypothesis hits the mixed-action bulk line once `B_Φ ≳ 3.6`,
so `DWPR4` has content only below that threshold or when scoped to reachable exit-tube records.

## Origin

A text of the working directory of 2026-11-26, the second of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`,
file `DyadicWrappingMonotonicityAndPolymerReblockStep4D.lean`.  As found it did not compile (6
errors on the repaired text below it).  The repairs of 2026-12-14: ONE STATEMENT IS COMPLETED,
that of `exists_dyadic_wrapping_side_threshold`, which did not elaborate as found (the count of
the sites of a box of side `2 ^ j * M₀` asks the side to be nonzero): the instance binder
`[NeZero M₀]` stands after `∀ (M₀ : ℕ)`.  The other repairs are in proof bodies (the scripts
`chain2_fix1.cjs`, `chain2_fix2.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`).
-/

set_option autoImplicit false

namespace Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`DWPR1`): Dyadic Wrapping Monotonicity & Explicit `M_wrap` Cutoff Threshold -/

section DWPR1

/-- 4D dyadic torus wrapping envelope `(2 ^ j * M₀) ^ 4 * exp(-α * (2 ^ j * M₀))` at level `j`. -/
def dyadicWrapEnvelope (α : ℝ) (M₀ j : ℕ) : ℝ :=
  (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ))

/-- **`DWPR1a-1` (`sixteen_mul_exp_neg_four_lt_one`):**
    Strict numerical contraction factor `16 * exp(-4) < 1` governing `2 * L` vs `L` 4D wrapping
    tails once `α * L ≥ 4`. -/
theorem sixteen_mul_exp_neg_four_lt_one :
    16 * Real.exp (-4 : ℝ) < 1 := by
  have he_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have he4 : (16 : ℝ) < Real.exp 4 := by
    have hpow : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) he_half 8
    have hexp4 : (Real.exp (1 / 2 : ℝ)) ^ 8 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    norm_num at hpow
    linarith
  have hmul := mul_lt_mul_of_pos_right he4 (Real.exp_pos (-4 : ℝ))
  have h1 : Real.exp 4 * Real.exp (-4 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  linarith

/-- **`DWPR1a-2` (`dyadicWrapEnvelope_antitone_of_four_le`):**
    Whenever `0 ≤ α` and `4 ≤ α * (M₀ : ℝ)`, `dyadicWrapEnvelope α M₀` contracts at every dyadic
    step by `16 * exp(-4) < 1` and is bounded across **all** `j : ℕ` by its `j = 0` value
    `(M₀ : ℝ) ^ 4 * exp(-α * (M₀ : ℝ))`. -/
theorem dyadicWrapEnvelope_antitone_of_four_le
    {α : ℝ} {M₀ : ℕ} (_hα : 0 ≤ α) (hM₀ : 4 ≤ α * (M₀ : ℝ)) :
    (∀ j : ℕ,
      dyadicWrapEnvelope α M₀ (j + 1) ≤ (16 * Real.exp (-4 : ℝ)) * dyadicWrapEnvelope α M₀ j) ∧
    (∀ j : ℕ, dyadicWrapEnvelope α M₀ j ≤ (M₀ : ℝ) ^ 4 * Real.exp (-α * (M₀ : ℝ))) := by
  have hstep : ∀ j : ℕ,
      dyadicWrapEnvelope α M₀ (j + 1) ≤
        (16 * Real.exp (-4 : ℝ)) * dyadicWrapEnvelope α M₀ j := fun j ↦ by
    unfold dyadicWrapEnvelope
    have hcast_succ : ((2 ^ (j + 1) * M₀ : ℕ) : ℝ) = 2 * ((2 ^ j * M₀ : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hα_lj : 4 ≤ α * ((2 ^ j * M₀ : ℕ) : ℝ) := by
      have hm : ((2 ^ j * M₀ : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * (M₀ : ℝ) := by push_cast; ring
      rw [hm]
      calc (4 : ℝ) = 1 * 4 := by ring
        _ ≤ ((2 ^ j : ℕ) : ℝ) * (α * (M₀ : ℝ)) :=
            mul_le_mul hpow_ge1 hM₀ (by norm_num) (by linarith)
        _ = α * (((2 ^ j : ℕ) : ℝ) * (M₀ : ℝ)) := by ring
    have hexp_le : Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)) ≤ Real.exp (-4 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hcast_succ]
    have hsplit_exp : Real.exp (-α * (2 * ((2 ^ j * M₀ : ℕ) : ℝ))) =
        Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)) * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow4 : (2 * ((2 ^ j * M₀ : ℕ) : ℝ)) ^ 4 = 16 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) := by ring
    rw [hpow4, hsplit_exp]
    have hbase_nn : 0 ≤ (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) *
        Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (Real.exp_pos _).le
    calc 16 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) *
            (Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)) * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ)))
        = (16 * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ))) *
            ((((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ))) := by ring
      _ ≤ (16 * Real.exp (-4 : ℝ)) *
            ((((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * Real.exp (-α * ((2 ^ j * M₀ : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hbase_nn
  have hlt1 : 16 * Real.exp (-4 : ℝ) < 1 := sixteen_mul_exp_neg_four_lt_one
  refine ⟨hstep, fun j ↦ ?_⟩
  induction j with
  | zero =>
      unfold dyadicWrapEnvelope
      simp
  | succ j ih =>
      have hbase_nn : 0 ≤ dyadicWrapEnvelope α M₀ j := by
        unfold dyadicWrapEnvelope
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (Real.exp_pos _).le
      calc dyadicWrapEnvelope α M₀ (j + 1)
          ≤ (16 * Real.exp (-4 : ℝ)) * dyadicWrapEnvelope α M₀ j := hstep j
        _ ≤ 1 * dyadicWrapEnvelope α M₀ j :=
            mul_le_mul_of_nonneg_right hlt1.le hbase_nn
        _ = dyadicWrapEnvelope α M₀ j := one_mul _
        _ ≤ (M₀ : ℝ) ^ 4 * Real.exp (-α * (M₀ : ℝ)) := ih

/-- **`DWPR1b-1` (`quartic_mul_exp_neg_le_inv_side`):**
    Elementary 5th-power Taylor bound `x ^ 4 * exp(-α * x) ≤ (5 / α) ^ 5 / x` for all `α > 0` and
    `x > 0` (via `((α * x) / 5) ^ 5 ≤ (exp((α * x) / 5)) ^ 5 = exp(α * x)`). -/
theorem quartic_mul_exp_neg_le_inv_side
    {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    x ^ 4 * Real.exp (-α * x) ≤ (5 / α) ^ 5 / x := by
  let u : ℝ := α * x / 5
  have hu_pos : 0 < u := div_pos (mul_pos hα hx) (by norm_num)
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow5 : u ^ 5 ≤ Real.exp (α * x) := by
    calc u ^ 5 ≤ (Real.exp u) ^ 5 := pow_le_pow_left₀ hu_pos.le hu_le_exp 5
      _ = Real.exp ((5 : ℕ) * u) := (Real.exp_nat_mul u 5).symm
      _ = Real.exp (α * x) := by dsimp [u]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hpow5 (Real.exp_pos (-α * x)).le
  have hexp1 : Real.exp (α * x) * Real.exp (-α * x) = 1 := by
    rw [← Real.exp_add, show α * x + -α * x = 0 by ring, Real.exp_zero]
  rw [hexp1] at hmul
  have hc_pos : 0 < (α / 5) ^ 5 * x := by positivity
  have hrew : u ^ 5 * Real.exp (-α * x) = ((α / 5) ^ 5 * x) * (x ^ 4 * Real.exp (-α * x)) := by
    dsimp [u]; ring
  rw [hrew] at hmul
  have hdiv : x ^ 4 * Real.exp (-α * x) ≤ 1 / ((α / 5) ^ 5 * x) := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact hmul
  refine hdiv.trans_eq ?_
  field_simp [hα.ne', hx.ne']

local instance instNeZeroTwoPowMul_dwpr1 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

/-- **`DWPR1b-2` (`exists_dyadic_wrapping_side_threshold`):**
    Unconditional existence of a finite torus side threshold `M_wrap : ℕ` (`0 < M_wrap`) for any
    Combes–Thomas rate `κ > 0`, Banach norm bound `B_banach ≥ 0`, and target wrapping ceiling
    `η_cap > 0` (`e.g. η_cap = 1 / 2560`) above which **every** dyadic level `2 ^ j * M₀` (`j : ℕ`,
    `M₀ ≥ M_wrap`) simultaneously satisfies:
    1. `(Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
        exp(-(κ / 2) * (2 ^ j * M₀)) ≤ η_cap`;
    2. `(Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
        exp(-(κ / 2) * (2 ^ j * M₀)) ≤ 2 * η_cap`. -/
theorem exists_dyadic_wrapping_side_threshold
    {κ B_banach η_cap : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B_banach) (hη : 0 < η_cap) :
    ∃ M_wrap : ℕ, 0 < M_wrap ∧ 4 ≤ (κ / 2) * (M_wrap : ℝ) ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_wrap ≤ M₀ → ∀ j : ℕ,
        (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
            Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) ≤ η_cap ∧
        (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
            Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) ≤ 2 * η_cap := by
  let α : ℝ := κ / 2
  have hα : 0 < α := half_pos hκ
  let R_req : ℝ := max (4 / α) (8 * B_banach * (5 / α) ^ 5 / η_cap)
  let M_wrap : ℕ := Nat.ceil R_req + 1
  have hMw_pos : 0 < M_wrap := Nat.succ_pos _
  have hMw_ge_R : R_req ≤ (M_wrap : ℝ) := by
    have h1 : R_req ≤ (Nat.ceil R_req : ℝ) := Nat.le_ceil R_req
    dsimp [M_wrap]; push_cast; linarith
  have h4_le_Mw : 4 ≤ α * (M_wrap : ℝ) := by
    have h1 : 4 / α ≤ (M_wrap : ℝ) := (le_max_left _ _).trans hMw_ge_R
    rw [mul_comm]; exact (div_le_iff₀ hα).mp h1
  refine ⟨M_wrap, hMw_pos, h4_le_Mw, fun M₀ _ hM₀_ge j ↦ ?_⟩
  have hM₀_pos_nat : 0 < M₀ := lt_of_lt_of_le hMw_pos hM₀_ge
  have : NeZero M₀ := ⟨Nat.pos_iff_ne_zero.mp hM₀_pos_nat⟩
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos_nat
  have hM₀_ge_Mw : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge
  have hM₀_ge_R : R_req ≤ (M₀ : ℝ) := hMw_ge_R.trans hM₀_ge_Mw
  have h4_le_M₀ : 4 ≤ α * (M₀ : ℝ) :=
    h4_le_Mw.trans (mul_le_mul_of_nonneg_left hM₀_ge_Mw hα.le)
  -- Express `|Site4D (boxHalf4D L)| = 8 * L ^ 4` and `|Site4D (boxFull4D L)| = 16 * L ^ 4`.
  have hcard_half : ∀ L : ℕ, [NeZero L] →
      (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    intro L _
    have hpi : Fintype.card (Site4D (boxHalf4D L)) =
        ∏ μ : Fin 4, Fintype.card (ZMod (boxHalf4D L μ)) := Fintype.card_pi
    rw [hpi, Fin.prod_univ_four]
    have h0 : Fintype.card (ZMod (boxHalf4D L 0)) = L := ZMod.card L
    have h1 : Fintype.card (ZMod (boxHalf4D L 1)) = 2 * L := ZMod.card (2 * L)
    have h2 : Fintype.card (ZMod (boxHalf4D L 2)) = 2 * L := ZMod.card (2 * L)
    have h3 : Fintype.card (ZMod (boxHalf4D L 3)) = 2 * L := ZMod.card (2 * L)
    rw [h0, h1, h2, h3]
    push_cast; ring
  have hcard_full : ∀ L : ℕ, [NeZero L] →
      (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    intro L _
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hcard_half L]
    ring
  -- Bound at `j = 0` (`M₀`), then transfer to arbitrary `j` via `DWPR1a-2`!
  have henv_j_le_0 : dyadicWrapEnvelope α M₀ j ≤ (M₀ : ℝ) ^ 4 * Real.exp (-α * (M₀ : ℝ)) :=
    (dyadicWrapEnvelope_antitone_of_four_le hα.le h4_le_M₀).2 j
  have hbase_le : 8 * B_banach * ((M₀ : ℝ) ^ 4 * Real.exp (-α * (M₀ : ℝ))) ≤ η_cap := by
    have hq := quartic_mul_exp_neg_le_inv_side hα hM₀_pos
    have hreq2 : 8 * B_banach * (5 / α) ^ 5 / η_cap ≤ (M₀ : ℝ) :=
      (le_max_right _ _).trans hM₀_ge_R
    have hmul_M₀ : 8 * B_banach * (5 / α) ^ 5 ≤ η_cap * (M₀ : ℝ) := by
      have hm := (div_le_iff₀ hη).mp hreq2
      linarith
    calc 8 * B_banach * ((M₀ : ℝ) ^ 4 * Real.exp (-α * (M₀ : ℝ)))
        ≤ 8 * B_banach * ((5 / α) ^ 5 / (M₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (8 * B_banach * (5 / α) ^ 5) / (M₀ : ℝ) := by ring
      _ ≤ (η_cap * (M₀ : ℝ)) / (M₀ : ℝ) :=
          div_le_div_of_nonneg_right hmul_M₀ hM₀_pos.le
      _ = η_cap := mul_div_cancel_right₀ η_cap hM₀_pos.ne'
  have hj_half :
      (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
          Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) ≤ η_cap := by
    rw [hcard_half (2 ^ j * M₀)]
    have heq : 8 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
        8 * B_banach * dyadicWrapEnvelope α M₀ j := by
      dsimp [dyadicWrapEnvelope, α]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left henv_j_le_0 (by positivity)).trans hbase_le
  refine ⟨hj_half, ?_⟩
  rw [hcard_full (2 ^ j * M₀)]
  have heq_f : 16 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
      Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
      2 * (8 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ))) := by ring
  rw [heq_f, ← hcard_half (2 ^ j * M₀)]
  linarith

end DWPR1

/-! ## Section 2 (`DWPR2`): Two-Channel `(c_rect, Φ_loc)` RG Invariance & `detRem3` Split -/

section DWPR2

/-- **`DWPR2a` (`symanzikRect_and_patch_twoChannel_contraction`):**
    Scale-invariant two-channel RG tube contraction law above `β_target > 0`:
    1. If `|c_rect| ≤ C_rect`, `|c'_rect - ρ_r * c_rect| ≤ C_r1 / β_eff` (`0 ≤ ρ_r < 1`), and
       `C_r1 / β_target ≤ (1 - ρ_r) * C_rect`, then `|c'_rect| ≤ C_rect`;
    2. If `|Φ_reblock p| ≤ ρ_p * B_Φ` (`0 ≤ ρ_p < 1`), `|Φ_new p| ≤ C_p1 / β_eff + C_p2 / β_eff^2`,
       and `C_p1 / β_target + C_p2 / β_target^2 ≤ (1 - ρ_p) * B_Φ`, then
       `|Φ_reblock p + Φ_new p| ≤ B_Φ`. -/
theorem symanzikRect_and_patch_twoChannel_contraction
    {β_target β_eff C_rect c_rect c'_rect ρ_r C_r1 B_Φ ρ_p C_p1 C_p2 : ℝ}
    (hβt_pos : 0 < β_target) (hhot : β_target < β_eff)
    (_hCr_nn : 0 ≤ C_rect) (_hBΦ_nn : 0 ≤ B_Φ)
    (hρr_nn : 0 ≤ ρ_r) (_hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (_hρp_nn : 0 ≤ ρ_p) (_hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hrect_in : |c_rect| ≤ C_rect)
    (hrect_step : |c'_rect - ρ_r * c_rect| ≤ C_r1 / β_eff)
    (hrect_cap : C_r1 / β_target ≤ (1 - ρ_r) * C_rect) :
    |c'_rect| ≤ C_rect ∧
    ∀ {P : Type*} (Φ_reblock Φ_new : P → ℝ),
      (∀ p : P, |Φ_reblock p| ≤ ρ_p * B_Φ) →
      (∀ p : P, |Φ_new p| ≤ C_p1 / β_eff + C_p2 / β_eff ^ 2) →
      C_p1 / β_target + C_p2 / β_target ^ 2 ≤ (1 - ρ_p) * B_Φ →
      ∀ p : P, |Φ_reblock p + Φ_new p| ≤ B_Φ := by
  have hinv1 : 1 / β_eff ≤ 1 / β_target := one_div_le_one_div_of_le hβt_pos hhot.le
  have hinv2 : 1 / β_eff ^ 2 ≤ 1 / β_target ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hβt_pos) (pow_le_pow_left₀ hβt_pos.le hhot.le 2)
  refine ⟨?_, fun Φ_reblock Φ_new hreb hnew hcap p ↦ ?_⟩
  · have htri : |c'_rect| ≤ |ρ_r * c_rect| + |c'_rect - ρ_r * c_rect| := by
      calc |c'_rect| = |ρ_r * c_rect + (c'_rect - ρ_r * c_rect)| := by congr 1; ring
        _ ≤ |ρ_r * c_rect| + |c'_rect - ρ_r * c_rect| := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg hρr_nn] at htri
    have h1 : ρ_r * |c_rect| ≤ ρ_r * C_rect := mul_le_mul_of_nonneg_left hrect_in hρr_nn
    have h2 : C_r1 / β_eff ≤ C_r1 / β_target := by
      rw [div_eq_mul_one_div C_r1 β_eff, div_eq_mul_one_div C_r1 β_target]
      exact mul_le_mul_of_nonneg_left hinv1 hCr1_nn
    linarith
  · have htri := abs_add_le (Φ_reblock p) (Φ_new p)
    have h1 := hreb p
    have h2 := hnew p
    have hd1 : C_p1 / β_eff ≤ C_p1 / β_target := by
      rw [div_eq_mul_one_div C_p1 β_eff, div_eq_mul_one_div C_p1 β_target]
      exact mul_le_mul_of_nonneg_left hinv1 hCp1_nn
    have hd2 : C_p2 / β_eff ^ 2 ≤ C_p2 / β_target ^ 2 := by
      rw [div_eq_mul_one_div C_p2 (β_eff ^ 2), div_eq_mul_one_div C_p2 (β_target ^ 2)]
      exact mul_le_mul_of_nonneg_left hinv2 hCp2_nn
    linarith

/-- **`DWPR2b` (`detRem3_wrapping_and_short_split`):**
    Exact conservation (`=`) splitting `CTLD1`'s Mercator `m ≥ 3` determinant remainder series into
    short polymers (`torusSpan4D Nc X < L_wrap`, routed into `Φ'_loc`) plus wrapping polymers
    (`L_wrap ≤ torusSpan4D Nc X`, routed into `R'_wrap`), with the wrapping tail bounded by
    `|Site4D Nc| * B_rem3 * exp(-(κ / 2) * L_wrap)`. -/
theorem detRem3_wrapping_and_short_split
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ}
    {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D Nc) (a b : α),
      |K (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (hq : (Fintype.card α : ℝ) * η * ((2 / (1 - Real.exp (-(κ / 8)))) ^ 4) < 1)
    (N_ord L_wrap : ℕ) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    let q : ℝ := (Fintype.card α : ℝ) * η * S_ct
    let B_rem3 : ℝ := ((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2 / (1 - q)
    let shortSum : ℝ := ∑ X ∈ Finset.univ.filter
        (fun X : Finset (Site4D Nc) ↦ torusSpan4D Nc X < L_wrap),
      detRem3Polymer K N_ord X
    let wrapSum : ℝ := ∑ X ∈ Finset.univ.filter
        (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
      detRem3Polymer K N_ord X
    ((∑ m ∈ Finset.range N_ord,
        ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * Matrix.trace (K ^ (m + 3))) =
      shortSum + wrapSum) ∧
    |wrapSum| ≤
      (Fintype.card (Site4D Nc) : ℝ) * B_rem3 * Real.exp (-(κ / 2) * (L_wrap : ℝ)) := by
  intro S_ct q B_rem3 shortSum wrapSum
  obtain ⟨hsum_eq, _, hwrap_le⟩ :=
    combesThomas_log_det_rem3_banach_and_wrap_le hκ hη hK hq N_ord
  have hpart : (∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) = shortSum + wrapSum := by
    dsimp [shortSum, wrapSum]
    have hnot : (Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X)) =
        Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ ¬ (torusSpan4D Nc X < L_wrap)) := by
      ext X; simp
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  exact ⟨hsum_eq.symm.trans hpart, hwrap_le L_wrap⟩

end DWPR2
/-! ## Section 3 (`DWPR3`): `DyadicGradedTower` Step Assembly with Derived Wrapping Ceiling -/

section DWPR3

local instance instNeZeroTwoPowMul_dwpr3 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_dwpr3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_dwpr3 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma level_mayer_step_eq_side_dwpr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ L_f L_c : ℕ) [NeZero L_f] [NeZero L_c] (hLf : L_f = 2 * L_c)
    {δ a₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ}
    (ha₀ : 0 < a₀)
    (T_fine : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L_f)
    (htube_f : GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 T_fine)
    {z_cell β'_eff c'_rect η'_wrap δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hη'_w_nn : 0 ≤ η'_wrap) (hδ_l1_nn : 0 ≤ δ_l1)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi) (hc'_bd : |c'_rect| ≤ C_rect)
    (Φ'_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (hΦ'_cont : Continuous Φ'_loc) (hΦ'_gi : IsPatchGaugeInvariant Φ'_loc)
    (hΦ'_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ)
    (R'_wrap_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R'_wrap_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hR'_h_cont : Continuous R'_wrap_h) (hR'_f_cont : Continuous R'_wrap_f)
    (hR'_h_bd : ∀ U : Link4D (boxHalf4D L_c) → G, |R'_wrap_h U| ≤ η'_wrap)
    (hR'_f_bd : ∀ V : Link4D (boxFull4D L_c) → G, |R'_wrap_f V| ≤ 2 * η'_wrap)
    (hNf_h : ∀ μ : Fin 4, boxHalf4D L_f μ = 2 * boxHalf4D L_c μ)
    (hNf_f : ∀ μ : Fin 4, boxFull4D L_f μ = 2 * boxFull4D L_c μ)
    (hsmall_h : ∀ U : Link4D (boxHalf4D L_c) → G,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_h
        (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
          (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf'))
        ∅ U =
      z_cell ^ (Fintype.card (Site4D (boxHalf4D L_c))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U') U)
    (hsmall_f : ∀ V : Link4D (boxFull4D L_c) → G,
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_f
        (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
          (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf'))
        ∅ V =
      z_cell ^ (Fintype.card (Site4D (boxFull4D L_c))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V') V)
    (hmayer_h_l1 :
      ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L_c)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_h
            (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf'))
            Λ U| ∂(linkHaar4D G (boxHalf4D L_c)) ≤
      δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L_c))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L_c)
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U')))
    (hmayer_f_l1 :
      ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L_c)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ hNf_f
            (dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf'))
            Λ V| ∂(linkHaar4D G (boxFull4D L_c)) ≤
      (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L_c))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L_c)
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V'))) :
    ∃ T_coarse : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L_c,
      T_coarse.β_bare = T_fine.β_bare ∧
      T_coarse.sharpnesses = T_fine.sharpnesses ++ [a₀] ∧
      T_coarse.β_eff = β'_eff ∧
      T_coarse.c_rect = c'_rect ∧
      T_coarse.Φ_loc = Φ'_loc ∧
      GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect
        η'_wrap (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T_coarse := by
  subst hLf
  obtain ⟨T_c, _, hb, hsh, heff, hrect, hΦ, htube⟩ :=
    cellCustom_mayer_smoothed_step_and_gradedBudget G F r₀ L_c ha₀ T_fine htube_f
      hz_cell hη'_w_nn hδ_l1_nn hβ'_lo hβ'_hi hc'_bd Φ'_loc hΦ'_cont hΦ'_gi hΦ'_bd
      R'_wrap_h R'_wrap_f hR'_h_cont hR'_f_cont hR'_h_bd hR'_f_bd hNf_h hNf_f
      hsmall_h hsmall_f hmayer_h_l1 hmayer_f_l1
  exact ⟨T_c, hb, hsh, heff, hrect, hΦ, htube⟩

/-- **`DWPR3a` (`dyadicGradedTower_step_from_level_mayer`):**
    Assembles a complete downward `DyadicGradedTower` step (`W → W'` across **all** `j : ℕ`,
    shifting `2 ^ (j + 1) * M₀ → 2 ^ j * M₀`) with wrapping ceiling
    `η'_w := 8 * (M₀ : ℝ) ^ 4 * B_banach * exp(-(κ / 2) * M₀)`:
    whenever `4 ≤ (κ / 2) * (M₀ : ℝ)`, `DWPR1a-2` guarantees that **every** level `j : ℕ` satisfies
    `|R'_wrap_h j U| ≤ η'_w` and `|R'_wrap_f j V| ≤ 2 * η'_w` from its own Combes–Thomas tail bound
    `|Site4D (boxHalf4D (2 ^ j * M₀))| * B_banach * exp(-(κ / 2) * (2 ^ j * M₀))`! -/
theorem dyadicGradedTower_step_from_level_mayer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    {δ a₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 κ B_banach : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach)
    (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (W : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 M₀)
    {z_cell β'_eff c'_rect δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hδ_l1_nn : 0 ≤ δ_l1)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi) (hc'_bd : |c'_rect| ≤ C_rect)
    (Φ'_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (hΦ'_cont : Continuous Φ'_loc) (hΦ'_gi : IsPatchGaugeInvariant Φ'_loc)
    (hΦ'_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ)
    (R'_wrap_h : ∀ j : ℕ, (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ)
    (R'_wrap_f : ∀ j : ℕ, (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ)
    (hR'_h_cont : ∀ j : ℕ, Continuous (R'_wrap_h j))
    (hR'_f_cont : ∀ j : ℕ, Continuous (R'_wrap_f j))
    (hR'_h_ct : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      |R'_wrap_h j U| ≤
        (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
          Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)))
    (hR'_f_ct : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      |R'_wrap_f j V| ≤
        (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
          Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)))
    (hNf_h : ∀ (j : ℕ) (μ : Fin 4),
      boxHalf4D (2 ^ (j + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j * M₀) μ)
    (hNf_f : ∀ (j : ℕ) (μ : Fin 4),
      boxFull4D (2 ^ (j + 1) * M₀) μ = 2 * boxFull4D (2 ^ j * M₀) μ)
    (hsmall_h : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
        (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
          (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Uf' +
            (W.level (j + 1)).R_wrap_h Uf'))
        ∅ U =
      z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h j U') U)
    (hsmall_f : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
        (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
          (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
            (W.level (j + 1)).R_wrap_f Vf'))
        ∅ V =
      z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f j V') V)
    (hmayer_h_l1 : ∀ j : ℕ,
      ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
              (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Uf' +
                (W.level (j + 1)).R_wrap_h Uf'))
            Λ U| ∂(linkHaar4D G (boxHalf4D (2 ^ j * M₀))) ≤
      δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D (2 ^ j * M₀))
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h j U')))
    (hmayer_f_l1 : ∀ j : ℕ,
      ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
              (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
                (W.level (j + 1)).R_wrap_f Vf'))
            Λ V| ∂(linkHaar4D G (boxFull4D (2 ^ j * M₀))) ≤
      (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D (2 ^ j * M₀))
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f j V'))) :
    let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
    ∃ W' : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect
        η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) M₀,
      W'.β_bare = W.β_bare ∧
      W'.sharpnesses = W.sharpnesses ++ [a₀] ∧
      W'.β_eff = β'_eff ∧
      W'.c_rect = c'_rect ∧
      W'.Φ_loc = Φ'_loc := by
  intro η'_w
  have hη'_w_nn : 0 ≤ η'_w := by dsimp [η'_w]; positivity
  have hcard_half : ∀ L : ℕ, [NeZero L] →
      (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    intro L _
    have hpi : Fintype.card (Site4D (boxHalf4D L)) =
        ∏ μ : Fin 4, Fintype.card (ZMod (boxHalf4D L μ)) := Fintype.card_pi
    rw [hpi, Fin.prod_univ_four]
    have h0 : Fintype.card (ZMod (boxHalf4D L 0)) = L := ZMod.card L
    have h1 : Fintype.card (ZMod (boxHalf4D L 1)) = 2 * L := ZMod.card (2 * L)
    have h2 : Fintype.card (ZMod (boxHalf4D L 2)) = 2 * L := ZMod.card (2 * L)
    have h3 : Fintype.card (ZMod (boxHalf4D L 3)) = 2 * L := ZMod.card (2 * L)
    rw [h0, h1, h2, h3]; push_cast; ring
  have hcard_full : ∀ L : ℕ, [NeZero L] →
      (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    intro L _
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hcard_half L]
    ring
  have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2
  have hRh_bd : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
      |R'_wrap_h j U| ≤ η'_w := fun j U ↦ by
    refine (hR'_h_ct j U).trans ?_
    rw [hcard_half (2 ^ j * M₀)]
    have heq : 8 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
        8 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq]
    calc 8 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j
        ≤ 8 * B_banach * ((M₀ : ℝ) ^ 4 * Real.exp (-(κ / 2) * (M₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (henv j) (by positivity)
      _ = η'_w := by dsimp [η'_w]; ring
  have hRf_bd : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      |R'_wrap_f j V| ≤ 2 * η'_w := fun j V ↦ by
    refine (hR'_f_ct j V).trans ?_
    rw [hcard_full (2 ^ j * M₀)]
    have heq : 16 * (((2 ^ j * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ)) =
        16 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq]
    calc 16 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j
        ≤ 16 * B_banach * ((M₀ : ℝ) ^ 4 * Real.exp (-(κ / 2) * (M₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (henv j) (by positivity)
      _ = 2 * η'_w := by dsimp [η'_w]; ring
  have hlevel_ex : ∀ j : ℕ,
      ∃ T_c : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 ^ j * M₀),
        T_c.β_bare = W.β_bare ∧
        T_c.sharpnesses = W.sharpnesses ++ [a₀] ∧
        T_c.β_eff = β'_eff ∧
        T_c.c_rect = c'_rect ∧
        T_c.Φ_loc = Φ'_loc ∧
        GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect
          η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T_c := fun j ↦ by
    have hLf : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by rw [pow_succ']; ring
    obtain ⟨T_c, hb, hsh, heff, hrect, hΦ, htube⟩ :=
      level_mayer_step_eq_side_dwpr G F r₀ (2 ^ (j + 1) * M₀) (2 ^ j * M₀) hLf
        ha₀ (W.level (j + 1)) (W.htube (j + 1)) hz_cell hη'_w_nn hδ_l1_nn
        hβ'_lo hβ'_hi hc'_bd Φ'_loc hΦ'_cont hΦ'_gi hΦ'_bd
        (R'_wrap_h j) (R'_wrap_f j) (hR'_h_cont j) (hR'_f_cont j)
        (hRh_bd j) (hRf_bd j) (hNf_h j) (hNf_f j)
        (hsmall_h j) (hsmall_f j) (hmayer_h_l1 j) (hmayer_f_l1 j)
    exact ⟨T_c, hb.trans (W.hbare_eq (j + 1)),
      by rw [hsh, W.hsharp_eq (j + 1)], heff, hrect, hΦ, htube⟩
  let W' : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect
      η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) M₀ :=
    { β_bare := W.β_bare
      β_eff := β'_eff
      c_rect := c'_rect
      Φ_loc := Φ'_loc
      sharpnesses := W.sharpnesses ++ [a₀]
      level := fun j ↦ (hlevel_ex j).choose
      hbare_eq := fun j ↦ (hlevel_ex j).choose_spec.1
      hsharp_eq := fun j ↦ (hlevel_ex j).choose_spec.2.1
      heff_eq := fun j ↦ (hlevel_ex j).choose_spec.2.2.1
      hrect_eq := fun j ↦ (hlevel_ex j).choose_spec.2.2.2.1
      hΦ_eq := fun j ↦ (hlevel_ex j).choose_spec.2.2.2.2.1
      htube := fun j ↦ (hlevel_ex j).choose_spec.2.2.2.2.2 }
  exact ⟨W', rfl, rfl, rfl, rfl, rfl⟩

end DWPR3

/-! ## Section 4 (`DWPR4`): Derived-Wrapping `β_eff`-Indexed `UnboundedCold` Synthesis -/

section DWPR4

/-- **`DWPR4a` (`faithful_derivedWrapping_and_betaIndexed_unboundedCold`):**
    Eliminates `η'_w ≤ 1 / 2560` as an assumed per-step ceiling in `SSCP4c`: given Combes–Thomas
    rate `κ > 0` and Banach constant `B_banach ≥ 0` such that each downward step produces wrapping
    ceiling `8 * (M₀ : ℝ) ^ 4 * B_banach * exp(-(κ / 2) * M₀)`, `DWPR1b-2`
    (`exists_dyadic_wrapping_side_threshold`) automatically chooses `M_wrap` so `η'_w ≤ 1 / 2560`
    holds across **all** dyadic levels and **all** `m` crossing steps simultaneously, closing
    `UnboundedCold` on `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier G_sc d_sc`
    (`Spin(4k)` Dirac included, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`). -/
theorem faithful_derivedWrapping_and_betaIndexed_unboundedCold
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi α_0 A_2 A_0 κ B_banach γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hγ₀ : 0 < γ₀)
    (δ_fn : ℝ → ℝ)
    (hδ_nn : ∀ β : ℝ, β_target < β → 0 ≤ δ_fn β)
    (hδ_bd : ∀ β : ℝ, β_target < β →
      δ_fn β ≤ A_2 / β ^ 2 + A_0 * Real.exp (-α_0 * β))
    (htail_le :
      A_2 * (1 / β_target ^ 2 + 1 / (c_lo * β_target)) +
        A_0 * Real.exp (-α_0 * β_target) / (1 - Real.exp (-(α_0 * c_lo))) ≤ 1 / 20480)
    (hstep_banach : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ → 4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {β_bare η_w η_l1 : ℝ}, β_target < β_bare → η_w ≤ 1 / 2560 →
      ∀ (W : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀),
        W.β_bare = β_bare →
        β_target < W.β_eff →
        let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
        ∃ W' : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect
            η'_w (η_l1 + δ_fn W.β_eff + 2 * η_l1 * δ_fn W.β_eff) M₀,
          W'.β_bare = β_bare ∧
          W'.sharpnesses.length = W.sharpnesses.length + 1 ∧
          c_lo ≤ W.β_eff - W'.β_eff ∧
          W.β_eff - W'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G_sc) → ℝ},
        Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hsc_loop : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 2560)
  have hcold_above : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max M_min (max M_wrap (N_min + 1))
    have hM₀_ge_min : M_min ≤ M₀ := le_max_left _ _
    have hM₀_ge_wrap : M_wrap ≤ M₀ := le_trans (le_max_left M_wrap _) (le_max_right M_min _)
    have hM₀_ge_Nmin : N_min ≤ M₀ :=
      (Nat.le_succ N_min).trans (le_trans (le_max_right M_wrap _) (le_max_right M_min _))
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMw_pos hM₀_ge_wrap
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM₀_ge_min
    have h3r_M₀ : 3 * r₀ + 1 ≤ M₀ := h3r_min.trans hM₀_ge_min
    have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
      have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
      exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
    -- Derive `η'_w ≤ 1 / 2560` at `j = 0` from `hwrap_cap M₀ hM₀_ge_wrap 0`!
    have hη'w_le : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 2560 := by
      have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
      have hcard_half : ∀ L : ℕ, [NeZero L] →
          (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
        intro L _
        have hpi : Fintype.card (Site4D (boxHalf4D L)) =
            ∏ μ : Fin 4, Fintype.card (ZMod (boxHalf4D L μ)) := Fintype.card_pi
        rw [hpi, Fin.prod_univ_four]
        have c0 : Fintype.card (ZMod (boxHalf4D L 0)) = L := ZMod.card L
        have c1 : Fintype.card (ZMod (boxHalf4D L 1)) = 2 * L := ZMod.card (2 * L)
        have c2 : Fintype.card (ZMod (boxHalf4D L 2)) = 2 * L := ZMod.card (2 * L)
        have c3 : Fintype.card (ZMod (boxHalf4D L 3)) = 2 * L := ZMod.card (2 * L)
        rw [c0, c1, c2, c3]; push_cast; ring
      have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
      rw [hcard_half (2 ^ 0 * M₀), hpow0_r] at h0
      exact h0
    obtain ⟨m, T_m, _, hTmb, hTmlen, hTm_exit⟩ :=
      dyadicGradedTower_betaIndexed_firstCrossing_into_exitTube G_sc F_sc r₀ M₀ hr₀
        hBΦ hC_rect hfloor_nn hc_lo hcle hwin hα hA2 hA0 hhot δ_fn hδ_nn hδ_bd htail_le
        (fun hηw W hWb hWgt ↦ by
          obtain ⟨W', hW'b, hW'len, hlo, hhi⟩ :=
            hstep_banach M₀ h3r_M₀ h4_M₀ hhot hηw W hWb hWgt
          exact ⟨8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)), W',
            hη'w_le, hW'b, hW'len, hlo, hhi⟩)
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_exit.hβ_lo], hTm_exit.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM₀_ge_min hβeff_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd T_m.hΦ_cont T_m.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge : N_min ≤ N := hM₀_ge_Nmin.trans hN_ge_M₀
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have hβ_nn : 0 ≤ β_bare := by linarith
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTmb, hTmlen]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hβ_nn hN_pos hbridge).1
    exact ⟨N, hN_ge, hN_pos, hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hsw, _⟩ := hcold_above hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hsw⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hsc_loop, hnot_so3, hcold_above, hunb_swap, hunb_cub⟩

end DWPR4

end

end Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
