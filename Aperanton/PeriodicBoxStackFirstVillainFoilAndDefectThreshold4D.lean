/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
import Aperanton.CentreFluxEater4D

/-!
# Stack-First Periodic-Box Doubling, Circle Villain Failure of `(TW)`, Repelling Threshold `r*` of
  the Defect-Free Map, and `SU(2)` Twist-Eater Transverse Centralizer Rigidity
  (`Aperanton.PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D`, `PBSV1`–`PBSV4`)

Serves `CURRENT STEP: 1.1.C2.f` of
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md` (staked prior to
authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md`, Section 15).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED.**
`W = 0`: Villain half-flux multiplicity algebra, reflection/Gram positivity of co-plane and
vortex-plane doublings, Möbius fixed-point analysis of `r ↦ D(D(r)^4)^4`, quaternion matrix
commutant algebra on `SU(2)`, and Laplace free-energy limits. Zero proof holes, zero custom
postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports, and `HEAD`-only
imports.

## What this file proves

1. **`PBSV1` (Degenerate `β = 0` & Circle Group `U(1)` Tested First — Order-B Cancellation and
   Exact Villain Failure of `(TW)` by `1 / 2` & `1 / 8`):**
   - Defines the Order-B (`Stack (2, 3)` first, `Spread (0, 1)` second) intermediate 4-tori
     `coPlaneHalfBox L = ![L, L, 2*L, L]` and `coPlaneDoubledBox L = ![L, L, 2*L, 2*L]`, and proves
     that `u1AspectTwistRatio β` squares twice under `cube4 L → coPlaneDoubledBox L` and takes
     its `(1 / 4)`-th root under `coPlaneDoubledBox L → cube4 (2 * L)`, canceling identically;
   - Tests `u1VillainTruncRatio 1 β` at the degenerate hot point `β = 0` (`r = 2 / 3`,
     `r' / r^2 = 3 / 2 > 1`) and proves **unconditionally** for every pair `N, N'` with
     `coPlaneOverVortexArea N' = 2 * coPlaneOverVortexArea N` (`A > 0`) that `(TW)` (`r^2 ≤ r'`)
     **fails** (`u1VillainTruncRatio 1 β N' < (u1VillainTruncRatio 1 β N) ^ 2`) for all
     `β > Real.log 2 / (Real.pi ^ 2 * A)`, with weak-coupling limit `1 / 2` (and two-step limit
     `1 / 8` when `coPlaneOverVortexArea N'' = 4 * A`).
2. **`PBSV2` (Equivalences of `(TW)` & General-Group Order-B Stack-First + Spread-Second Identity
   on `Zt` and `wilsonPartition4D`):**
   - `twStack_iff_ratio_sq_defect_and_fluxOdds`: proves the equivalence of
     `Z' * Zt ^ 2 ≤ Zt' * Z ^ 2`, `r ^ 2 ≤ r'`, `boxStepDefect Zt Zt' ≤ boxStepDefect Z Z'`,
     and `periodicFluxOdds r' ≤ 2 * periodicFluxOdds r / (1 + (periodicFluxOdds r) ^ 2)`;
   - `periodicOrderB_stackFirst_spreadSecond_eq`: proves on `Zt G (charPlaq G R) β` and
     `wilsonPartition4D G (charPlaq G R) β` (`linkHaar4D G`) for every compact group `G` that
     stacking `(2, 3)` first and spreading `(0, 1)` second yields non-negative co-plane twisted
     defects and the exact Order-B doubling formula on `cube4 L → cube4 (2 * L)`.
3. **`PBSV3` (Defect-Free Doubling Map `r ↦ D(D(r)^4)^4`, Repelling Threshold `r*`,
   Subthreshold Hot Obstruction, & Suprathreshold Sign-Only Step Consumer):**
   - Proves strict monotonicity of `defectFreeDoublingMap` on `[0, 1]`, existence of an interior
     fixed point `r_star ∈ (199 / 1000, 1 / 5)`, strict subthreshold contraction
     `defectFreeDoublingMap (1 / 10) < 1 / 10` (showing sign-only `ΔD_stack ≥ 0` and
     `ΔD_spread ≤ 0` cannot lift a hot box below `r_star`), and strict suprathreshold expansion
     `r < defectFreeDoublingMap r` across `[21 / 100, 1)`, yielding `DyadicTwistRatioStepLaw`
     from sign-only defects (`ΔD_spread ≤ 0`, `0 ≤ ΔD_stack`) once `21 / 100 ≤ r_0`
     (above the deconfinement extent, avoiding the `(4,4,4,2) → (4,4,4,4)` foil).
4. **`PBSV4` (`SU(2)` Twist-Eater Discrete-Center Rigidity vs Commutative Toron Degeneracy &
   Sublinear Co-Plane Stacking Log-Ratio on `Zt SU2Group`):**
   - `su2_eater_centralizer_eq_center`: proves `{g : SU2Group | g * su2DiagI = su2DiagI * g ∧
     g * su2Swap = su2Swap * g} = {1, su2NegOne}` (zero continuous centralizer parameters for
     `'t Hooft`'s eaten `(0, 1)` holonomy pair, vs full-group centralizer for any commutative `G`);
   - `su2_coPlaneStack_log_ratio_sublinear`: proves on `Zt SU2Group` / `wilsonPartition4D SU2Group`
     that `β⁻¹ * log(r(N') / r(N)^2) → 0` as `β → ∞` for all `a : SU2Twists` and `N, N'`.

## What this file does not prove (`Law 51`)

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED.
- Proving `21 / 100 ≤ r(cube4 L₀)` with `ΔD_spread ≤ 0` and `0 ≤ ΔD_stack` (or a combined
  symmetric-cube positive step `r(2L) ≥ r(L) + δ`) at couplings above `241 / 2000` on 4D Wilson
  `SU(2)` remains open.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: `PBSV1` is on the circle's truncated Villain
ratio (a foil). `PBSV2` binds `Zt` and `wilsonPartition4D`: an identity and equivalent forms.
`PBSV3` is on one real map; its consumer of `DyadicTwistRatioStepLaw` takes `0 ≤ ΔD_stack` and
`ΔD_spread ≤ 0` as hypotheses, proved for no coupling. The first is READ AS FAILING for SU(2) on
slabs with one short axis and on long axes (the desk note
`STDLIB/build/aperanton/exothen2/unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`,
section 11): no proof of it for every box is expected. `PBSV4`: a commutant in SU(2), and a
limit at coupling to infinity on a fixed box that follows from `CentreFluxEater4D`.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.CentreFluxEater4D

noncomputable section

private abbrev pbsv_Zt_pos :=
  Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D.Zt_pos

/-! ## Section 1 (`PBSV1`): Order-B Circle Cancellation & Villain Failure of `(TW)` -/

/-- Order-B intermediate 4-torus `![L, L, 2 * L, L]` after doubling co-plane axis `2` first. -/
def coPlaneHalfBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 L ![L, 2 * L, L]

/-- Order-B intermediate 4-torus `![L, L, 2 * L, 2 * L]` after doubling both `(2, 3)` co-plane axes
    while keeping the `(0, 1)` vortex plane at `L × L`. -/
def coPlaneDoubledBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 L ![L, 2 * L, 2 * L]

/-- Order-B intermediate 4-torus `![2 * L, L, 2 * L, 2 * L]` partway through spreading `(0, 1)`. -/
def timeSpreadCoPlaneBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 (2 * L) ![L, 2 * L, 2 * L]

/-- Order-B intermediate 4-torus `![L, 2 * L, 2 * L, 2 * L]` (`boxHalf4D` swapped in `(0, 1)`). -/
def xSpreadCoPlaneBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 L ![2 * L, 2 * L, 2 * L]

instance coPlaneHalfBox_neZero (L : ℕ) [NeZero L] : ∀ μ, NeZero (coPlaneHalfBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [coPlaneHalfBox, cons4]; omega⟩

instance coPlaneDoubledBox_neZero (L : ℕ) [NeZero L] :
    ∀ μ, NeZero (coPlaneDoubledBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [coPlaneDoubledBox, cons4]; omega⟩

instance timeSpreadCoPlaneBox_neZero (L : ℕ) [NeZero L] :
    ∀ μ, NeZero (timeSpreadCoPlaneBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [timeSpreadCoPlaneBox, cons4]; omega⟩

instance xSpreadCoPlaneBox_neZero (L : ℕ) [NeZero L] :
    ∀ μ, NeZero (xSpreadCoPlaneBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [xSpreadCoPlaneBox, cons4]; omega⟩

lemma coPlaneOverVortexArea_cube4_eq_one (L : ℕ) [NeZero L] :
    coPlaneOverVortexArea (cube4 L) = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  unfold coPlaneOverVortexArea cube4
  exact div_self (mul_ne_zero hL hL)

lemma coPlaneOverVortexArea_coPlaneHalfBox (L : ℕ) [NeZero L] :
    coPlaneOverVortexArea (coPlaneHalfBox L) = 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hLL : (L : ℝ) * (L : ℝ) ≠ 0 := mul_ne_zero hL hL
  have h0 : coPlaneHalfBox L 0 = L := rfl
  have h1 : coPlaneHalfBox L 1 = L := rfl
  have h2 : coPlaneHalfBox L 2 = 2 * L := rfl
  have h3 : coPlaneHalfBox L 3 = L := rfl
  unfold coPlaneOverVortexArea
  rw [h0, h1, h2, h3]
  push_cast
  field_simp [hLL]

lemma coPlaneOverVortexArea_coPlaneDoubledBox (L : ℕ) [NeZero L] :
    coPlaneOverVortexArea (coPlaneDoubledBox L) = 4 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hLL : (L : ℝ) * (L : ℝ) ≠ 0 := mul_ne_zero hL hL
  have h0 : coPlaneDoubledBox L 0 = L := rfl
  have h1 : coPlaneDoubledBox L 1 = L := rfl
  have h2 : coPlaneDoubledBox L 2 = 2 * L := rfl
  have h3 : coPlaneDoubledBox L 3 = 2 * L := rfl
  unfold coPlaneOverVortexArea
  rw [h0, h1, h2, h3]
  push_cast
  field_simp [hLL]
  ring

/-- **`PBSV1a` (`u1AspectTwistRatio_orderB_stack_spread_cancel`):**
    Under Order B (`cube4 L → coPlaneDoubledBox L → cube4 (2 * L)`), the circle harmonic twist
    ratio first drops to its `4`-th power during co-plane stacking and then returns to its exact
    starting value under vortex-plane spreading. -/
theorem u1AspectTwistRatio_orderB_stack_spread_cancel (β : ℝ) (L : ℕ) [NeZero L] :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    u1AspectTwistRatio β (coPlaneDoubledBox L) =
      (u1AspectTwistRatio β (cube4 L)) ^ (4 : ℕ) ∧
    u1AspectTwistRatio β (cube4 (2 * L)) =
      (u1AspectTwistRatio β (coPlaneDoubledBox L)) ^ (1 / 4 : ℝ) ∧
    u1AspectTwistRatio β (cube4 (2 * L)) = u1AspectTwistRatio β (cube4 L) ∧
    (0 < β → u1AspectTwistRatio β (coPlaneDoubledBox L) < u1AspectTwistRatio β (cube4 L)) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hcL : u1AspectTwistRatio β (cube4 L) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio; rw [coPlaneOverVortexArea_cube4_eq_one L, mul_one]
  have hc2L : u1AspectTwistRatio β (cube4 (2 * L)) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio; rw [coPlaneOverVortexArea_cube4_eq_one (2 * L), mul_one]
  have hco : u1AspectTwistRatio β (coPlaneDoubledBox L) = Real.exp (-Real.pi ^ 2 * β * 4) := by
    unfold u1AspectTwistRatio; rw [coPlaneOverVortexArea_coPlaneDoubledBox L]
  refine ⟨?_, ?_, ?_, fun hβ ↦ ?_⟩
  · rw [hco, hcL, ← Real.exp_nat_mul]; congr 1; ring
  · rw [hc2L, hco, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  · rw [hc2L, hcL]
  · rw [hco, hcL]
    apply Real.exp_lt_exp.mpr
    have hpi2 : 0 < Real.pi ^ 2 * β := mul_pos (sq_pos_of_pos Real.pi_pos) hβ
    linarith

private lemma u1VillainTrunc1_closed_form (β : ℝ) (N : Fin 4 → ℕ) :
    let q := Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * β * coPlaneOverVortexArea N)
    u1VillainTruncRatio 1 β N = 2 * q / (1 + 2 * q ^ (4 : ℕ)) := by
  intro q
  unfold u1VillainTruncRatio
  have hnum_set :
      Finset.Icc (-(1 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - 1) = {(-1 : ℤ), 0} := by decide
  have hden_set :
      Finset.Icc (-(1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = {(-1 : ℤ), 0, 1} := by decide
  rw [hnum_set, hden_set,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  have hq1 : Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (-1 + 1 / 2) ^ 2) = q := by
    dsimp only [q]; congr 1; ring
  have hq2 : Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (0 + 1 / 2) ^ 2) = q := by
    dsimp only [q]; congr 1; ring
  have hq4a : Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (-1 : ℝ) ^ 2) =
      q ^ (4 : ℕ) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq0 : Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (0 : ℝ) ^ 2) = 1 := by
    have hz : -2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (0 : ℝ) ^ 2 = 0 := by ring
    rw [hz, Real.exp_zero]
  have hq4b : Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (1 : ℝ) ^ 2) =
      q ^ (4 : ℕ) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hq1, hq2, hq4a, hq0, hq4b]
  ring

/-- **`PBSV1b` (`u1VillainTrunc1_at_zero_and_refutes_twStack` — Degenerate `β = 0` Check & Exact
    Circle Villain Refutation of `(TW)` With Limits `1 / 2` and `1 / 8`):**
    1. At the degenerate hot point `β = 0`, `u1VillainTruncRatio 1 0 N = 2 / 3` (so
       `r(N') / r(N)^2 = 3 / 2 > 1`);
    2. Whenever `coPlaneOverVortexArea N' = 2 * coPlaneOverVortexArea N` with
       `0 < coPlaneOverVortexArea N`, statement `(TW)` (`r(N)^2 ≤ r(N')`) **fails**
       (`u1VillainTruncRatio 1 β N' < (u1VillainTruncRatio 1 β N) ^ 2`) for every
       `β > Real.log 2 / (Real.pi ^ 2 * coPlaneOverVortexArea N)`, and the ratio
       `u1VillainTruncRatio 1 β N' / (u1VillainTruncRatio 1 β N) ^ 2` converges to `1 / 2` as
       `β → ∞`;
    3. Across two co-plane doublings `coPlaneOverVortexArea N'' = 4 * coPlaneOverVortexArea N`,
       `u1VillainTruncRatio 1 β N'' / (u1VillainTruncRatio 1 β N) ^ 4` converges to `1 / 8`
       (`= exp(-3 * log 2)`). -/
theorem u1VillainTrunc1_at_zero_and_refutes_twStack {N N' N'' : Fin 4 → ℕ}
    (hA : 0 < coPlaneOverVortexArea N)
    (hN' : coPlaneOverVortexArea N' = 2 * coPlaneOverVortexArea N)
    (hN'' : coPlaneOverVortexArea N'' = 4 * coPlaneOverVortexArea N) :
    u1VillainTruncRatio 1 0 N = 2 / 3 ∧
    (∀ β : ℝ, Real.log 2 / (Real.pi ^ 2 * coPlaneOverVortexArea N) < β →
      u1VillainTruncRatio 1 β N' < (u1VillainTruncRatio 1 β N) ^ (2 : ℕ)) ∧
    Tendsto
      (fun β : ℝ ↦ u1VillainTruncRatio 1 β N' / (u1VillainTruncRatio 1 β N) ^ (2 : ℕ))
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto
      (fun β : ℝ ↦ u1VillainTruncRatio 1 β N'' / (u1VillainTruncRatio 1 β N) ^ (4 : ℕ))
      atTop (𝓝 (1 / 8 : ℝ)) := by
  set A := coPlaneOverVortexArea N
  have hpiA : 0 < Real.pi ^ 2 * A := mul_pos (sq_pos_of_pos Real.pi_pos) hA
  have hzero : u1VillainTruncRatio 1 0 N = 2 / 3 := by
    rw [u1VillainTrunc1_closed_form 0 N]
    norm_num
  have hrat1 : ∀ β : ℝ,
      u1VillainTruncRatio 1 β N' / (u1VillainTruncRatio 1 β N) ^ (2 : ℕ) =
        (1 + 2 * Real.exp (-2 * Real.pi ^ 2 * A * β)) ^ (2 : ℕ) /
          (2 * (1 + 2 * Real.exp (-4 * Real.pi ^ 2 * A * β))) := by
    intro β
    rw [u1VillainTrunc1_closed_form β N', u1VillainTrunc1_closed_form β N, hN']
    set q := Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * β * A)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq' : Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * β * (2 * A)) = q ^ (2 : ℕ) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq4 : Real.exp (-2 * Real.pi ^ 2 * A * β) = q ^ (4 : ℕ) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq8 : Real.exp (-4 * Real.pi ^ 2 * A * β) = (q ^ (2 : ℕ)) ^ (4 : ℕ) := by
      rw [← pow_mul]; dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hq', hq4, hq8]
    set x4 := q ^ (4 : ℕ)
    set x8 := (q ^ (2 : ℕ)) ^ (4 : ℕ)
    have hd1 : 1 + 2 * x4 ≠ 0 := by positivity
    have hd2 : 1 + 2 * x8 ≠ 0 := by positivity
    field_simp [hq_pos.ne', hd1, hd2]
  have hrat2 : ∀ β : ℝ,
      u1VillainTruncRatio 1 β N'' / (u1VillainTruncRatio 1 β N) ^ (4 : ℕ) =
        (1 + 2 * Real.exp (-2 * Real.pi ^ 2 * A * β)) ^ (4 : ℕ) /
          (8 * (1 + 2 * Real.exp (-8 * Real.pi ^ 2 * A * β))) := by
    intro β
    rw [u1VillainTrunc1_closed_form β N'', u1VillainTrunc1_closed_form β N, hN'']
    set q := Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * β * A)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq'' : Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * β * (4 * A)) = q ^ (4 : ℕ) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq4 : Real.exp (-2 * Real.pi ^ 2 * A * β) = q ^ (4 : ℕ) := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq16 : Real.exp (-8 * Real.pi ^ 2 * A * β) = (q ^ (4 : ℕ)) ^ (4 : ℕ) := by
      rw [← pow_mul]; dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hq'', hq4, hq16]
    set x4 := q ^ (4 : ℕ)
    set x16 := x4 ^ (4 : ℕ)
    have hd1 : 1 + 2 * x4 ≠ 0 := by positivity
    have hd2 : 1 + 2 * x16 ≠ 0 := by positivity
    field_simp [hq_pos.ne', hd1, hd2]
    ring
  have hexp_decay : ∀ c : ℝ, c < 0 →
      Tendsto (fun β : ℝ ↦ Real.exp (c * β)) atTop (𝓝 0) := by
    intro c hc
    have h1 : Tendsto (fun β : ℝ ↦ (-c) * β) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact (h2.comp h1).congr fun β ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  refine ⟨hzero, ?_, ?_, ?_⟩
  · intro β hβ
    have hlog2 : Real.log 2 < Real.pi ^ 2 * A * β := by
      have hm := (div_lt_iff₀ hpiA).mp hβ
      linarith
    have hexp_lt : Real.exp (-2 * Real.pi ^ 2 * A * β) < 1 / 4 := by
      have h4 : (1 / 4 : ℝ) = Real.exp (-2 * Real.log 2) := by
        have hl : -2 * Real.log 2 = Real.log (1 / 4 : ℝ) := by
          have h4eq : (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ (2 : ℕ) := by norm_num
          rw [h4eq, Real.log_pow, Real.log_inv]; ring
        rw [hl, Real.exp_log (by norm_num)]
      rw [h4]
      exact Real.exp_lt_exp.mpr (by linarith)
    set x := Real.exp (-2 * Real.pi ^ 2 * A * β)
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_sq : Real.exp (-4 * Real.pi ^ 2 * A * β) = x ^ (2 : ℕ) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hr_pos : 0 < (u1VillainTruncRatio 1 β N) ^ (2 : ℕ) := by
      rw [u1VillainTrunc1_closed_form β N]
      positivity
    have hquot_lt : u1VillainTruncRatio 1 β N' / (u1VillainTruncRatio 1 β N) ^ (2 : ℕ) < 1 := by
      rw [hrat1 β, hx_sq]
      rw [div_lt_one (by positivity)]
      nlinarith
    exact (div_lt_one hr_pos).mp hquot_lt
  · simp_rw [hrat1]
    have ht2 := hexp_decay (-2 * Real.pi ^ 2 * A) (by nlinarith)
    have ht4 := hexp_decay (-4 * Real.pi ^ 2 * A) (by nlinarith)
    have hnum : Tendsto
        (fun β : ℝ ↦ (1 + 2 * Real.exp (-2 * Real.pi ^ 2 * A * β)) ^ (2 : ℕ))
        atTop (𝓝 ((1 + 2 * (0 : ℝ)) ^ (2 : ℕ))) :=
      (tendsto_const_nhds.add (ht2.const_mul 2)).pow 2
    have hden : Tendsto (fun β : ℝ ↦ 2 * (1 + 2 * Real.exp (-4 * Real.pi ^ 2 * A * β)))
        atTop (𝓝 (2 * (1 + 2 * (0 : ℝ)))) :=
      (tendsto_const_nhds.add (ht4.const_mul 2)).const_mul 2
    have htarget :
        ((1 + 2 * (0 : ℝ)) ^ (2 : ℕ)) / (2 * (1 + 2 * (0 : ℝ))) = (1 / 2 : ℝ) := by
      norm_num
    rw [← htarget]
    exact hnum.div hden (by norm_num)
  · simp_rw [hrat2]
    have ht2 := hexp_decay (-2 * Real.pi ^ 2 * A) (by nlinarith)
    have ht8 := hexp_decay (-8 * Real.pi ^ 2 * A) (by nlinarith)
    have hnum : Tendsto
        (fun β : ℝ ↦ (1 + 2 * Real.exp (-2 * Real.pi ^ 2 * A * β)) ^ (4 : ℕ))
        atTop (𝓝 ((1 + 2 * (0 : ℝ)) ^ (4 : ℕ))) :=
      (tendsto_const_nhds.add (ht2.const_mul 2)).pow 4
    have hden : Tendsto (fun β : ℝ ↦ 8 * (1 + 2 * Real.exp (-8 * Real.pi ^ 2 * A * β)))
        atTop (𝓝 (8 * (1 + 2 * (0 : ℝ)))) :=
      (tendsto_const_nhds.add (ht8.const_mul 2)).const_mul 8
    have htarget :
        ((1 + 2 * (0 : ℝ)) ^ (4 : ℕ)) / (8 * (1 + 2 * (0 : ℝ))) = (1 / 8 : ℝ) := by
      norm_num
    rw [← htarget]
    exact hnum.div hden (by norm_num)

/-! ## Section 2 (`PBSV2`): `(TW)` Equivalences & Order-B Stack-First + Spread-Second Identity -/

/-- **`PBSV2a` (`twStack_iff_ratio_sq_defect_and_fluxOdds`):**
    Exact algebraic equivalence of the four forms of statement `(TW)` (`0 < Z, Zt, Z', Zt'`):
    `Z' * Zt ^ 2 ≤ Zt' * Z ^ 2`, `(Zt / Z) ^ 2 ≤ Zt' / Z'`,
    `boxStepDefect Zt Zt' ≤ boxStepDefect Z Z'`, and the flux-odds subadditivity bound
    `periodicFluxOdds (Zt' / Z') ≤ 2 * u / (1 + u ^ 2)` (`u = periodicFluxOdds (Zt / Z)`). -/
theorem twStack_iff_ratio_sq_defect_and_fluxOdds {Z Zt Z' Zt' : ℝ}
    (hZ : 0 < Z) (hZt : 0 < Zt) (hZ' : 0 < Z') (hZt' : 0 < Zt') :
    let r := Zt / Z
    let r' := Zt' / Z'
    let u := periodicFluxOdds r
    (Z' * Zt ^ (2 : ℕ) ≤ Zt' * Z ^ (2 : ℕ) ↔ r ^ (2 : ℕ) ≤ r') ∧
    (r ^ (2 : ℕ) ≤ r' ↔ boxStepDefect Zt Zt' ≤ boxStepDefect Z Z') ∧
    (r ^ (2 : ℕ) ≤ r' ↔
      periodicFluxOdds r' ≤ 2 * u / (1 + u ^ (2 : ℕ))) := by
  intro r r' u
  have hr_pos : 0 < r := div_pos hZt hZ
  have hr'_pos : 0 < r' := div_pos hZt' hZ'
  have h1r : 0 < 1 + r := by linarith
  have h1r' : 0 < 1 + r' := by linarith
  have h1r2 : 0 < 1 + r ^ (2 : ℕ) := by positivity
  have h1u2 : 0 < 1 + u ^ (2 : ℕ) := by positivity
  have h_two_u : 2 * u / (1 + u ^ (2 : ℕ)) = periodicFluxOdds (r ^ (2 : ℕ)) := by
    dsimp only [u]
    unfold periodicFluxOdds
    field_simp [h1r.ne', h1r2.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [r, r']
    rw [div_pow, div_le_div_iff₀ (pow_pos hZ 2) hZ']
    constructor <;> intro h <;> linarith
  · dsimp only [r, r']
    unfold boxStepDefect
    constructor
    · intro hle
      have hmul : Z' * Zt ^ (2 : ℕ) ≤ Zt' * Z ^ (2 : ℕ) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hZ 2) hZ'] at hle
        linarith
      have hlog := Real.log_le_log (mul_pos hZ' (pow_pos hZt 2)) hmul
      rw [Real.log_mul hZ'.ne' (pow_pos hZt 2).ne',
        Real.log_mul hZt'.ne' (pow_pos hZ 2).ne', Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    · intro hdef
      have hlog : Real.log (Z' * Zt ^ (2 : ℕ)) ≤ Real.log (Zt' * Z ^ (2 : ℕ)) := by
        rw [Real.log_mul hZ'.ne' (pow_pos hZt 2).ne',
          Real.log_mul hZt'.ne' (pow_pos hZ 2).ne', Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have hmul : Z' * Zt ^ (2 : ℕ) ≤ Zt' * Z ^ (2 : ℕ) :=
        (Real.log_le_log_iff (mul_pos hZ' (pow_pos hZt 2))
          (mul_pos hZt' (pow_pos hZ 2))).mp hlog
      rw [div_pow, div_le_div_iff₀ (pow_pos hZ 2) hZ']
      linarith
  · rw [h_two_u]
    unfold periodicFluxOdds
    rw [div_le_div_iff₀ h1r' h1r2]
    constructor <;> intro h <;> nlinarith

private lemma pbsv_congr_sides {α : Type*}
    (F : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], α)
    {N₁ N₂ : Fin 4 → ℕ} [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)]
    (h : N₁ = N₂) :
    @F N₁ i₁ = @F N₂ i₂ := by
  subst h
  congr 1

private lemma pbsv_neZero_update {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] : ∀ a : Fin 3, NeZero (Function.update Ms j X a) := by
  intro a
  by_cases haj : a = j
  · subst haj; simpa using inferInstanceAs (NeZero X)
  · simpa [haj] using inferInstanceAs (NeZero (Ms a))

private lemma pbsv_ratio_sq_exp_defect {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    b₂ / a₂ =
      (b₁ / a₁) ^ (2 : ℕ) * Real.exp (boxStepDefect a₁ a₂ - boxStepDefect b₁ b₂) := by
  unfold boxStepDefect
  rw [Real.exp_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log ha₂, Real.exp_log hb₂,
    two_mul, Real.exp_add, Real.exp_log ha₁,
    two_mul, Real.exp_add, Real.exp_log hb₁]
  field_simp [ha₁.ne', hb₁.ne', ha₂.ne', hb₂.ne']

/-- **`PBSV2b` (`periodicOrderB_stackFirst_spreadSecond_eq` — Exact Order-B Stack-First +
    Spread-Second Periodic-Box Doubling Identity on `Zt` and `wilsonPartition4D`):**
    On any compact group `G`, unitary representation `R`, coupling `0 ≤ β`, side `L ≥ 1`, and
    `(0, 1)`-plane twist `z` (`z 2 = 1, z 3 = 1`, `η 1 = 1, η 2 = 1`), doubling the co-plane
    `(2, 3)` FIRST (`cube4 L → coPlaneHalfBox L → coPlaneDoubledBox L`) and spreading the vortex
    plane `(0, 1)` SECOND (`coPlaneDoubledBox L → timeSpreadCoPlaneBox L / xSpreadCoPlaneBox L →
    cube4 (2 * L)`) gives non-negative co-plane twisted defects and the exact Order-B identity. -/
theorem periodicOrderB_stackFirst_spreadSecond_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hz1 : z (Fin.succ 1) = 1) (hz2 : z (Fin.succ 2) = 1)
    (hη1 : η 1 = 1) (hη2 : η 2 = 1)
    (hodd_co : 0 < twOddPart G (charPlaq G R) β (coPlaneDoubledBox L) z)
    (hodd_mid : 0 < twOddPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z)
    (hodd_2L : 0 < twOddPart G (charPlaq G R) β (cube4 (2 * L)) z) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    let s := charPlaq G R
    let r_L := periodicTwistRatio G s β (cube4 L) z
    let ΔD_stack_B :=
      2 * (boxStepDefect (wilsonPartition4D G s β (cube4 L))
          (wilsonPartition4D G s β (coPlaneHalfBox L)) -
        boxStepDefect (Zt G s β (cube4 L) z) (Zt G s β (coPlaneHalfBox L) z)) +
      (boxStepDefect (wilsonPartition4D G s β (coPlaneHalfBox L))
          (wilsonPartition4D G s β (coPlaneDoubledBox L)) -
        boxStepDefect (Zt G s β (coPlaneHalfBox L) z) (Zt G s β (coPlaneDoubledBox L) z))
    let ΔD_spread_B :=
      2 * (boxStepDefect (twEvenPart G s β (coPlaneDoubledBox L) z)
          (twEvenPart G s β (timeSpreadCoPlaneBox L) z) -
        boxStepDefect (twOddPart G s β (coPlaneDoubledBox L) z)
          (twOddPart G s β (timeSpreadCoPlaneBox L) z)) +
      (boxStepDefect (twEvenPart G s β (xSpreadCoPlaneBox L) z)
          (twEvenPart G s β (cube4 (2 * L)) z) -
        boxStepDefect (twOddPart G s β (xSpreadCoPlaneBox L) z)
          (twOddPart G s β (cube4 (2 * L)) z))
    0 ≤ boxStepDefect (Zt G s β (cube4 L) z) (Zt G s β (coPlaneHalfBox L) z) ∧
    0 ≤ boxStepDefect (Zt G s β (coPlaneHalfBox L) z) (Zt G s β (coPlaneDoubledBox L) z) ∧
    periodicTwistRatio G s β (cube4 (2 * L)) z =
      periodicFluxOdds ((periodicFluxOdds (r_L ^ (4 : ℕ) * Real.exp ΔD_stack_B)) ^ (4 : ℕ) *
        Real.exp ΔD_spread_B) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  let _ : ∀ a : Fin 3, NeZero (![L, L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![L, 2 * L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![L, 2 * L, 2 * L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![2 * L, 2 * L, 2 * L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  -- Co-plane step 1 (`cube4 L → coPlaneHalfBox L`)
  have hsq1 := Zt_coPlane_double_le_sq G R hβ L ![L, L, L] 1 L (X2 := 2 * L) rfl hz hρ hη1
  have hu1_L : cons4 L (Function.update (![L, L, L] : Fin 3 → ℕ) 1 L) = cube4 L := by
    funext μ; fin_cases μ <;> rfl
  have hu1_2L : cons4 L (Function.update (![L, L, L] : Fin 3 → ℕ) 1 (2 * L)) =
      coPlaneHalfBox L := by
    funext μ; fin_cases μ <;> rfl
  have hZt_le1 : Zt G (charPlaq G R) β (coPlaneHalfBox L) z ≤
      (Zt G (charPlaq G R) β (cube4 L) z) ^ 2 := by
    let _ := pbsv_neZero_update (Ms := ![L, L, L]) 1 (2 * L)
    let _ := pbsv_neZero_update (Ms := ![L, L, L]) 1 L
    have hl := pbsv_congr_sides
      (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hu1_2L
    have hr := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hu1_L
    rw [← hl, ← hr]; exact hsq1
  -- Co-plane step 2 (`coPlaneHalfBox L → coPlaneDoubledBox L`)
  have hsq2 := Zt_coPlane_double_le_sq G R hβ L ![L, 2 * L, L] 2 L (X2 := 2 * L) rfl hz hρ hη2
  have hu2_L : cons4 L (Function.update (![L, 2 * L, L] : Fin 3 → ℕ) 2 L) =
      coPlaneHalfBox L := by
    funext μ; fin_cases μ <;> rfl
  have hu2_2L : cons4 L (Function.update (![L, 2 * L, L] : Fin 3 → ℕ) 2 (2 * L)) =
      coPlaneDoubledBox L := by
    funext μ; fin_cases μ <;> rfl
  have hZt_le2 : Zt G (charPlaq G R) β (coPlaneDoubledBox L) z ≤
      (Zt G (charPlaq G R) β (coPlaneHalfBox L) z) ^ 2 := by
    let _ := pbsv_neZero_update (Ms := ![L, 2 * L, L]) 2 (2 * L)
    let _ := pbsv_neZero_update (Ms := ![L, 2 * L, L]) 2 L
    have hl := pbsv_congr_sides
      (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hu2_2L
    have hr := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hu2_L
    rw [← hl, ← hr]; exact hsq2
  have hdef_nn : ∀ {x y : ℝ}, 0 < x → 0 < y → y ≤ x ^ 2 → 0 ≤ boxStepDefect x y :=
    fun {x y} hx hy hle ↦ by
      unfold boxStepDefect
      have hlog := Real.log_le_log hy hle
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  -- Stack-first identity (`r(coPlaneDoubledBox L)`)
  have hstack_eq : periodicTwistRatio G (charPlaq G R) β (coPlaneDoubledBox L) z =
      (periodicTwistRatio G (charPlaq G R) β (cube4 L) z) ^ (4 : ℕ) *
        Real.exp (2 * (boxStepDefect (wilsonPartition4D G (charPlaq G R) β (cube4 L))
              (wilsonPartition4D G (charPlaq G R) β (coPlaneHalfBox L)) -
            boxStepDefect (Zt G (charPlaq G R) β (cube4 L) z)
              (Zt G (charPlaq G R) β (coPlaneHalfBox L) z)) +
          (boxStepDefect (wilsonPartition4D G (charPlaq G R) β (coPlaneHalfBox L))
              (wilsonPartition4D G (charPlaq G R) β (coPlaneDoubledBox L)) -
            boxStepDefect (Zt G (charPlaq G R) β (coPlaneHalfBox L) z)
              (Zt G (charPlaq G R) β (coPlaneDoubledBox L) z))) := by
    unfold periodicTwistRatio
    have s1 := pbsv_ratio_sq_exp_defect
      (wilsonPartition4D_pos G hs β (cube4 L)) (pbsv_Zt_pos G hs β (cube4 L) z)
      (wilsonPartition4D_pos G hs β (coPlaneHalfBox L))
      (pbsv_Zt_pos G hs β (coPlaneHalfBox L) z)
    have s2 := pbsv_ratio_sq_exp_defect
      (wilsonPartition4D_pos G hs β (coPlaneHalfBox L))
      (pbsv_Zt_pos G hs β (coPlaneHalfBox L) z)
      (wilsonPartition4D_pos G hs β (coPlaneDoubledBox L))
      (pbsv_Zt_pos G hs β (coPlaneDoubledBox L) z)
    rw [s1] at s2
    rw [s2, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- Spread-second identity (`coPlaneDoubledBox L → cube4 (2 * L)`)
  have heven_pos : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      0 < twEvenPart G (charPlaq G R) β N z := fun N _ ↦ by
    unfold twEvenPart; linarith [wilsonPartition4D_pos G hs β N, pbsv_Zt_pos G hs β N z]
  have hodds_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      periodicFluxOdds (periodicTwistRatio G (charPlaq G R) β N z) =
        twOddPart G (charPlaq G R) β N z / twEvenPart G (charPlaq G R) β N z := fun N _ ↦ by
    have hZ := wilsonPartition4D_pos G hs β N
    have hZt := pbsv_Zt_pos G hs β N z
    have hZp := heven_pos N
    unfold periodicFluxOdds periodicTwistRatio twOddPart twEvenPart
    have h1r : 1 + Zt G (charPlaq G R) β N z / wilsonPartition4D G (charPlaq G R) β N ≠ 0 := by
      intro h0
      have hmul : wilsonPartition4D G (charPlaq G R) β N *
          (1 + Zt G (charPlaq G R) β N z / wilsonPartition4D G (charPlaq G R) β N) =
          wilsonPartition4D G (charPlaq G R) β N + Zt G (charPlaq G R) β N z := by
        field_simp [hZ.ne']
      rw [h0, mul_zero] at hmul; linarith
    field_simp [hZ.ne', hZp.ne', h1r]
  have hZt_swap : Zt G (charPlaq G R) β (timeSpreadCoPlaneBox L) z =
      Zt G (charPlaq G R) β (xSpreadCoPlaneBox L) z := by
    have hraw := Zt_swap01_eq_of_plane01 G R hβ (2 * L) L (2 * L) (2 * L) hz hρ hz1 hz2 hη1 hη2
    have hl := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z)
      (rfl : timeSpreadCoPlaneBox L = cons4 (2 * L) ![L, 2 * L, 2 * L])
    have hr := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z)
      (rfl : cons4 L ![2 * L, 2 * L, 2 * L] = xSpreadCoPlaneBox L)
    exact hl.trans (hraw.trans hr)
  have hZ_swap : wilsonPartition4D G (charPlaq G R) β (timeSpreadCoPlaneBox L) =
      wilsonPartition4D G (charPlaq G R) β (xSpreadCoPlaneBox L) := by
    have h1 := Zt_swap01_eq_of_plane01 G R hβ (2 * L) L (2 * L) (2 * L)
      (z := 1) (η := fun _ ↦ 1) (fun _ ↦ Subgroup.one_mem _)
      (fun _ ↦ by rw [Pi.one_apply, R.ρ_one, Complex.ofReal_one, one_smul])
      rfl rfl rfl rfl
    simp only [Zt_one] at h1
    have hl := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      wilsonPartition4D G (charPlaq G R) β N)
      (rfl : timeSpreadCoPlaneBox L = cons4 (2 * L) ![L, 2 * L, 2 * L])
    have hr := pbsv_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      wilsonPartition4D G (charPlaq G R) β N)
      (rfl : cons4 L ![2 * L, 2 * L, 2 * L] = xSpreadCoPlaneBox L)
    exact hl.trans (h1.trans hr)
  have heven_swap : twEvenPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z =
      twEvenPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z := by
    unfold twEvenPart; rw [hZ_swap, hZt_swap]
  have hodd_swap : twOddPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z =
      twOddPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z := by
    unfold twOddPart; rw [hZ_swap, hZt_swap]
  have hodd_mid' : 0 < twOddPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z :=
    hodd_swap ▸ hodd_mid
  have hspread_eq : periodicFluxOdds (periodicTwistRatio G (charPlaq G R) β (cube4 (2 * L)) z) =
      (periodicFluxOdds (periodicTwistRatio G (charPlaq G R) β (coPlaneDoubledBox L) z)) ^
          (4 : ℕ) *
        Real.exp (2 * (boxStepDefect (twEvenPart G (charPlaq G R) β (coPlaneDoubledBox L) z)
              (twEvenPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z) -
            boxStepDefect (twOddPart G (charPlaq G R) β (coPlaneDoubledBox L) z)
              (twOddPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z)) +
          (boxStepDefect (twEvenPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z)
              (twEvenPart G (charPlaq G R) β (cube4 (2 * L)) z) -
            boxStepDefect (twOddPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z)
              (twOddPart G (charPlaq G R) β (cube4 (2 * L)) z))) := by
    rw [hodds_eq (cube4 (2 * L)), hodds_eq (coPlaneDoubledBox L)]
    have step1 := pbsv_ratio_sq_exp_defect (heven_pos (coPlaneDoubledBox L)) hodd_co
      (heven_pos (timeSpreadCoPlaneBox L)) hodd_mid
    have step2 := pbsv_ratio_sq_exp_defect (heven_pos (xSpreadCoPlaneBox L)) hodd_mid'
      (heven_pos (cube4 (2 * L))) hodd_2L
    have hmid_eq : twOddPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z /
        twEvenPart G (charPlaq G R) β (xSpreadCoPlaneBox L) z =
        twOddPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z /
        twEvenPart G (charPlaq G R) β (timeSpreadCoPlaneBox L) z := by
      rw [heven_swap, hodd_swap]
    rw [hmid_eq, step1] at step2
    rw [step2, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h1r_2L : 1 + periodicTwistRatio G (charPlaq G R) β (cube4 (2 * L)) z ≠ 0 := by
    have hZ := wilsonPartition4D_pos G hs β (cube4 (2 * L))
    have hZt := pbsv_Zt_pos G hs β (cube4 (2 * L)) z
    unfold periodicTwistRatio
    intro h0
    have hmul : wilsonPartition4D G (charPlaq G R) β (cube4 (2 * L)) *
        (1 + Zt G (charPlaq G R) β (cube4 (2 * L)) z /
          wilsonPartition4D G (charPlaq G R) β (cube4 (2 * L))) =
        wilsonPartition4D G (charPlaq G R) β (cube4 (2 * L)) +
          Zt G (charPlaq G R) β (cube4 (2 * L)) z := by
      field_simp [hZ.ne']
    rw [h0, mul_zero] at hmul; linarith
  refine ⟨hdef_nn (pbsv_Zt_pos G hs β (cube4 L) z)
      (pbsv_Zt_pos G hs β (coPlaneHalfBox L) z) hZt_le1,
    hdef_nn (pbsv_Zt_pos G hs β (coPlaneHalfBox L) z)
      (pbsv_Zt_pos G hs β (coPlaneDoubledBox L) z) hZt_le2,
    ?_⟩
  have hinv := (periodicFluxOdds_involution h1r_2L).symm
  rw [hinv, hspread_eq, hstack_eq]

/-! ## Section 3 (`PBSV3`): Defect-Free Doubling Map, Fixed Point, & Sign-Only Step -/

/-- Defect-free periodic doubling map `r ↦ D(D(r)^4)^4`, where `D(x) = (1 - x) / (1 + x)`. -/
def defectFreeDoublingMap (r : ℝ) : ℝ :=
  (periodicFluxOdds ((periodicFluxOdds r) ^ (4 : ℕ))) ^ (4 : ℕ)

private lemma periodicFluxOdds_strictAntiOn :
    ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 →
      0 ≤ periodicFluxOdds y ∧ periodicFluxOdds y < periodicFluxOdds x ∧
        periodicFluxOdds x ≤ 1 := by
  intro x y hx hxy hy
  unfold periodicFluxOdds
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  refine ⟨div_nonneg (by linarith) hy1.le, ?_, (div_le_one hx1).mpr (by linarith)⟩
  rw [div_lt_div_iff₀ hy1 hx1]
  linarith

private lemma defectFree_poly_pos_on_suprathreshold {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 79 / 121) :
    0 < (1 - u ^ (4 : ℕ)) ^ (4 : ℕ) * (1 + u) - (1 + u ^ (4 : ℕ)) ^ (4 : ℕ) * (1 - u) := by
  have hident :
      (1 - u ^ (4 : ℕ)) ^ (4 : ℕ) * (1 + u) - (1 + u ^ (4 : ℕ)) ^ (4 : ℕ) * (1 - u) =
        2 * u * ((1 - 4 * u ^ (3 : ℕ)) + 2 * u ^ (8 : ℕ) * (3 - 2 * u ^ (3 : ℕ)) +
          u ^ (16 : ℕ)) := by
    ring
  rw [hident]
  have hu16_pos : 0 < u ^ (16 : ℕ) := pow_pos hu0 16
  by_cases h1 : u ≤ 3 / 5
  · have hu3 : u ^ (3 : ℕ) ≤ (3 / 5 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hu0.le h1 3
    have hterm1 : 0 < 1 - 4 * u ^ (3 : ℕ) := by norm_num at hu3; linarith
    have hterm2 : 0 ≤ 2 * u ^ (8 : ℕ) * (3 - 2 * u ^ (3 : ℕ)) :=
      mul_nonneg (by positivity) (by norm_num at hu3; linarith)
    exact mul_pos (by linarith) (by linarith)
  · push Not at h1
    by_cases h2 : u ≤ 16 / 25
    · have hu3 : u ^ (3 : ℕ) ≤ (16 / 25 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hu0.le h2 3
      have hu8 : (3 / 5 : ℝ) ^ (8 : ℕ) ≤ u ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h1.le 8
      have h3sub : 3 - 2 * (16 / 25 : ℝ) ^ (3 : ℕ) ≤ 3 - 2 * u ^ (3 : ℕ) := by linarith
      have hprod : 2 * (3 / 5 : ℝ) ^ (8 : ℕ) * (3 - 2 * (16 / 25 : ℝ) ^ (3 : ℕ)) ≤
          2 * u ^ (8 : ℕ) * (3 - 2 * u ^ (3 : ℕ)) := by
        have h3nn : 0 ≤ 3 - 2 * (16 / 25 : ℝ) ^ (3 : ℕ) := by norm_num
        nlinarith
      have hnum : 0 < (1 - 4 * (16 / 25 : ℝ) ^ (3 : ℕ)) +
          2 * (3 / 5 : ℝ) ^ (8 : ℕ) * (3 - 2 * (16 / 25 : ℝ) ^ (3 : ℕ)) := by norm_num
      exact mul_pos (by linarith) (by linarith)
    · push Not at h2
      have hu3 : u ^ (3 : ℕ) ≤ (79 / 121 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hu0.le hu1 3
      have hu8 : (16 / 25 : ℝ) ^ (8 : ℕ) ≤ u ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h2.le 8
      have h3sub : 3 - 2 * (79 / 121 : ℝ) ^ (3 : ℕ) ≤ 3 - 2 * u ^ (3 : ℕ) := by linarith
      have hprod : 2 * (16 / 25 : ℝ) ^ (8 : ℕ) * (3 - 2 * (79 / 121 : ℝ) ^ (3 : ℕ)) ≤
          2 * u ^ (8 : ℕ) * (3 - 2 * u ^ (3 : ℕ)) := by
        have h3nn : 0 ≤ 3 - 2 * (79 / 121 : ℝ) ^ (3 : ℕ) := by norm_num
        nlinarith
      have hnum : 0 < (1 - 4 * (79 / 121 : ℝ) ^ (3 : ℕ)) +
          2 * (16 / 25 : ℝ) ^ (8 : ℕ) * (3 - 2 * (79 / 121 : ℝ) ^ (3 : ℕ)) := by norm_num
      exact mul_pos (by linarith) (by linarith)

/-- **`PBSV3a` (`defectFreeDoublingMap_strictMono_and_repelling_threshold`):**
    1. `defectFreeDoublingMap 0 = 0`, `defectFreeDoublingMap 1 = 1`, and `defectFreeDoublingMap`
       is strictly increasing on `[0, 1]`;
    2. **Subthreshold hot contraction:** `defectFreeDoublingMap (1 / 10) < 1 / 10` and
       `defectFreeDoublingMap (199 / 1000) < 199 / 1000`, while `1 / 5 < defectFreeDoublingMap
       (1 / 5)`, establishing an interior repelling fixed point
       `r_star ∈ Set.Ioo (199 / 1000) (1 / 5)`;
    3. **Suprathreshold universal expansion:** for EVERY `r ∈ Set.Ico (21 / 100 : ℝ) 1`,
       `r < defectFreeDoublingMap r`. -/
theorem defectFreeDoublingMap_strictMono_and_repelling_threshold :
    defectFreeDoublingMap 0 = 0 ∧
    defectFreeDoublingMap 1 = 1 ∧
    (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
      defectFreeDoublingMap r₁ < defectFreeDoublingMap r₂) ∧
    defectFreeDoublingMap (1 / 10 : ℝ) < 1 / 10 ∧
    (∃ r_star ∈ Set.Ioo (199 / 1000 : ℝ) (1 / 5 : ℝ),
      defectFreeDoublingMap r_star = r_star) ∧
    (∀ r : ℝ, 21 / 100 ≤ r → r < 1 → r < defectFreeDoublingMap r) := by
  have h0 : defectFreeDoublingMap 0 = 0 := by
    unfold defectFreeDoublingMap periodicFluxOdds; norm_num
  have h1 : defectFreeDoublingMap 1 = 1 := by
    unfold defectFreeDoublingMap periodicFluxOdds; norm_num
  have hmono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
      defectFreeDoublingMap r₁ < defectFreeDoublingMap r₂ := by
    intro r₁ r₂ hr₁ hlt hr₂
    obtain ⟨hu₂_nn, hu_lt, hu₁_le⟩ := periodicFluxOdds_strictAntiOn hr₁ hlt hr₂
    have hpow1 : (periodicFluxOdds r₂) ^ (4 : ℕ) < (periodicFluxOdds r₁) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hu_lt hu₂_nn (by norm_num)
    have hpow1_le : (periodicFluxOdds r₁) ^ (4 : ℕ) ≤ 1 := by
      calc (periodicFluxOdds r₁) ^ (4 : ℕ) ≤ 1 ^ (4 : ℕ) :=
            pow_le_pow_left₀ (hu₂_nn.trans hu_lt.le) hu₁_le 4
        _ = 1 := one_pow 4
    obtain ⟨hv₁_nn, hv_lt, _⟩ :=
      periodicFluxOdds_strictAntiOn (pow_nonneg hu₂_nn 4) hpow1 hpow1_le
    exact pow_lt_pow_left₀ hv_lt hv₁_nn (by norm_num)
  have hsub10 : defectFreeDoublingMap (1 / 10 : ℝ) < 1 / 10 := by
    unfold defectFreeDoublingMap periodicFluxOdds; norm_num
  have hsub199 : defectFreeDoublingMap (199 / 1000 : ℝ) < 199 / 1000 := by
    unfold defectFreeDoublingMap periodicFluxOdds; norm_num
  have hsup200 : (1 / 5 : ℝ) < defectFreeDoublingMap (1 / 5 : ℝ) := by
    unfold defectFreeDoublingMap periodicFluxOdds; norm_num
  have hcont_on : ContinuousOn (fun r : ℝ ↦ defectFreeDoublingMap r - r)
      (Set.Icc (199 / 1000 : ℝ) (1 / 5 : ℝ)) := by
    have hc1 : ContinuousOn periodicFluxOdds (Set.Icc (199 / 1000 : ℝ) (1 / 5 : ℝ)) := by
      unfold periodicFluxOdds
      exact (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add continuousOn_id) (fun x hx ↦ by linarith [hx.1])
    have hc2 : ContinuousOn (fun r : ℝ ↦ defectFreeDoublingMap r)
        (Set.Icc (199 / 1000 : ℝ) (1 / 5 : ℝ)) := by
      unfold defectFreeDoublingMap periodicFluxOdds
      refine ContinuousOn.pow ?_ 4
      refine (continuousOn_const.sub (hc1.pow 4)).div
        (continuousOn_const.add (hc1.pow 4)) (fun x _ ↦ by positivity)
    exact hc2.sub continuousOn_id
  have hivt : (0 : ℝ) ∈ (fun r : ℝ ↦ defectFreeDoublingMap r - r) ''
      Set.Icc (199 / 1000 : ℝ) (1 / 5 : ℝ) := by
    apply intermediate_value_Icc (by norm_num) hcont_on
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r_star, hr_mem, hr_eq⟩ := hivt
  have hr_ioo : r_star ∈ Set.Ioo (199 / 1000 : ℝ) (1 / 5 : ℝ) := by
    refine ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩
    · intro heq; subst heq; linarith
    · intro heq; subst heq; linarith
  refine ⟨h0, h1, hmono, hsub10, ⟨r_star, hr_ioo, sub_eq_zero.mp hr_eq⟩, ?_⟩
  intro r hr_lo hr_hi
  set u := periodicFluxOdds r
  have hr_inv : r = periodicFluxOdds u := (periodicFluxOdds_involution (by linarith)).symm
  have hu_pos : 0 < u := by
    dsimp only [u]; unfold periodicFluxOdds; exact div_pos (by linarith) (by linarith)
  have hu_le : u ≤ 79 / 121 := by
    dsimp only [u]; unfold periodicFluxOdds
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpoly := defectFree_poly_pos_on_suprathreshold hu_pos hu_le
  have hdf_u : defectFreeDoublingMap r =
      (1 - u ^ (4 : ℕ)) ^ (4 : ℕ) / (1 + u ^ (4 : ℕ)) ^ (4 : ℕ) := by
    unfold defectFreeDoublingMap
    change (periodicFluxOdds (u ^ (4 : ℕ))) ^ (4 : ℕ) = _
    unfold periodicFluxOdds
    rw [div_pow]
  rw [hdf_u, hr_inv]
  unfold periodicFluxOdds
  rw [lt_div_iff₀ (pow_pos (by positivity) 4), div_mul_eq_mul_div,
    div_lt_iff₀ (by linarith)]
  linarith

/-- **`PBSV3b` (`dyadicTwistRatioStepLaw_of_suprathreshold_signOnly` — Suprathreshold Sign-Only
    Defects Imply `DyadicTwistRatioStepLaw`):**
    If a dyadic twist-ratio sequence `r_box : ℕ → ℝ` (`r_box k ≤ 1`) starts above
    `21 / 100 ≤ r_box 0` and obeys `defectFreeDoublingMap (r_box k) ≤ r_box (k + 1)` at
    each step (which holds automatically under EITHER Order A OR Order B whenever `ΔD_spread ≤ 0`
    and `0 ≤ ΔD_stack`, with **zero positive defect size required**), then for every bar
    `0 < y_bar ≤ 79 / 100`, some `δ > 0` satisfies `DyadicTwistRatioStepLaw r_box y_bar δ`
    and `∃ K, 1 - y_bar ≤ r_box K`. -/
theorem dyadicTwistRatioStepLaw_of_suprathreshold_signOnly
    {r_box : ℕ → ℝ} {y_bar : ℝ}
    (hy_pos : 0 < y_bar) (hy_hi : y_bar ≤ 79 / 100)
    (hr0 : 21 / 100 ≤ r_box 0) (hr_le1 : ∀ k : ℕ, r_box k ≤ 1)
    (hstep_df : ∀ k : ℕ, defectFreeDoublingMap (r_box k) ≤ r_box (k + 1)) :
    ∃ δ : ℝ, DyadicTwistRatioStepLaw r_box y_bar δ ∧
      (∃ K : ℕ, 1 - y_bar ≤ r_box K) := by
  obtain ⟨_, h1, hmono, _, _, hsup⟩ := defectFreeDoublingMap_strictMono_and_repelling_threshold
  have hI_nonempty : (Set.Icc (21 / 100 : ℝ) (1 - y_bar)).Nonempty :=
    ⟨21 / 100, le_rfl, by linarith⟩
  have hcont_gap : ContinuousOn (fun r : ℝ ↦ defectFreeDoublingMap r - r)
      (Set.Icc (21 / 100 : ℝ) (1 - y_bar)) := by
    have hc1 : ContinuousOn periodicFluxOdds (Set.Icc (21 / 100 : ℝ) (1 - y_bar)) := by
      unfold periodicFluxOdds
      exact (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add continuousOn_id) (fun x hx ↦ by linarith [hx.1])
    have hc2 : ContinuousOn defectFreeDoublingMap (Set.Icc (21 / 100 : ℝ) (1 - y_bar)) := by
      unfold defectFreeDoublingMap periodicFluxOdds
      refine ContinuousOn.pow ?_ 4
      refine (continuousOn_const.sub (hc1.pow 4)).div
        (continuousOn_const.add (hc1.pow 4)) (fun x _ ↦ by positivity)
    exact hc2.sub continuousOn_id
  obtain ⟨r_min, hr_min_mem, hr_min_le⟩ :=
    isCompact_Icc.exists_isMinOn hI_nonempty hcont_gap
  set δ := defectFreeDoublingMap r_min - r_min
  have hδ_pos : 0 < δ := sub_pos.mpr (hsup r_min hr_min_mem.1 (by linarith [hr_min_mem.2]))
  have hr_ge21 : ∀ k : ℕ, 21 / 100 ≤ r_box k := by
    intro k
    induction k with
    | zero => exact hr0
    | succ k ih =>
      have hk1 := hr_le1 k
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · have hdf1 : defectFreeDoublingMap (r_box k) = 1 := by rw [heq, h1]
        linarith [hstep_df k]
      · have hexp := hsup (r_box k) ih hlt
        linarith [hstep_df k]
  have hlaw : DyadicTwistRatioStepLaw r_box y_bar δ := by
    refine ⟨hδ_pos, hy_pos, by linarith, by linarith,
      fun k hk_le ↦ ⟨?_, fun hk_gt ↦ ?_⟩⟩
    · have hmem : r_box k ∈ Set.Icc (21 / 100 : ℝ) (1 - y_bar) := ⟨hr_ge21 k, hk_le⟩
      have hmin : δ ≤ defectFreeDoublingMap (r_box k) - r_box k := hr_min_le hmem
      linarith [hstep_df k]
    · have hk1 := hr_le1 k
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · have hdf1 : defectFreeDoublingMap (r_box k) = 1 := by rw [heq, h1]
        linarith [hstep_df k]
      · have hexp := hsup (r_box k) (hr_ge21 k) hlt
        linarith [hstep_df k]
  exact ⟨δ, hlaw, exists_dyadic_twistRatio_above_bar hlaw hr_le1⟩

/-! ## Section 4 (`PBSV4`): `SU(2)` Twist-Eater Centralizer Rigidity & Co-Plane Sublinear Limit -/

/-- **`PBSV4a` (`su2_eater_centralizer_eq_center` — Zero-Moduli Rigidity of `'t Hooft`'s `SU(2)`
    Twist Eater vs Commutative Full-Group Centralizer):**
    1. An element `g : SU2Group` commutes with both `su2DiagI` (`su2EaterP`) and `su2Swap` if and
       only if `g = 1 ∨ g = su2NegOne` (`0` continuous parameters; only the 2-element center
       `{±I_2}` survives along each transverse torus axis);
    2. By contrast, `su2DiagI` itself commutes with `1` (the untwisted holonomy) while
       `su2DiagI ≠ 1 ∧ su2DiagI ≠ su2NegOne`, witnessing the extra untwisted Cartan toron
       freedom absent in the twisted sector. -/
theorem su2_eater_centralizer_eq_center :
    (∀ g : SU2Group,
      (g * Aperanton.LatticeGaugeModel4D.su2DiagI =
          Aperanton.LatticeGaugeModel4D.su2DiagI * g ∧
        g * su2Swap = su2Swap * g) ↔
      (g = 1 ∨ g = su2NegOne)) ∧
    (Aperanton.LatticeGaugeModel4D.su2DiagI ≠ 1 ∧
      Aperanton.LatticeGaugeModel4D.su2DiagI ≠ su2NegOne) := by
  have hne1 : Aperanton.LatticeGaugeModel4D.su2DiagI ≠ 1 := by
    intro h
    have h00 : (Aperanton.LatticeGaugeModel4D.su2DiagI.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by rw [h]; rfl
    change Complex.I = (1 : ℂ) at h00
    have him := congrArg Complex.im h00
    simp at him
  have hne_neg : Aperanton.LatticeGaugeModel4D.su2DiagI ≠ su2NegOne := by
    intro h
    have h00 : (Aperanton.LatticeGaugeModel4D.su2DiagI.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (su2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by rw [h]
    have hneg00 : (su2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -1 := by
      rw [su2NegOne_eq_su2DiagI_sq, sq]
      change (!![Complex.I, (0 : ℂ); 0, -Complex.I] *
        !![Complex.I, (0 : ℂ); 0, -Complex.I]) 0 0 = -1
      rw [matrix_mul_fin2]
      simp
    rw [hneg00] at h00
    change Complex.I = (-1 : ℂ) at h00
    have him := congrArg Complex.im h00
    simp at him
  refine ⟨fun g ↦ ⟨?_, ?_⟩, ⟨hne1, hne_neg⟩⟩
  · rintro ⟨hc1, hc2⟩
    have hm1 : (g.1 : Matrix (Fin 2) (Fin 2) ℂ) * !![Complex.I, 0; 0, -Complex.I] =
        !![Complex.I, 0; 0, -Complex.I] * (g.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg (fun x : SU2Group ↦ (x.1 : Matrix (Fin 2) (Fin 2) ℂ)) hc1
    have hm2 : (g.1 : Matrix (Fin 2) (Fin 2) ℂ) * !![(0 : ℂ), -1; 1, 0] =
        !![(0 : ℂ), -1; 1, 0] * (g.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg (fun x : SU2Group ↦ (x.1 : Matrix (Fin 2) (Fin 2) ℂ)) hc2
    set M : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
    have hM_eta : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := Matrix.eta_fin_two M
    rw [hM_eta, matrix_mul_fin2, matrix_mul_fin2] at hm1 hm2
    have h01_eq : M 0 1 * (-Complex.I) = Complex.I * M 0 1 := by
      have := congrFun (congrFun hm1 0) 1; simpa using this
    have h10_eq : M 1 0 * Complex.I = (-Complex.I) * M 1 0 := by
      have := congrFun (congrFun hm1 1) 0; simpa using this
    have hI_ne : (2 : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero two_ne_zero Complex.I_ne_zero
    have h01 : M 0 1 = 0 := by
      have h : (2 : ℂ) * Complex.I * M 0 1 = 0 := by linear_combination -h01_eq
      exact (mul_eq_zero.mp h).resolve_left hI_ne
    have h10 : M 1 0 = 0 := by
      have h : (2 : ℂ) * Complex.I * M 1 0 = 0 := by linear_combination h10_eq
      exact (mul_eq_zero.mp h).resolve_left hI_ne
    have hdiag : M 0 0 = M 1 1 := by
      have h : -M 0 0 = -M 1 1 := by
        have := congrFun (congrFun hm2 0) 1; simpa using this
      linear_combination -h
    have hdet : M.det = 1 := g.2
    rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hdet
    have hsq : M 0 0 ^ (2 : ℕ) = 1 := by linear_combination hdet
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left
      apply Subtype.ext; apply Subtype.ext
      change M = 1
      rw [hM_eta, matrix_one_fin2, ← hdiag, hpos, h01, h10]
    · right
      apply Subtype.ext; apply Subtype.ext
      change M = (su2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ)
      have hneg_mat : (su2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(-1 : ℂ), 0; 0, -1] := by
        rw [su2NegOne_eq_su2DiagI_sq, sq]
        change !![Complex.I, (0 : ℂ); 0, -Complex.I] * !![Complex.I, (0 : ℂ); 0, -Complex.I] = _
        rw [matrix_mul_fin2]
        simp
      rw [hM_eta, hneg_mat, ← hdiag, hneg, h01, h10]
  · rintro (rfl | rfl)
    · simp
    · exact ⟨(Subgroup.mem_center_iff.mp su2NegOne_mem_center _).symm,
        (Subgroup.mem_center_iff.mp su2NegOne_mem_center _).symm⟩

/-- **`PBSV4b` (`su2_coPlaneStack_log_ratio_sublinear`):**
    Directly on `Zt SU2Group` and `wilsonPartition4D SU2Group` (`linkHaar4D SU2Group`), for every
    temporal twist `a : SU2Twists` and every pair of 4D periodic boxes `N, N'`, the `(TW)`
    co-plane stacking log-ratio per unit coupling vanishes as `β → ∞`:
    `β⁻¹ * log(r(N') / r(N)^2) → 0`. -/
theorem su2_coPlaneStack_log_ratio_sublinear
    (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (a : SU2Twists) :
    let s₀ := charPlaq SU2Group su2FundRep
    Tendsto (fun β : ℝ ↦
      β⁻¹ * Real.log (periodicTwistRatio SU2Group s₀ β N' (su2Twist a) /
        (periodicTwistRatio SU2Group s₀ β N (su2Twist a)) ^ (2 : ℕ))) atTop (𝓝 0) := by
  intro s₀
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have htN := su2_vortexFreeEnergy_sublinear (N := N) a
  have htN' := su2_vortexFreeEnergy_sublinear (N := N') a
  have hcomb : Tendsto (fun β : ℝ ↦
      2 * (β⁻¹ * Real.log (wilsonPartition4D SU2Group s₀ β N /
        Zt SU2Group s₀ β N (su2Twist a))) -
      (β⁻¹ * Real.log (wilsonPartition4D SU2Group s₀ β N' /
        Zt SU2Group s₀ β N' (su2Twist a)))) atTop (𝓝 (2 * (0 : ℝ) - 0)) :=
    (htN.const_mul 2).sub htN'
  norm_num at hcomb
  refine hcomb.congr fun β ↦ ?_
  have hZN := wilsonPartition4D_pos SU2Group hs₀ β N
  have hZtN := pbsv_Zt_pos SU2Group hs₀ β N (su2Twist a)
  have hZN' := wilsonPartition4D_pos SU2Group hs₀ β N'
  have hZtN' := pbsv_Zt_pos SU2Group hs₀ β N' (su2Twist a)
  have hrN_pos : 0 < periodicTwistRatio SU2Group s₀ β N (su2Twist a) := div_pos hZtN hZN
  have hrN'_pos : 0 < periodicTwistRatio SU2Group s₀ β N' (su2Twist a) := div_pos hZtN' hZN'
  rw [Real.log_div hZN.ne' hZtN.ne', Real.log_div hZN'.ne' hZtN'.ne',
    Real.log_div hrN'_pos.ne' (pow_pos hrN_pos 2).ne', Real.log_pow]
  unfold periodicTwistRatio
  rw [Real.log_div hZtN'.ne' hZN'.ne', Real.log_div hZtN.ne' hZN.ne']
  push_cast
  ring

end

end Aperanton.PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D
