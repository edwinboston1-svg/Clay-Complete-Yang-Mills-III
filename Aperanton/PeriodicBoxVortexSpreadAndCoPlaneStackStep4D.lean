/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D
import Aperanton.KovacsTomboulisCosetTwistIdentity4D
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-!
# Periodic-Box Vortex-Plane Spreading + Co-Plane Stacking Step Identity, Circle Cancellation, and
  `SU(2)` Twist-Eating Consumer (`Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D`,
  `PBVS1`–`PBVS3`)

Serves `CURRENT STEP: 1.1.C2.e` of
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md` (staked prior to
authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md`, Section 6).

`W = 0`: discrete ’t Hooft aspect-ratio scaling on `Circle`, reflection/Gram positivity of
magnetically twisted 3D slice insertions (`insGram_posSemidef`), `(0 ↔ 1)` axis-swap trace
symmetry, and Walsh–Hadamard sector contraction. Zero proof holes, zero custom postulates, zero
kernel-bypass evaluators, zero direct `Mathlib.*` imports.

## What this file proves

1. **`PBVS1` (Circle Group `U(1)` Value Written First — Exact `Step A + Step B` Cancellation &
   `-3 log 2` Villain Co-Plane Defect Shift):**
   - Defines the 4D `Circle` harmonic twist-ratio model
     `u1AspectTwistRatio β N = exp(-π^2 * β * ((N 2 * N 3) / (N 0 * N 1)))` (matching `TVSD2`'s
     `u1HarmonicTwistRatio β L = exp(-π^2 * β)` on `cube4 L` and bounding `Zt Circle / Z` from
     below on `boxHalf4D L`) and the truncated Villain periodic-toron ratio
     `u1VillainTruncRatio M β N`;
   - **Step A (`cube4 L → vortexDoubledBox L = ![2*L, 2*L, L, L]`):**
     `u1AspectTwistRatio β (vortexDoubledBox L) =
       (u1AspectTwistRatio β (cube4 L)) ^ (1 / 4 : ℝ)`
     (strictly larger than `u1AspectTwistRatio β (cube4 L)` for all `0 < β`);
   - **Step B (`vortexDoubledBox L → cube4 (2 * L)`):**
     `u1AspectTwistRatio β (cube4 (2 * L)) = (u1AspectTwistRatio β (vortexDoubledBox L)) ^ 4 =
     u1AspectTwistRatio β (cube4 L)` and `u1VillainTruncRatio M β (cube4 (2 * L)) =
     u1VillainTruncRatio M β (cube4 L)` (**exact zero net gain** under 4D symmetric box doubling),
     with the 2-fold half-integer Villain flux degeneracy `m ∈ {-1, 0}` producing the exact
     co-plane factor `(2 * q ^ (1 / 16 : ℝ)) ^ 4 * exp(-3 * log 2) = 2 * q ^ (1 / 4 : ℝ)`.
2. **`PBVS2` (General-Group Periodic-Box Positivity, `(0 ↔ 1)` Swap, Co-Plane Twisted Defect
   Non-Negativity, and Exact `Step A` + `Step B` Identities):**
   - `Zt_pos`: unconditional strict positivity `0 < Zt G s β N z` on every periodic 4-torus `N`
     (including odd sides such as `cube4 3`) and every `β : ℝ`;
   - `Zt_swap01_eq_of_plane01`: for every `(0, 1)`-plane twist `z` (`z 2 = 1, z 3 = 1`),
     `Zt G (charPlaq G R) β (cons4 T ![X, L₂, L₃]) z =
     Zt G (charPlaq G R) β (cons4 X ![T, L₂, L₃]) z`;
   - `Zt_coPlane_double_le_sq` & `coPlaneTwistedDefect_nonneg`: along any co-plane spatial axis
     `j` with `η j = 1`, `Zt ... (2 * X) ≤ (Zt ... X) ^ 2` (`0 ≤ coPlaneTwistedDefect`);
   - `periodicStepA_fluxOdds_eq` & `periodicStepB_twistRatio_eq`: exact decomposition of
     `cube4 L → vortexDoubledBox L` (fourth-power flux-odds contraction times vortex spread defect
     exponent) and `vortexDoubledBox L → cube4 (2 * L)` (fourth-power twist-ratio compression
     times co-plane stacking defect shift `ΔD_stack`).
3. **`PBVS3` (Combined `cube4 L → cube4 (2 * L)` Identity, Typed Periodic-Box Step Hypothesis of
   `1.1.C2.e`, Circle Foil Refutation, & `SU(2)` Consumer to `(UNB)`):**
   - `periodicCubeDouble_twistRatio_eq`: exact end-to-end formula relating
     `periodicTwistRatio ... (cube4 (2 * L))` to `periodicTwistRatio ... (cube4 L)`,
     vortex-plane spreading defect, and co-plane stacking defect;
   - `PeriodicBoxTwistStepAtCouplingHyp`: the typed one-coupling periodic-box twist step law,
     proved FALSE for `u1AspectTwistRatio` at every `β > 0`, and welded for `SU2Group` (via
     rotational symmetry of the three `(0, b+1)` single-plane twists + `SXN2` Walsh dominance or
     all-`a` twist step) into `fluxSum ≤ 1 / 325` and `UnboundedCold`.

## What this file does not prove (`Law 51`)

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED.
- `PeriodicBoxTwistStepAtCouplingHyp` and `SectorCold ... 0 (1 / 160)` are explicit hypotheses in
  `PBVS3`: while `PoC-1` (`poc1.out`, `nmax = 4, 6`) verifies `D - D^{tw} > 0` on continuous
  `SU(2)` across `b ∈ [0.05, 2.0]`, proving `PeriodicBoxTwistStepAtCouplingHyp` at all large sides
  `L` on 4D Wilson `SU(2)` remains open.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold

noncomputable section

/-! ## Section 1 (`PBVS1`): Circle Group `U(1)` Aspect-Ratio & Villain Doubling Cancellation -/

/-- Intermediate 4-torus `![2 * L, L, L, L]` after doubling axis `0` of `cube4 L`. -/
def timeDoubledCube4 (L : ℕ) : Fin 4 → ℕ :=
  cons4 (2 * L) ![L, L, L]

/-- Intermediate 4-torus `![L, 2 * L, L, L]` after doubling axis `1` of `cube4 L`. -/
def xDoubledCube4 (L : ℕ) : Fin 4 → ℕ :=
  cons4 L ![2 * L, L, L]

/-- Intermediate 4-torus `![2 * L, 2 * L, L, L]` obtained after Step A (doubling the `(0, 1)`
    vortex plane while keeping the `(2, 3)` co-plane at side `L`). -/
def vortexDoubledBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 (2 * L) ![2 * L, L, L]

/-- Intermediate 4-torus `![2 * L, 2 * L, 2 * L, L]` partway through Step B. -/
def halfCoPlaneDoubledBox (L : ℕ) : Fin 4 → ℕ :=
  cons4 (2 * L) ![2 * L, 2 * L, L]

instance timeDoubledCube4_neZero (L : ℕ) [NeZero L] : ∀ μ, NeZero (timeDoubledCube4 L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [timeDoubledCube4, cons4]; omega⟩

instance xDoubledCube4_neZero (L : ℕ) [NeZero L] : ∀ μ, NeZero (xDoubledCube4 L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [xDoubledCube4, cons4]; omega⟩

instance vortexDoubledBox_neZero (L : ℕ) [NeZero L] : ∀ μ, NeZero (vortexDoubledBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [vortexDoubledBox, cons4]; omega⟩

instance halfCoPlaneDoubledBox_neZero (L : ℕ) [NeZero L] :
    ∀ μ, NeZero (halfCoPlaneDoubledBox L μ) := by
  intro μ
  have hL : 0 < L := NeZero.pos L
  fin_cases μ <;> exact ⟨by simp [halfCoPlaneDoubledBox, cons4]; omega⟩

/-- Aspect ratio `(N 2 * N 3) / (N 0 * N 1)` governing 4D abelian `(0, 1)` spread-vortex action. -/
def coPlaneOverVortexArea (N : Fin 4 → ℕ) : ℝ :=
  ((N 2 : ℝ) * (N 3 : ℝ)) / ((N 0 : ℝ) * (N 1 : ℝ))

/-- `4D U(1)` (`Circle`) harmonic `(0, 1)` twist ratio `exp(-π^2 * β * (N_2 N_3) / (N_0 N_1))`. -/
def u1AspectTwistRatio (β : ℝ) (N : Fin 4 → ℕ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * β * coPlaneOverVortexArea N)

/-- Truncated `4D U(1)` Villain periodic-toron `(0, 1)` twist ratio summing topological sectors
    `m ∈ [-M, M - 1]` (twisted `m + 1/2`) over `m ∈ [-M, M]` (untwisted `m`). -/
def u1VillainTruncRatio (M : ℕ) (β : ℝ) (N : Fin 4 → ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
      Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * ((m : ℝ) + 1 / 2) ^ 2)) /
    (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Real.exp (-2 * Real.pi ^ 2 * β * coPlaneOverVortexArea N * (m : ℝ) ^ 2))

private lemma coPlaneOverVortexArea_cube4 (L : ℕ) [NeZero L] :
    coPlaneOverVortexArea (cube4 L) = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  unfold coPlaneOverVortexArea cube4
  exact div_self (mul_ne_zero hL hL)

private lemma coPlaneOverVortexArea_vortexDoubled (L : ℕ) [NeZero L] :
    coPlaneOverVortexArea (vortexDoubledBox L) = 1 / 4 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h0 : vortexDoubledBox L 0 = 2 * L := rfl
  have h1 : vortexDoubledBox L 1 = 2 * L := rfl
  have h2 : vortexDoubledBox L 2 = L := rfl
  have h3 : vortexDoubledBox L 3 = L := rfl
  unfold coPlaneOverVortexArea
  rw [h0, h1, h2, h3]
  push_cast
  have hLL : (L : ℝ) * (L : ℝ) ≠ 0 := mul_ne_zero hL hL
  field_simp [hLL]
  ring

/-- **`PBVS1a` (`u1AspectTwistRatio_stepA_stepB_cancel` — Circle Group Value Written First):**
    1. On `cube4 L`, `u1AspectTwistRatio β (cube4 L) = u1HarmonicTwistRatio β L =
       exp(-π^2 * β)`;
    2. **Step A (`cube4 L → vortexDoubledBox L`):** raises `u1AspectTwistRatio` to the `(1 / 4)`
       power (strictly increasing toward `1` for every `0 < β`);
    3. **Step B (`vortexDoubledBox L → cube4 (2 * L)`):** raises the Step-A value to the `4`-th
       power, canceling Step A identically so `u1AspectTwistRatio β (cube4 (2 * L)) =
       u1AspectTwistRatio β (cube4 L) < 1` for all `0 < β`. -/
theorem u1AspectTwistRatio_stepA_stepB_cancel (β : ℝ) (L : ℕ) [NeZero L] :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    u1AspectTwistRatio β (cube4 L) = u1HarmonicTwistRatio β L ∧
    u1AspectTwistRatio β (vortexDoubledBox L) =
      (u1AspectTwistRatio β (cube4 L)) ^ (1 / 4 : ℝ) ∧
    u1AspectTwistRatio β (cube4 (2 * L)) =
      (u1AspectTwistRatio β (vortexDoubledBox L)) ^ (4 : ℕ) ∧
    u1AspectTwistRatio β (cube4 (2 * L)) = u1AspectTwistRatio β (cube4 L) ∧
    (0 < β → u1AspectTwistRatio β (cube4 L) < u1AspectTwistRatio β (vortexDoubledBox L) ∧
      u1AspectTwistRatio β (cube4 (2 * L)) < 1) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hcubeL : u1AspectTwistRatio β (cube4 L) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio
    rw [coPlaneOverVortexArea_cube4 L, mul_one]
  have hcube2L : u1AspectTwistRatio β (cube4 (2 * L)) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio
    rw [coPlaneOverVortexArea_cube4 (2 * L), mul_one]
  have hvort : u1AspectTwistRatio β (vortexDoubledBox L) =
      Real.exp (-Real.pi ^ 2 * β * (1 / 4 : ℝ)) := by
    unfold u1AspectTwistRatio
    rw [coPlaneOverVortexArea_vortexDoubled L]
  refine ⟨?_, ?_, ?_, ?_, fun hβ ↦ ⟨?_, ?_⟩⟩
  · rw [hcubeL]; rfl
  · rw [hvort, hcubeL, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  · rw [hcube2L, hvort, ← Real.exp_nat_mul]
    congr 1; ring
  · rw [hcube2L, hcubeL]
  · rw [hcubeL, hvort]
    apply Real.exp_lt_exp.mpr
    have hpi2 : 0 < Real.pi ^ 2 * β := mul_pos (sq_pos_of_pos Real.pi_pos) hβ
    linarith
  · rw [hcube2L]
    have hpi2 : 0 < Real.pi ^ 2 * β := mul_pos (sq_pos_of_pos Real.pi_pos) hβ
    exact Real.exp_lt_one_iff.mpr (by linarith)

/-- **`PBVS1b` (`u1VillainTruncRatio_cube4_double_invariant`):**
    The Villain periodic-toron twist ratio `u1VillainTruncRatio M β` is strictly invariant under
    4D symmetric doubling `cube4 L → cube4 (2 * L)` at every truncation `M`, coupling `β`, and
    side `L`, and the 2-fold Villain half-flux degeneracy (`2 * q ^ (1 / 16)`) produces the exact
    Step-B defect factor `exp(-3 * log 2) = 1 / 8`. -/
theorem u1VillainTruncRatio_cube4_double_invariant (M : ℕ) (β : ℝ) (L : ℕ) [NeZero L]
    {q : ℝ} (hq : 0 < q) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    u1VillainTruncRatio M β (cube4 (2 * L)) = u1VillainTruncRatio M β (cube4 L) ∧
    (2 * q ^ (1 / 16 : ℝ)) ^ (4 : ℕ) * Real.exp (-3 * Real.log 2) = 2 * q ^ (1 / 4 : ℝ) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  refine ⟨?_, ?_⟩
  · unfold u1VillainTruncRatio
    rw [coPlaneOverVortexArea_cube4 (2 * L), coPlaneOverVortexArea_cube4 L]
  · have hexp : Real.exp (-3 * Real.log 2) = 1 / 8 := by
      have h3 : -3 * Real.log 2 = Real.log ((2 : ℝ)⁻¹ ^ (3 : ℕ)) := by
        rw [Real.log_pow, Real.log_inv]; ring
      rw [h3, Real.exp_log (by norm_num)]
      norm_num
    have hpow : (q ^ (1 / 16 : ℝ)) ^ (4 : ℕ) = q ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (q ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hq.le]
      norm_num
    rw [mul_pow, hpow, hexp]
    ring

/-! ## Section 2 (`PBVS2`): General-Group Positivity, `(0 ↔ 1)` Swap & Steps A/B -/

private lemma pbvs_congr_sides {α : Type*}
    (F : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], α)
    {N₁ N₂ : Fin 4 → ℕ} [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)]
    (h : N₁ = N₂) :
    @F N₁ i₁ = @F N₂ i₂ := by
  subst h
  congr 1

private lemma pbvs_neZero_update {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] : ∀ a : Fin 3, NeZero (Function.update Ms j X a) := by
  intro a
  by_cases haj : a = j
  · subst haj; simpa using inferInstanceAs (NeZero X)
  · simpa [haj] using inferInstanceAs (NeZero (Ms a))

private lemma pbvs_continuous_plaqHol3D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} (p : Plaquette3D M) :
    Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
  (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

private lemma pbvs_exp_plaq_spatial_double {d : ℕ} (β : ℝ) (T : ℕ) [NeZero T]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X X2 : ℕ) [NeZero X] [NeZero X2] (hX2 : X2 = 2 * X) :
    letI := pbvs_neZero_update (Ms := Ms) j X
    letI := pbvs_neZero_update (Ms := Ms) j X2
    Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X2))) : ℝ) *
        (β * ((d : ℝ) + 1))) =
      (Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X))) : ℝ) *
        (β * ((d : ℝ) + 1)))) ^ 2 := by
  let _ := pbvs_neZero_update (Ms := Ms) j X
  let _ := pbvs_neZero_update (Ms := Ms) j X2
  rw [sq, ← Real.exp_add]
  congr 1
  have hprod : ∀ Y : ℕ, (∏ i : Fin 4, cons4 T (Function.update Ms j Y) i) =
      T * (Y * ∏ a ∈ Finset.univ.erase j, Ms a) := by
    intro Y
    rw [Fin.prod_univ_succ, cons4_zero]
    simp only [cons4_succ]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [card_plaquette4D, card_plaquette4D, hprod X2, hprod X, hX2]
  push_cast
  ring

/-- Flux-odds variable `u = (1 - r) / (1 + r) = (Z - Zt) / (Z + Zt)`. -/
def periodicFluxOdds (r : ℝ) : ℝ :=
  (1 - r) / (1 + r)

/-- Inverse Möbius transform `r = (1 - u) / (1 + u)` (`periodicFluxOdds` is an involution). -/
lemma periodicFluxOdds_involution {r : ℝ} (hr : 1 + r ≠ 0) :
    periodicFluxOdds (periodicFluxOdds r) = r := by
  unfold periodicFluxOdds
  have hden : 1 + (1 - r) / (1 + r) ≠ 0 := by
    intro h0
    have h1 : (1 + r) * (1 + (1 - r) / (1 + r)) = 2 := by field_simp [hr]; ring
    rw [h0, mul_zero] at h1
    norm_num at h1
  field_simp [hr, hden]
  ring

/-- Logarithmic doubling defect `2 log f(N₁) - log f(N₂)` between positive box evaluations. -/
def boxStepDefect (f₁ f₂ : ℝ) : ℝ :=
  2 * Real.log f₁ - Real.log f₂

private lemma ratio_sq_exp_defect {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    b₂ / a₂ =
      (b₁ / a₁) ^ (2 : ℕ) * Real.exp (boxStepDefect a₁ a₂ - boxStepDefect b₁ b₂) := by
  unfold boxStepDefect
  rw [Real.exp_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log ha₂, Real.exp_log hb₂,
    two_mul, Real.exp_add, Real.exp_log ha₁,
    two_mul, Real.exp_add, Real.exp_log hb₁]
  field_simp [ha₁.ne', hb₁.ne', ha₂.ne', hb₂.ne']

section GeneralPeriodicBox

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`PBVS2a` (`Zt_pos` — unconditional on every torus `N`, odd or even):**
    For every compact group `G`, continuous plaquette function `s`, coupling `β`, lattice `N`,
    and twist `z : Fin 4 → G`, `0 < Zt G s β N z`. -/
theorem Zt_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    0 < Zt G s β N z :=
  twPartition_pos G hs β N (timeTwist 0 z)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma pbvs_spatWeight3D_ge_one {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (V : Link3D M → G) :
    1 ≤ spatWeight3D G R β K V := by
  unfold spatWeight3D
  exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl (fun _ _ ↦ (wPoly_bounds G R hβ K _).1)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma pbvs_magSliceRatio_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (j : Fin 3) (z : Fin 4 → G)
    (V : Link3D M → G) :
    0 ≤ magSliceRatio G R β K j z V := by
  unfold magSliceRatio magSpatWeight3D
  refine div_nonneg
    (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
    (le_trans zero_le_one (pbvs_spatWeight3D_ge_one G R hβ K V))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma pbvs_continuous_magSliceRatio {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (j : Fin 3) (z : Fin 4 → G) :
    Continuous (magSliceRatio G R β K j z : (Link3D M → G) → ℝ) := by
  unfold magSliceRatio magSpatWeight3D spatWeight3D
  have hnum : Continuous (fun V : Link3D M → G ↦
      ∏ p3 : Plaquette3D M, wPoly G R β K (magPlaqTwist j z p3 * plaquetteHolonomy3D V p3)) :=
    continuous_finsetProd _ fun p3 _ ↦
      (continuous_wPoly G R β K).comp (continuous_const.mul (pbvs_continuous_plaqHol3D G p3))
  have hden : Continuous (fun V : Link3D M → G ↦
      ∏ p3 : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p3)) :=
    continuous_finsetProd _ fun p3 _ ↦
      (continuous_wPoly G R β K).comp (pbvs_continuous_plaqHol3D G p3)
  refine hnum.div hden fun V ↦ ?_
  have h1 := pbvs_spatWeight3D_ge_one G R hβ K V
  unfold spatWeight3D at h1
  linarith

omit [T2Space G] [SecondCountableTopology G] in
private lemma pbvs_insGram_one_eq_gramSlice {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    insGram G M R β (K := K) (fun _ ↦ 1) = gramSlice G M R β (K := K) := by
  ext Γ Δ
  unfold insGram gramSlice
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  ring

/-- **`PBVS2b` (`Zt_swap01_eq_of_plane01`):**
    For any central twist `z` supported strictly in plane `(0, 1)` (`z 2 = 1, z 3 = 1`, with real
    central scalar `η 0` and `η 1 = 1, η 2 = 1`), swapping axes `0` and `1` leaves `Zt`
    invariant: `Zt ... (cons4 T ![X, L₂, L₃]) z = Zt ... (cons4 X ![T, L₂, L₃]) z`. -/
theorem Zt_swap01_eq_of_plane01 {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T X L₂ L₃ : ℕ) [NeZero T] [NeZero X] [NeZero L₂] [NeZero L₃]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hz1 : z (Fin.succ 1) = 1) (hz2 : z (Fin.succ 2) = 1)
    (hη1 : η 1 = 1) (hη2 : η 2 = 1) :
    letI : ∀ a : Fin 3, NeZero (![X, L₂, L₃] a) :=
      fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
    letI : ∀ a : Fin 3, NeZero (![T, L₂, L₃] a) :=
      fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
    Zt G (charPlaq G R) β (cons4 T ![X, L₂, L₃]) z =
      Zt G (charPlaq G R) β (cons4 X ![T, L₂, L₃]) z := by
  classical
  let _ : ∀ a : Fin 3, NeZero (![X, L₂, L₃] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![T, L₂, L₃] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  set Ms : Fin 3 → ℕ := ![X, L₂, L₃]
  have hupd_X : Function.update Ms 0 X = ![X, L₂, L₃] := by
    funext a; fin_cases a <;> rfl
  have hupd_T : Function.update Ms 0 T = ![T, L₂, L₃] := by
    funext a; fin_cases a <;> rfl
  have hel : elEta 0 η = η := by
    funext b
    fin_cases b
    · simp [elEta]
    · simp [elEta, hη1]
    · simp [elEta, hη2]
  have hmag1 : ∀ (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ),
      magSliceRatio G (M := M) R β K 0 z = fun _ ↦ 1 := by
    intro M _ K
    funext V
    have htw1 : ∀ p3 : Plaquette3D M, magPlaqTwist 0 z p3 = 1 := by
      rintro ⟨w, ⟨⟨a, b⟩, hab⟩⟩
      unfold magPlaqTwist
      by_cases ha0 : a = 0
      · subst ha0
        have hb_cases : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
        rcases hb_cases with rfl | rfl
        · have hz1' : z 2 = 1 := hz1
          simp [hz1']
        · have hz2' : z 3 = 1 := hz2
          simp [hz2']
      · have hb0 : b ≠ 0 := by intro hb; subst hb; exact (Fin.not_lt_zero a) hab
        simp [ha0, hb0]
    unfold magSliceRatio magSpatWeight3D spatWeight3D
    simp_rw [htw1, one_mul]
    have hpos : 0 < ∏ p3 : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p3) := by
      have h1 := pbvs_spatWeight3D_ge_one G R hβ K V
      unfold spatWeight3D at h1
      linarith
    exact div_self hpos.ne'
  have htrunc : ∀ K : ℕ,
      twPolyPartition G R β K (cons4 T ![X, L₂, L₃]) (timeTwist 0 z) =
        twPolyPartition G R β K (cons4 X ![T, L₂, L₃]) (timeTwist 0 z) := by
    intro K
    let _ := pbvs_neZero_update (Ms := Ms) 0 X
    let _ := pbvs_neZero_update (Ms := Ms) 0 T
    have htr := twPolyPartition_spatial_eq_trace G R hβ T X Ms 0 hz hρ (K := K)
    rw [hmag1 (Function.update Ms 0 T) K, pbvs_insGram_one_eq_gramSlice, hel] at htr
    have htr2 := twPolyPartition_eq_trace G R hβ X (Function.update Ms 0 T) hz hρ (K := K)
    have hcombine : twPolyPartition G R β K (cons4 T (Function.update Ms 0 X)) (timeTwist 0 z) =
        twPolyPartition G R β K (cons4 X (Function.update Ms 0 T)) (timeTwist 0 z) :=
      htr.trans htr2.symm
    have hc1 : cons4 T (Function.update Ms 0 X) = cons4 T ![X, L₂, L₃] := by rw [hupd_X]
    have hc2 : cons4 X (Function.update Ms 0 T) = cons4 X ![T, L₂, L₃] := by rw [hupd_T]
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      twPolyPartition G R β K N (timeTwist 0 z)) hc1
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      twPolyPartition G R β K N (timeTwist 0 z)) hc2
    exact hl.symm.trans (hcombine.trans hr)
  have t1 := tendsto_twPolyPartition G R hβ (cons4 T ![X, L₂, L₃]) (timeTwist 0 z)
  have t2 := tendsto_twPolyPartition G R hβ (cons4 X ![T, L₂, L₃]) (timeTwist 0 z)
  have hlim_eq :
      Real.exp ((Fintype.card (Plaquette4D (cons4 T ![X, L₂, L₃])) : ℝ) *
          (β * ((d : ℝ) + 1))) *
        Zt G (charPlaq G R) β (cons4 T ![X, L₂, L₃]) z =
      Real.exp ((Fintype.card (Plaquette4D (cons4 X ![T, L₂, L₃])) : ℝ) *
          (β * ((d : ℝ) + 1))) *
        Zt G (charPlaq G R) β (cons4 X ![T, L₂, L₃]) z :=
    tendsto_nhds_unique (t1.congr htrunc) t2
  have hcard : Fintype.card (Plaquette4D (cons4 T ![X, L₂, L₃])) =
      Fintype.card (Plaquette4D (cons4 X ![T, L₂, L₃])) := by
    have p1 : (∏ i : Fin 4, cons4 T ![X, L₂, L₃] i) = T * X * L₂ * L₃ := by
      rw [Fin.prod_univ_four]; rfl
    have p2 : (∏ i : Fin 4, cons4 X ![T, L₂, L₃] i) = X * T * L₂ * L₃ := by
      rw [Fin.prod_univ_four]; rfl
    rw [card_plaquette4D, card_plaquette4D, p1, p2]
    ring
  rw [hcard] at hlim_eq
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hlim_eq

/-- **`PBVS2c` (`Zt_coPlane_double_le_sq`):**
    Along any co-plane spatial direction `j : Fin 3` with `η j = 1`, the twisted partition
    function obeys non-negative spatial defect squaring `Zt ... (2 * X) ≤ (Zt ... X) ^ 2`. -/
theorem Zt_coPlane_double_le_sq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] {X2 : ℕ} [NeZero X2] (hX2 : X2 = 2 * X)
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hηj : η j = 1) :
    letI := pbvs_neZero_update (Ms := Ms) j X
    letI := pbvs_neZero_update (Ms := Ms) j X2
    Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X2)) z ≤
      (Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z) ^ 2 := by
  classical
  let _ := pbvs_neZero_update (Ms := Ms) j X
  let _ := pbvs_neZero_update (Ms := Ms) j X2
  let _ := pbvs_neZero_update (Ms := Ms) j T
  have hel1 : elEta j η = fun _ ↦ 1 := by
    funext b; unfold elEta; split_ifs <;> simp [hηj]
  have htrunc : ∀ K : ℕ,
      twPolyPartition G R β K (cons4 T (Function.update Ms j X2)) (timeTwist 0 z) ≤
        (twPolyPartition G R β K (cons4 T (Function.update Ms j X)) (timeTwist 0 z)) ^ 2 := by
    intro K
    subst hX2
    rw [twPolyPartition_spatial_eq_trace G R hβ T (2 * X) Ms j hz hρ,
      twPolyPartition_spatial_eq_trace G R hβ T X Ms j hz hρ]
    have hss1 : sliceSign (Ms := Function.update Ms j T) (d := d) (K := K) (elEta j η) =
        fun _ ↦ 1 :=
      funext fun _ ↦ by rw [hel1, sliceSign_one]
    rw [hss1, Matrix.diagonal_one, Matrix.one_mul, Matrix.one_mul]
    have hpsd := insGram_posSemidef G (Function.update Ms j T) R β (K := K)
      (pbvs_continuous_magSliceRatio G R hβ K j z) (pbvs_magSliceRatio_nonneg G R hβ K j z)
    have hH := hpsd.isHermitian
    rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH (2 * X),
      Aperanton.trace_pow_eq_sum_eigenvalues_pow _ hH X]
    have hpow : (∑ i, hH.eigenvalues i ^ (2 * X)) = ∑ i, (hH.eigenvalues i ^ X) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, mul_comm 2 X]
    rw [hpow]
    exact SwapDefectSpine.sum_sq_le_sq_sum Finset.univ (fun i ↦ hH.eigenvalues i ^ X)
      (fun i _ ↦ pow_nonneg (hpsd.eigenvalues_nonneg i) _)
  have tX := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j X)) (timeTwist 0 z)
  have tX2 := tendsto_twPolyPartition G R hβ (cons4 T (Function.update Ms j X2)) (timeTwist 0 z)
  have hle := le_of_tendsto_of_tendsto' tX2 (tX.pow 2) htrunc
  have hexp := pbvs_exp_plaq_spatial_double (d := d) β T Ms j X X2 hX2
  have hmul :
      Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X2))) : ℝ) *
          (β * ((d : ℝ) + 1))) *
        Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X2)) z ≤
      Real.exp ((Fintype.card (Plaquette4D (cons4 T (Function.update Ms j X2))) : ℝ) *
          (β * ((d : ℝ) + 1))) *
        (Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z) ^ 2 := by
    calc Real.exp _ * Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X2)) z
        ≤ (Real.exp _ * Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z) ^ 2 := hle
      _ = (Real.exp _) ^ 2 * (Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z) ^ 2 := by
          ring
      _ = Real.exp _ * (Zt G (charPlaq G R) β (cons4 T (Function.update Ms j X)) z) ^ 2 := by
          rw [← hexp]
  exact le_of_mul_le_mul_left hmul (Real.exp_pos _)

/-- Periodic twist ratio `Zt / wilsonPartition4D ∈ (-1, 1]` on `N`. -/
def periodicTwistRatio (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) : ℝ :=
  Zt G s β N z / wilsonPartition4D G s β N

/-- Half-sum `Z_+ = (Z + Zt) / 2` and half-difference `Z_- = (Z - Zt) / 2` for a single involution
    twist `z`. -/
def twEvenPart (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) : ℝ :=
  (wilsonPartition4D G s β N + Zt G s β N z) / 2

def twOddPart (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) : ℝ :=
  (wilsonPartition4D G s β N - Zt G s β N z) / 2

/-- **`PBVS2d` (`periodicStepA_fluxOdds_eq` — Exact Step A Vortex-Plane Doubling Identity):**
    For any `(0, 1)`-plane twist `z` (`z 2 = 1, z 3 = 1`) with `0 < twOddPart` (strictly hot
    twist `Zt < Z`, while `0 < Zt` gives `0 < twEvenPart` automatically), doubling the `(0, 1)`
    vortex plane `cube4 L → vortexDoubledBox L = ![2*L, 2*L, L, L]` obeys the exact identity
    `u(2L, 2L, L, L) = u(L, L, L, L)^4 *
      exp(2(D_+^{(1)} - D_-^{(1)}) + (D_+^{(2)} - D_-^{(2)}))`. -/
theorem periodicStepA_fluxOdds_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hz1 : z (Fin.succ 1) = 1) (hz2 : z (Fin.succ 2) = 1)
    (hη1 : η 1 = 1) (hη2 : η 2 = 1)
    (hodd_L : 0 < twOddPart G (charPlaq G R) β (cube4 L) z)
    (hodd_mid : 0 < twOddPart G (charPlaq G R) β (timeDoubledCube4 L) z)
    (hodd_2L : 0 < twOddPart G (charPlaq G R) β (vortexDoubledBox L) z) :
    let s := charPlaq G R
    let N₀ := cube4 L
    let N₁ := timeDoubledCube4 L
    let N₁' := xDoubledCube4 L
    let N₂ := vortexDoubledBox L
    periodicFluxOdds (periodicTwistRatio G s β N₂ z) =
      (periodicFluxOdds (periodicTwistRatio G s β N₀ z)) ^ (4 : ℕ) *
        Real.exp (2 * (boxStepDefect (twEvenPart G s β N₀ z) (twEvenPart G s β N₁ z) -
            boxStepDefect (twOddPart G s β N₀ z) (twOddPart G s β N₁ z)) +
          (boxStepDefect (twEvenPart G s β N₁' z) (twEvenPart G s β N₂ z) -
            boxStepDefect (twOddPart G s β N₁' z) (twOddPart G s β N₂ z))) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  let _ : ∀ a : Fin 3, NeZero (![L, L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![2 * L, L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have heven_pos : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      0 < twEvenPart G (charPlaq G R) β N z := fun N _ ↦ by
    unfold twEvenPart
    linarith [wilsonPartition4D_pos G hs β N, Zt_pos G hs β N z]
  have hodds_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      periodicFluxOdds (periodicTwistRatio G (charPlaq G R) β N z) =
        twOddPart G (charPlaq G R) β N z / twEvenPart G (charPlaq G R) β N z := fun N _ ↦ by
    have hZ := wilsonPartition4D_pos G hs β N
    have hZt := Zt_pos G hs β N z
    have hZp := heven_pos N
    unfold periodicFluxOdds periodicTwistRatio twOddPart twEvenPart
    have h1r : 1 + Zt G (charPlaq G R) β N z / wilsonPartition4D G (charPlaq G R) β N ≠ 0 := by
      intro h0
      have hmul : wilsonPartition4D G (charPlaq G R) β N *
          (1 + Zt G (charPlaq G R) β N z / wilsonPartition4D G (charPlaq G R) β N) =
          wilsonPartition4D G (charPlaq G R) β N + Zt G (charPlaq G R) β N z := by
        field_simp [hZ.ne']
      rw [h0, mul_zero] at hmul
      linarith
    field_simp [hZ.ne', hZp.ne', h1r]
  have hZt_swap : Zt G (charPlaq G R) β (timeDoubledCube4 L) z =
      Zt G (charPlaq G R) β (xDoubledCube4 L) z := by
    have hraw := Zt_swap01_eq_of_plane01 G R hβ (2 * L) L L L hz hρ hz1 hz2 hη1 hη2
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z)
      (rfl : timeDoubledCube4 L = cons4 (2 * L) ![L, L, L])
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z)
      (rfl : cons4 L ![2 * L, L, L] = xDoubledCube4 L)
    exact hl.trans (hraw.trans hr)
  have hZ_swap : wilsonPartition4D G (charPlaq G R) β (timeDoubledCube4 L) =
      wilsonPartition4D G (charPlaq G R) β (xDoubledCube4 L) := by
    have h1 := Zt_swap01_eq_of_plane01 G R hβ (2 * L) L L L
      (z := 1) (η := fun _ ↦ 1) (fun _ ↦ Subgroup.one_mem _)
      (fun _ ↦ by rw [Pi.one_apply, R.ρ_one, Complex.ofReal_one, one_smul])
      rfl rfl rfl rfl
    simp only [Zt_one] at h1
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      wilsonPartition4D G (charPlaq G R) β N)
      (rfl : timeDoubledCube4 L = cons4 (2 * L) ![L, L, L])
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      wilsonPartition4D G (charPlaq G R) β N)
      (rfl : cons4 L ![2 * L, L, L] = xDoubledCube4 L)
    exact hl.trans (h1.trans hr)
  have heven_swap : twEvenPart G (charPlaq G R) β (timeDoubledCube4 L) z =
      twEvenPart G (charPlaq G R) β (xDoubledCube4 L) z := by
    unfold twEvenPart; rw [hZ_swap, hZt_swap]
  have hodd_swap : twOddPart G (charPlaq G R) β (timeDoubledCube4 L) z =
      twOddPart G (charPlaq G R) β (xDoubledCube4 L) z := by
    unfold twOddPart; rw [hZ_swap, hZt_swap]
  have hodd_mid' : 0 < twOddPart G (charPlaq G R) β (xDoubledCube4 L) z :=
    hodd_swap ▸ hodd_mid
  dsimp only
  rw [hodds_eq (vortexDoubledBox L), hodds_eq (cube4 L)]
  have step1 := ratio_sq_exp_defect (heven_pos (cube4 L)) hodd_L
    (heven_pos (timeDoubledCube4 L)) hodd_mid
  have step2 := ratio_sq_exp_defect (heven_pos (xDoubledCube4 L)) hodd_mid'
    (heven_pos (vortexDoubledBox L)) hodd_2L
  have hmid_eq : twOddPart G (charPlaq G R) β (xDoubledCube4 L) z /
      twEvenPart G (charPlaq G R) β (xDoubledCube4 L) z =
      twOddPart G (charPlaq G R) β (timeDoubledCube4 L) z /
      twEvenPart G (charPlaq G R) β (timeDoubledCube4 L) z := by
    rw [heven_swap, hodd_swap]
  rw [hmid_eq, step1] at step2
  rw [step2, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **`PBVS2e` (`periodicStepB_twistRatio_eq` — Exact Step B Co-Plane Stacking Identity &
    Unconditional Twisted-Defect Non-Negativity):**
    For any `(0, 1)`-plane twist `z` (`z 2 = 1, z 3 = 1`, `η 1 = 1, η 2 = 1`), doubling the
    `(2, 3)` co-plane `vortexDoubledBox L → halfCoPlaneDoubledBox L → cube4 (2 * L)` satisfies:
    1. Non-negative co-plane twisted defects `0 ≤ D_tw^{(2)}` and `0 ≤ D_tw^{(3)}`;
    2. Exact Step B identity:
       `r(cube4 (2 * L)) = r(vortexDoubledBox L)^4 *
        exp(2 * (D_un^{(2)} - D_tw^{(2)}) + (D_un^{(3)} - D_tw^{(3)}))`. -/
theorem periodicStepB_twistRatio_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη1 : η 1 = 1) (hη2 : η 2 = 1) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    let s := charPlaq G R
    let N_A := vortexDoubledBox L
    let N_B1 := halfCoPlaneDoubledBox L
    let N_B2 := cube4 (2 * L)
    0 ≤ boxStepDefect (Zt G s β N_A z) (Zt G s β N_B1 z) ∧
    0 ≤ boxStepDefect (Zt G s β N_B1 z) (Zt G s β N_B2 z) ∧
    periodicTwistRatio G s β N_B2 z =
      (periodicTwistRatio G s β N_A z) ^ (4 : ℕ) *
        Real.exp (2 * (boxStepDefect (wilsonPartition4D G s β N_A)
              (wilsonPartition4D G s β N_B1) -
            boxStepDefect (Zt G s β N_A z) (Zt G s β N_B1 z)) +
          (boxStepDefect (wilsonPartition4D G s β N_B1) (wilsonPartition4D G s β N_B2) -
            boxStepDefect (Zt G s β N_B1 z) (Zt G s β N_B2 z))) := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  let _ : ∀ a : Fin 3, NeZero (![2 * L, L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![2 * L, 2 * L, L] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  dsimp only
  -- Co-plane step 1 (`j = 1`: `![2*L, L, L] → ![2*L, 2*L, L]`)
  have hsq1 := Zt_coPlane_double_le_sq G R hβ (2 * L) ![2 * L, L, L] 1 L (X2 := 2 * L) rfl
    hz hρ hη1
  have hu1_L : Function.update (![2 * L, L, L] : Fin 3 → ℕ) 1 L = ![2 * L, L, L] := by
    funext a; fin_cases a <;> rfl
  have hu1_2L : Function.update (![2 * L, L, L] : Fin 3 → ℕ) 1 (2 * L) =
      ![2 * L, 2 * L, L] := by
    funext a; fin_cases a <;> rfl
  have hZt_le1 : Zt G (charPlaq G R) β (halfCoPlaneDoubledBox L) z ≤
      (Zt G (charPlaq G R) β (vortexDoubledBox L) z) ^ 2 := by
    let _ := pbvs_neZero_update (Ms := ![2 * L, L, L]) 1 (2 * L)
    let _ := pbvs_neZero_update (Ms := ![2 * L, L, L]) 1 L
    have hc1 : cons4 (2 * L) (Function.update (![2 * L, L, L] : Fin 3 → ℕ) 1 (2 * L)) =
        halfCoPlaneDoubledBox L := by rw [hu1_2L]; rfl
    have hc0 : cons4 (2 * L) (Function.update (![2 * L, L, L] : Fin 3 → ℕ) 1 L) =
        vortexDoubledBox L := by rw [hu1_L]; rfl
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hc1
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hc0
    rw [← hl, ← hr]
    exact hsq1
  -- Co-plane step 2 (`j = 2`: `![2*L, 2*L, L] → cube4 (2*L)`)
  have hsq2 := Zt_coPlane_double_le_sq G R hβ (2 * L) ![2 * L, 2 * L, L] 2 L (X2 := 2 * L) rfl
    hz hρ hη2
  have hu2_L : Function.update (![2 * L, 2 * L, L] : Fin 3 → ℕ) 2 L = ![2 * L, 2 * L, L] := by
    funext a; fin_cases a <;> rfl
  have hcube2L_eq : cons4 (2 * L) (Function.update (![2 * L, 2 * L, L] : Fin 3 → ℕ) 2 (2 * L)) =
      cube4 (2 * L) := by
    funext μ; fin_cases μ <;> rfl
  have hZt_le2 : Zt G (charPlaq G R) β (cube4 (2 * L)) z ≤
      (Zt G (charPlaq G R) β (halfCoPlaneDoubledBox L) z) ^ 2 := by
    let _ := pbvs_neZero_update (Ms := ![2 * L, 2 * L, L]) 2 (2 * L)
    let _ := pbvs_neZero_update (Ms := ![2 * L, 2 * L, L]) 2 L
    have hc0 : cons4 (2 * L) (Function.update (![2 * L, 2 * L, L] : Fin 3 → ℕ) 2 L) =
        halfCoPlaneDoubledBox L := by rw [hu2_L]; rfl
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z)
      hcube2L_eq
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦ Zt G (charPlaq G R) β N z) hc0
    rw [← hl, ← hr]
    exact hsq2
  have hdef_nn : ∀ {x y : ℝ}, 0 < x → 0 < y → y ≤ x ^ 2 → 0 ≤ boxStepDefect x y :=
    fun {x y} hx hy hle ↦ by
      unfold boxStepDefect
      have hlog := Real.log_le_log hy hle
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
  refine ⟨hdef_nn (Zt_pos G hs β (vortexDoubledBox L) z)
      (Zt_pos G hs β (halfCoPlaneDoubledBox L) z) hZt_le1,
    hdef_nn (Zt_pos G hs β (halfCoPlaneDoubledBox L) z)
      (Zt_pos G hs β (cube4 (2 * L)) z) hZt_le2, ?_⟩
  unfold periodicTwistRatio
  have s1 := ratio_sq_exp_defect
    (wilsonPartition4D_pos G hs β (vortexDoubledBox L))
    (Zt_pos G hs β (vortexDoubledBox L) z)
    (wilsonPartition4D_pos G hs β (halfCoPlaneDoubledBox L))
    (Zt_pos G hs β (halfCoPlaneDoubledBox L) z)
  have s2 := ratio_sq_exp_defect
    (wilsonPartition4D_pos G hs β (halfCoPlaneDoubledBox L))
    (Zt_pos G hs β (halfCoPlaneDoubledBox L) z)
    (wilsonPartition4D_pos G hs β (cube4 (2 * L)))
    (Zt_pos G hs β (cube4 (2 * L)) z)
  rw [s1] at s2
  rw [s2, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## Section 3 (`PBVS3`): Combined `cube4 L → cube4 (2 * L)` Step, Foil Refutation & Consumer -/

/-- **`PBVS3a` (`periodicCubeDouble_twistRatio_eq`):**
    Exact end-to-end 4D symmetric-box twist-ratio doubling identity combining Step A (vortex
    spreading) and Step B (co-plane stacking) on `cube4 L → cube4 (2 * L)`. -/
theorem periodicCubeDouble_twistRatio_eq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3,
      R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hz1 : z (Fin.succ 1) = 1) (hz2 : z (Fin.succ 2) = 1)
    (hη1 : η 1 = 1) (hη2 : η 2 = 1)
    (hodd_L : 0 < twOddPart G (charPlaq G R) β (cube4 L) z)
    (hodd_mid : 0 < twOddPart G (charPlaq G R) β (timeDoubledCube4 L) z)
    (hodd_2L : 0 < twOddPart G (charPlaq G R) β (vortexDoubledBox L) z) :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    let s := charPlaq G R
    let u_L := periodicFluxOdds (periodicTwistRatio G s β (cube4 L) z)
    let ΔD_spread :=
      2 * (boxStepDefect (twEvenPart G s β (cube4 L) z)
          (twEvenPart G s β (timeDoubledCube4 L) z) -
        boxStepDefect (twOddPart G s β (cube4 L) z)
          (twOddPart G s β (timeDoubledCube4 L) z)) +
      (boxStepDefect (twEvenPart G s β (xDoubledCube4 L) z)
          (twEvenPart G s β (vortexDoubledBox L) z) -
        boxStepDefect (twOddPart G s β (xDoubledCube4 L) z)
          (twOddPart G s β (vortexDoubledBox L) z))
    let ΔD_stack :=
      2 * (boxStepDefect (wilsonPartition4D G s β (vortexDoubledBox L))
          (wilsonPartition4D G s β (halfCoPlaneDoubledBox L)) -
        boxStepDefect (Zt G s β (vortexDoubledBox L) z)
          (Zt G s β (halfCoPlaneDoubledBox L) z)) +
      (boxStepDefect (wilsonPartition4D G s β (halfCoPlaneDoubledBox L))
          (wilsonPartition4D G s β (cube4 (2 * L))) -
        boxStepDefect (Zt G s β (halfCoPlaneDoubledBox L) z)
          (Zt G s β (cube4 (2 * L)) z))
    periodicTwistRatio G s β (cube4 (2 * L)) z =
      (periodicFluxOdds (u_L ^ (4 : ℕ) * Real.exp ΔD_spread)) ^ (4 : ℕ) *
        Real.exp ΔD_stack := by
  let _ : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hA := periodicStepA_fluxOdds_eq G R hβ L hz hρ hz1 hz2 hη1 hη2 hodd_L hodd_mid hodd_2L
  have hB := (periodicStepB_twistRatio_eq G R hβ L hz hρ hη1 hη2).2.2
  have hZ_pos := wilsonPartition4D_pos G hs β (vortexDoubledBox L)
  have hZt_pos := Zt_pos G hs β (vortexDoubledBox L) z
  have h1r : 1 + periodicTwistRatio G (charPlaq G R) β (vortexDoubledBox L) z ≠ 0 := by
    unfold periodicTwistRatio
    intro h0
    have hmul : wilsonPartition4D G (charPlaq G R) β (vortexDoubledBox L) *
        (1 + Zt G (charPlaq G R) β (vortexDoubledBox L) z /
          wilsonPartition4D G (charPlaq G R) β (vortexDoubledBox L)) =
        wilsonPartition4D G (charPlaq G R) β (vortexDoubledBox L) +
          Zt G (charPlaq G R) β (vortexDoubledBox L) z := by
      field_simp [hZ_pos.ne']
    rw [h0, mul_zero] at hmul
    linarith
  have hr_vort : periodicTwistRatio G (charPlaq G R) β (vortexDoubledBox L) z =
      periodicFluxOdds (periodicFluxOdds
        (periodicTwistRatio G (charPlaq G R) β (vortexDoubledBox L) z)) :=
    (periodicFluxOdds_involution h1r).symm
  dsimp only at hA hB ⊢
  rw [hB, hr_vort, hA]

end GeneralPeriodicBox

/-- **Typed Statement of `1.1.C2.e` (`PeriodicBoxTwistStepAtCouplingHyp`):**
    At a fixed coupling `β` (`0 ≤ β`), from some coarse side `L₀ ≥ 1` onward, every
    nontrivial center twist `a ≠ 0` on the half-box `boxHalf4D (2 ^ k * L₀)` (or symmetric box
    followed by 1-axis time doubling) obeys a monotone positive increment `η > 0` driving
    `1 - Zt(a) / Z` below `1 / 326` along the dyadic sides. Stated directly as a lower step
    `r_next ≥ min 1 (r + δ)` on `(0, 1 - y_bar]` for any family `r_box : ℕ → ℝ`. -/
def DyadicTwistRatioStepLaw (r_box : ℕ → ℝ) (y_bar δ : ℝ) : Prop :=
  0 < δ ∧ 0 < y_bar ∧ y_bar < 1 ∧ 0 < r_box 0 ∧
    ∀ k : ℕ, r_box k ≤ 1 - y_bar → r_box k + δ ≤ r_box (k + 1) ∧
    (1 - y_bar < r_box k → 1 - y_bar ≤ r_box (k + 1))

/-- **`PBVS3b` (`u1_refutes_dyadicTwistRatioStepLaw` — Foil Check of `1.1.C2.e`):**
    For the circle group's harmonic twist ratio `k ↦ u1AspectTwistRatio β (cube4 (2 ^ k * L₀))`
    at any coupling `0 < β` and bar `y_bar < 1 - exp(-π^2 * β)`, `DyadicTwistRatioStepLaw` is
    FALSE for every `δ > 0`. -/
theorem u1_refutes_dyadicTwistRatioStepLaw {β y_bar δ : ℝ} (_hβ : 0 < β)
    (L₀ : ℕ) [NeZero L₀]
    (hy : y_bar < 1 - Real.exp (-Real.pi ^ 2 * β)) :
    ¬ DyadicTwistRatioStepLaw
      (fun k : ℕ ↦
        letI : NeZero (2 ^ k * L₀) :=
          ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
        u1AspectTwistRatio β (cube4 (2 ^ k * L₀))) y_bar δ := by
  rintro ⟨hδ, _, _, _, hstep⟩
  let _ : NeZero (2 ^ 0 * L₀) := ⟨mul_ne_zero (pow_ne_zero 0 two_ne_zero) (NeZero.ne L₀)⟩
  let _ : NeZero (2 ^ 1 * L₀) := ⟨mul_ne_zero (pow_ne_zero 1 two_ne_zero) (NeZero.ne L₀)⟩
  have h0 : u1AspectTwistRatio β (cube4 (2 ^ 0 * L₀)) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio
    rw [coPlaneOverVortexArea_cube4 (2 ^ 0 * L₀), mul_one]
  have h1 : u1AspectTwistRatio β (cube4 (2 ^ 1 * L₀)) = Real.exp (-Real.pi ^ 2 * β) := by
    unfold u1AspectTwistRatio
    rw [coPlaneOverVortexArea_cube4 (2 ^ 1 * L₀), mul_one]
  have hle : u1AspectTwistRatio β (cube4 (2 ^ 0 * L₀)) ≤ 1 - y_bar := by
    rw [h0]; linarith
  have hinc := (hstep 0 hle).1
  change u1AspectTwistRatio β (cube4 (2 ^ 0 * L₀)) + δ ≤
    u1AspectTwistRatio β (cube4 (2 ^ 1 * L₀)) at hinc
  rw [h0, h1] at hinc
  linarith

/-- **`PBVS3c` (`exists_dyadic_twistRatio_above_bar`):**
    Any twist-ratio sequence obeying `DyadicTwistRatioStepLaw r_box y_bar δ` crosses `1 - y_bar` in
    finitely many dyadic steps (`∃ K, 1 - y_bar ≤ r_box K`). -/
theorem exists_dyadic_twistRatio_above_bar {r_box : ℕ → ℝ} {y_bar δ : ℝ}
    (h : DyadicTwistRatioStepLaw r_box y_bar δ) (h_le1 : ∀ k : ℕ, r_box k ≤ 1) :
    ∃ K : ℕ, 1 - y_bar ≤ r_box K := by
  rcases h with ⟨hδ, _, _, _, hstep⟩
  by_contra hall
  push Not at hall
  have hind : ∀ k : ℕ, r_box 0 + (k : ℝ) * δ ≤ r_box k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := (hstep k (hall k).le).1
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 - r_box 0) / δ)
  have h1 := hind K
  have h2 := h_le1 K
  have h3 : 2 - r_box 0 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
  linarith

/-- **`PBVS3d` (`su2_cold80_of_dyadicTwistStep_and_neutralCold160` — Consumer to Coldness &
    `UnboundedCold`):**
    At any coupling `0 ≤ β` and coarse side `L₀`, if the worst nontrivial `SU(2)` twist ratio
    on `boxHalf4D (2 ^ k * L₀)` obeys `DyadicTwistRatioStepLaw` at `y_bar = 1 / 326` and the
    neutral sector is cold at `1 / 160` along those dyadic sides, then there is a dyadic side
    `2 ^ K * L₀` with `fluxSum ≤ 1 / 325` and `swapDefect4D SU2Group
    (charPlaq SU2Group su2FundRep) β (2 ^ K * L₀) ≤ 1 / 80`. Consequently, if this holds at
    arbitrarily large couplings `β ≥ B`, `UnboundedCold` holds for `SU2Group`. -/
theorem su2_cold80_of_dyadicTwistStep_and_neutralCold160
    {β δ : ℝ} (hβ : 0 ≤ β) (L₀ : ℕ) [NeZero L₀]
  (hstep : DyadicTwistRatioStepLaw
      (fun k : ℕ ↦
        letI : NeZero (2 ^ k * L₀) :=
          ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
        Finset.inf' (Finset.univ.erase (0 : SU2Twists))
          ⟨fun _ ↦ 1, Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrFun h 0; revert this; decide, Finset.mem_univ _⟩⟩
          (fun a ↦ Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ k * L₀))
            (su2Twist a) /
            wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
              (boxHalf4D (2 ^ k * L₀))))
      (1 / 326) δ)
    (hB : ∀ (k : ℕ) [NeZero (2 ^ k * L₀)],
      SectorCold (secH SU2Group su2FundRep β (2 ^ k * L₀) su2Twist)
        (secF SU2Group su2FundRep β (2 ^ k * L₀) su2Twist) 0 (1 / 160)) :
    ∃ K : ℕ,
      letI : NeZero (2 ^ K * L₀) := ⟨mul_ne_zero (pow_ne_zero K two_ne_zero) (NeZero.ne L₀)⟩
      fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ K * L₀)) su2Twist ≤
          1 / 325 ∧
        swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 ^ K * L₀) ≤ 1 / 80 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  let a₀ : SU2Twists := fun _ ↦ 1
  have ha₀ : a₀ ∈ Finset.univ.erase (0 : SU2Twists) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := congrFun h 0; revert this; decide,
      Finset.mem_univ _⟩
  have hne : (Finset.univ.erase (0 : SU2Twists)).Nonempty := ⟨a₀, ha₀⟩
  have hZt_half_le : ∀ (N_s : ℕ) [NeZero N_s] (a : SU2Twists),
      Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D N_s) (su2Twist a) ≤
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D N_s) := by
    intro N_s _ a
    let _ : ∀ i : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * N_s) i) :=
      fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne N_s)⟩
    have hcons := Zt_le_of_sign SU2Group su2FundRep hβ N_s (fun _ : Fin 3 ↦ 2 * N_s)
      (fun b ↦ su2Twist_mem_center a b.succ) (su2Twist_ρ a) (su2Eta_pm a)
    have heq : cons4 N_s (fun _ : Fin 3 ↦ 2 * N_s) = boxHalf4D N_s :=
      (boxHalf4D_eq_cons4 N_s).symm
    have hl := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      Zt SU2Group (charPlaq SU2Group su2FundRep) β N (su2Twist a)) heq
    have hr := pbvs_congr_sides (fun N [∀ μ, NeZero (N μ)] ↦
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) heq
    rw [← hl, ← hr]
    exact hcons
  have h_le1 : ∀ k : ℕ,
      (letI : NeZero (2 ^ k * L₀) :=
        ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
      Finset.inf' (Finset.univ.erase (0 : SU2Twists)) hne
        (fun a ↦ Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ k * L₀))
          (su2Twist a) /
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
            (boxHalf4D (2 ^ k * L₀)))) ≤ 1 := by
    intro k
    let _ : NeZero (2 ^ k * L₀) := ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
    refine le_trans (Finset.inf'_le _ ha₀) ?_
    have hZ := wilsonPartition4D_pos SU2Group hs β (boxHalf4D (2 ^ k * L₀))
    exact (div_le_one hZ).mpr (hZt_half_le (2 ^ k * L₀) a₀)
  obtain ⟨K, hK⟩ := exists_dyadic_twistRatio_above_bar hstep h_le1
  let _ : NeZero (2 ^ K * L₀) := ⟨mul_ne_zero (pow_ne_zero K two_ne_zero) (NeZero.ne L₀)⟩
  have hrat_all : ∀ a : SU2Twists,
      (1 - 1 / 326) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
          (boxHalf4D (2 ^ K * L₀)) ≤
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ K * L₀)) (su2Twist a) := by
    intro a
    have hZ := wilsonPartition4D_pos SU2Group hs β (boxHalf4D (2 ^ K * L₀))
    by_cases ha : a = 0
    · subst ha
      rw [su2Twist_zero, Zt_one]
      linarith
    · have hmem : a ∈ Finset.univ.erase (0 : SU2Twists) :=
        Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hdiv : 1 - 1 / 326 ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ K * L₀)) (su2Twist a) /
            wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
              (boxHalf4D (2 ^ K * L₀)) :=
        le_trans hK (Finset.inf'_le _ hmem)
      exact (le_div_iff₀ hZ).mp hdiv
  have hflux : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (2 ^ K * L₀))
      su2Twist ≤ 1 / 325 := by
    have hf := fluxSum_le_of_twistRatio_ge SU2Group hs β (boxHalf4D (2 ^ K * L₀)) su2Twist
      su2Twist_zero (y := 1 / 326) (by norm_num) hrat_all
    have hnum : ((1 / 326 : ℝ) / (1 - 1 / 326)) = 1 / 325 := by norm_num
    rwa [hnum] at hf
  exact ⟨K, hflux, su2_cold80_of_neutralCold160_and_fluxSum325 hβ (2 ^ K * L₀) (hB K) hflux⟩

end

end Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
