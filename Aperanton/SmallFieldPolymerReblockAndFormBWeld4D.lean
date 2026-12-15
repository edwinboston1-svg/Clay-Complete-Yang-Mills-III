/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D

/-!
# Small-Field (`Λ = ∅`) Polymer Reblocking Gauge Invariance, Torus-Universal Fine-Cube Patch
Potentials, and General-Range `Form B` Two-Loop Weld (`SFRB1`–`SFRB4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 47
(staked at `b21b168faf` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`SFRB1` (`extendPatchGauge4D`, `isPatchGaugeInvariant_shortPolymerToPatch4D`,
   `reblockLongPolymer_tail_le`, `dressedBoltzmann4D_shortPolymer_reblock_eq`):**
   Proves that whenever `1 ≤ r₀`, `∀ μ, 3 * r₀ + 1 ≤ Nc μ`, and `hNf : ∀ μ, Nf μ = 2 * Nc μ`,
   extending a patch gauge transformation `g : (Fin 4 → Fin (r₀ + 2)) → G` to `Site4D Nc → G`
   commutes with `extendPatchConfig4D` on `[0, r₀]⁴`, so `SPLR4`'s `shortPolymerToPatch4D r₀ hNf W`
   is **automatically `IsPatchGaugeInvariant`** whenever each `W γ` is `IsGaugeInvariantObs` and
   patch-local (`hloc`). Proves the double-rate long-polymer tail bound
   `|∑ Γ_c, reblockPolymerActivity hNf (r₀ + 1) (W · V) Γ_c| ≤
   16 * |Site4D Nc| * sitePolymerNorm kappaBanachUV Nf K_old * exp(-kappaBanachUV * (2 * r₀ + 1))`
   (using `2 * (r₀ + 1) ≤ torusSpan4D Nf γ + 1 ⟹ 2 * r₀ + 1 ≤ torusSpan4D Nf γ`), and proves the
   exact (`=`) Boltzmann-level small-field (`Λ = ∅`) factorization rewriting
   `z_pref * dressedBoltzmann4D s β'_eff c'_rect (∑ γ, W γ) V` (`W ∅ V = c_cell * |Site4D Nc|`) as
   `(z_pref * (exp c_cell) ^ |Site4D Nc|) * dressedBoltzmann4D s β'_eff c'_rect
   (localPatchAction4D Φ_new + R_long) V`.
2. **`SFRB2` (`FineCubeSite4D`, `coarseProjFineCube`, `patchFromFineCubeRule`,
   `continuous_and_gaugeInv_patchFromFineCubeRule`, `embedFineCubeSite4D`,
   `shortPolymerToPatch4D_eq_patchFromFineCubeRule`):**
   Constructs the torus-independent fine-cube domain
   `FineCubeSite4D r₀ := Fin 4 → Fin (2 * (r₀ + 1))`
   and proves that for any local polymer rule `w_cube`, `shortPolymerToPatch4D r₀ hNf W` equals
   the torus-free potential `patchFromFineCubeRule r₀ w_cube` **identically (`=`)** across every
   torus `Nc` with `∀ μ, 3 * r₀ + 1 ≤ Nc μ` — discharging `j`-independence and half-vs-full box
   universality of `Φ'_loc` across all `j : ℕ` in `DyadicGradedTower`!
3. **`SFRB3` (`dyadicGradedTower_step_from_fineCube_reblock`):**
   Welds `SFRB1` + `SFRB2` + `DWPR2a` + `DWPR3` into a complete `DyadicGradedTower` downward step
   whose reblocked patch potential `Φ'_loc := Φ_reblock + patchFromFineCubeRule r₀ w_cube` is
   constructed with automatic continuity, `IsPatchGaugeInvariant`, and `|Φ'_loc p| ≤ B_Φ`.
4. **`SFRB4` (`faithful_twoLoopSchedule_formB_of_gradedBudgetExit`):**
   Welds `GradedBudgetExitTube` (`η_w m ≤ 1 / 2560`, `η_l1 m ≤ 1 / 5120`), `EPFC4`
   (`exists_exitSide_for_generalRange_heatBath_gap`,
   `generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap`), and
   `faithfulTwoLoopBetaSchedule_subseq_asymptotics` directly to the exact existential conclusion of
   `Layer1UnbContract.formB_faithful` (`swapDefect4D ≤ 1 / 80` on `dyadicConfBase M₀ m` and
   `cubicDefect ≤ 1 / 120` on `8 * dyadicConfBase M₀ m` for all `m : ℕ`) on
   `[SimplyConnectedSpace G_sc]` (contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`).

## Classical tools (`W = 0`)

Finite-lattice polymer reblocking, Kotecký–Preiss exponential decay, and 2-loop asymptotic scaling
algebra carry `W = 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  In `SFRB3` and `SFRB4` the fine-cube small-field
(`Λ = ∅`) density representation from bare Wilson, the rungwise `GradedBudgetExitTube` landing
witnesses along `faithfulTwoLoopBetaSchedule`, and the Poincaré lower bound `γ₀ > 0` of
`dressedCutMidBoltzmann4D` on the crossover `[β_floor, β_target]` are hypotheses.  Per
`Reading Log §62.41 (2)`, an unconstrained `∀ Φ, ‖Φ‖_∞ ≤ B_Φ` window Poincaré hypothesis hits the
mixed-action bulk line once `B_Φ ≳ 3.6`, so `SFRB4` has content only below that threshold or when
scoped to reachable exit-tube records.

## Origin

A text of the working directory of 2026-11-26, the third of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`SmallFieldPolymerReblockAndFormBWeld4D.lean`.  As found it did not compile (10 errors on the
repaired texts below it).  The repairs of 2026-12-14 are in proof bodies alone: the order of the
arguments of a lemma, the image-sum identity stated in the direction of `Finset.sum_image` (as
found its elaboration ran into the heartbeat bound), two changes written with their sides in
order, and unfoldings before a rewrite (the scripts `chain3_fix1.cjs`, `scratch3_fix.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`).  Every statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldPolymerReblockAndFormBWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`SFRB1`): Patch Gauge Invariance of `shortPolymerToPatch4D` & Tail Split -/

section SFRB1

/-- Extension of a local patch gauge transformation `g : (Fin 4 → Fin (r₀ + 2)) → G` anchored at
    `0 : Site4D Nc` to a global lattice gauge transformation `Site4D Nc → G` (`1` outside
    `[0, r₀ + 1]⁴`). -/
def extendPatchGauge4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ} {G : Type*} [One G]
    (g : (Fin 4 → Fin (r₀ + 2)) → G) (y : Site4D Nc) : G :=
  if h : ∃ v : Fin 4 → Fin (r₀ + 2), (fun ρ : Fin 4 ↦ ((v ρ).val : ZMod (Nc ρ))) = y then
    g (Classical.choose h)
  else 1

private lemma fin_r0_add_two_cast_injective {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hr2 : ∀ μ : Fin 4, r₀ + 2 ≤ Nc μ) :
    Function.Injective
      (fun (v : Fin 4 → Fin (r₀ + 2)) (ρ : Fin 4) ↦ ((v ρ).val : ZMod (Nc ρ))) := by
  intro v₁ v₂ h
  funext μ
  have hμ := congrFun h μ
  have hv := congrArg ZMod.val hμ
  have hlt1 : (v₁ μ).val < Nc μ := lt_of_lt_of_le (v₁ μ).isLt (hr2 μ)
  have hlt2 : (v₂ μ).val < Nc μ := lt_of_lt_of_le (v₂ μ).isLt (hr2 μ)
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

private lemma extendPatchGauge4D_apply_cast {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    {G : Type*} [One G] (hr2 : ∀ μ : Fin 4, r₀ + 2 ≤ Nc μ)
    (g : (Fin 4 → Fin (r₀ + 2)) → G) (v : Fin 4 → Fin (r₀ + 2)) :
    extendPatchGauge4D (Nc := Nc) g
        (fun ρ : Fin 4 ↦ (0 : Site4D Nc) ρ + ((v ρ).val : ZMod (Nc ρ))) =
      g v := by
  have hz : (fun ρ : Fin 4 ↦ (0 : Site4D Nc) ρ + ((v ρ).val : ZMod (Nc ρ))) =
      (fun ρ : Fin 4 ↦ ((v ρ).val : ZMod (Nc ρ))) := by
    funext ρ; simp
  rw [hz]
  have hex : ∃ w : Fin 4 → Fin (r₀ + 2),
      (fun ρ : Fin 4 ↦ ((w ρ).val : ZMod (Nc ρ))) =
        (fun ρ : Fin 4 ↦ ((v ρ).val : ZMod (Nc ρ))) := ⟨v, rfl⟩
  simp only [extendPatchGauge4D, hex, ↓reduceDIte]
  congr 1
  exact fin_r0_add_two_cast_injective hr2 (Classical.choose_spec hex)

/-- **`SFRB1a` (`isPatchGaugeInvariant_shortPolymerToPatch4D`):**
    Whenever `1 ≤ r₀`, `∀ μ, 3 * r₀ + 1 ≤ Nc μ`, and `hNf : ∀ μ, Nf μ = 2 * Nc μ`, if each fine
    polymer weight `W γ` is gauge-invariant (`IsGaugeInvariantObs (W γ)`) and patch-local (`hloc`),
    then `shortPolymerToPatch4D r₀ hNf W` is automatically `IsPatchGaugeInvariant`! -/
theorem isPatchGaugeInvariant_shortPolymerToPatch4D
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [Group G] {r₀ : ℕ}
    (_hr₀ : 1 ≤ r₀)
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ}
    (hloc : ∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D Nc → G),
      (coarsePolymerProj hNf γ).Nonempty →
      torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ r₀ →
      patchAt4D r₀ V₁ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) =
        patchAt4D r₀ V₂ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) →
      W γ V₁ = W γ V₂)
    (hgi : ∀ γ : Finset (Site4D Nf), IsGaugeInvariantObs (W γ)) :
    IsPatchGaugeInvariant (shortPolymerToPatch4D r₀ hNf W) := by
  have hrN : ∀ μ : Fin 4, r₀ < Nc μ := fun μ ↦ by have := hNc μ; omega
  have hr2 : ∀ μ : Fin 4, r₀ + 2 ≤ Nc μ := fun μ ↦ by have := hNc μ; omega
  intro g P
  unfold shortPolymerToPatch4D
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hproj : coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D (0 : Site4D Nc)) :=
    (Finset.mem_filter.mp hγ).2
  let Γ₀ := (shortPolymerEquivAnchorShape hNc).symm ((0 : Site4D Nc), s)
  have hΓ₀_val : Γ₀.1 = s.carrier.image (offsetSite4D (0 : Site4D Nc)) := rfl
  have hne : (coarsePolymerProj hNf γ).Nonempty := by rw [hproj, ← hΓ₀_val]; exact Γ₀.2.1
  have hspan : torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ r₀ := by
    rw [hproj, ← hΓ₀_val]; exact Γ₀.2.2
  have han0 : anchorSite4D r₀ (coarsePolymerProj hNf γ) = (0 : Site4D Nc) := by
    have hright := congrArg Prod.fst
      ((shortPolymerEquivAnchorShape hNc).apply_symm_apply ((0 : Site4D Nc), s))
    rw [hproj, ← hΓ₀_val]
    exact hright
  have hpatch_eq :
      patchAt4D r₀ (extendPatchConfig4D (Nc := Nc) (patchGaugeTransform g P)) (0 : Site4D Nc) =
      patchAt4D r₀ (gaugeTransform4D (extendPatchGauge4D (Nc := Nc) g)
        (extendPatchConfig4D (Nc := Nc) P)) (0 : Site4D Nc) := by
    rw [patchAt4D_extendPatchConfig4D hrN, patchAt4D_gaugeTransform_eq,
      patchAt4D_extendPatchConfig4D hrN]
    have hg_eq : (fun v : Fin 4 → Fin (r₀ + 2) ↦
        extendPatchGauge4D (Nc := Nc) g (fun ρ ↦ (0 : Site4D Nc) ρ + ((v ρ).val : ZMod (Nc ρ)))) =
        g := funext fun v ↦ extendPatchGauge4D_apply_cast hr2 g v
    rw [hg_eq]
  have hloc_eq := hloc γ
    (extendPatchConfig4D (Nc := Nc) (patchGaugeTransform g P))
    (gaugeTransform4D (extendPatchGauge4D (Nc := Nc) g) (extendPatchConfig4D (Nc := Nc) P))
    hne hspan (by rw [han0]; exact hpatch_eq)
  rw [hloc_eq, hgi γ (extendPatchGauge4D (Nc := Nc) g) (extendPatchConfig4D (Nc := Nc) P)]

/-- **`SFRB1b` (`reblockLongPolymer_tail_le`):**
    Double-rate exponential tail bound on the long-polymer remainder
    (`r₀ + 1 ≤ torusSpan4D Nc Γ_c`):
    since `2 * torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ torusSpan4D Nf γ + 1` (`SPLR3b`), every
    contributing fine polymer satisfies `2 * r₀ + 1 ≤ torusSpan4D Nf γ`, giving decay
    `exp(-kappaBanachUV * (2 * r₀ + 1))` against `polymerBanachNorm` and `16 * |Site4D Nc| *
    sitePolymerNorm`! -/
theorem reblockLongPolymer_tail_le
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (r₀ : ℕ)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (K_old : Finset (Site4D Nf) → ℝ)
    (hWK : ∀ (γ : Finset (Site4D Nf)) (V : Link4D Nc → G), |W γ V| ≤ |K_old γ|)
    (V : Link4D Nc → G) :
    (|∑ Γ_c : Finset (Site4D Nc),
        reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c| ≤
      Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) *
        polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old) ∧
    (|∑ Γ_c : Finset (Site4D Nc),
        reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c| ≤
      (Fintype.card (Site4D Nc) : ℝ) *
        (16 * sitePolymerNorm kappaBanachUV Nf K_old) *
        Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ))) := by
  have hk_pos : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
  let wTail (γ : Finset (Site4D Nf)) : ℝ :=
    Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) *
      (|K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)))
  have h1 : |∑ Γ_c : Finset (Site4D Nc),
        reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c| ≤
      Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) *
        polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun Γ_c ↦ reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c)
      (Finset.univ : Finset (Finset (Site4D Nc)))
    have hterm : ∀ Γ_c : Finset (Site4D Nc),
        |reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c| ≤
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wTail γ := by
      intro Γ_c
      unfold reblockPolymerActivity
      split_ifs with hge
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
        have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
        have h2 := two_mul_coarseSpan_le_fineSpan_add_one hNf γ
        rw [hproj] at h2
        have hfine_ge : 2 * r₀ + 1 ≤ torusSpan4D Nf γ := by omega
        have hfine_r : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ (torusSpan4D Nf γ : ℝ) := by
          exact_mod_cast hfine_ge
        have hexp_ge1 : (1 : ℝ) ≤
            Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) *
              Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc |W γ V| ≤ |K_old γ| := hWK γ V
          _ = |K_old γ| * 1 := (mul_one _).symm
          _ ≤ |K_old γ| * (Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) *
                Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (abs_nonneg _)
          _ = wTail γ := by dsimp [wTail]; ring
      · rw [abs_zero]
        exact Finset.sum_nonneg fun γ _ ↦ by dsimp [wTail]; positivity
    refine htri.trans ((Finset.sum_le_sum fun Γ_c _ ↦ hterm Γ_c).trans (le_of_eq ?_))
    rw [Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) wTail]
    unfold polymerBanachNorm
    rw [Finset.mul_sum]
  refine ⟨h1, h1.trans_eq ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_nf : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
    rw [← Fintype.card_congr (blockSiteEquiv hNf), Fintype.card_prod]
    have hb4 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [hb4, mul_comm]
  have hcard_r : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    exact_mod_cast hcard_nf
  unfold sitePolymerNorm
  rw [hcard_r]
  field_simp [hcard_pos.ne']

/-- **`SFRB1c` (`dressedBoltzmann4D_shortPolymer_reblock_eq`):**
    Exact (`=`) small-field (`Λ = ∅`) Boltzmann factorization routing a fine polymer sum
    `∑ γ : Finset (Site4D Nf), W γ V` (`W ∅ V = c_cell * |Site4D Nc|`) into
    `(z_base * exp c_cell) ^ |Site4D Nc| * dressedBoltzmann4D s β'_eff c'_rect
    (localPatchAction4D Φ_new + R_long) V` with automatic continuity, `IsPatchGaugeInvariant`,
    volume-free patch bound `16 * sitePolymerNorm`, and `exp(-kappaBanachUV * (2 * r₀ + 1))` long
    tail! -/
theorem dressedBoltzmann4D_shortPolymer_reblock_eq
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [Group G] [TopologicalSpace G]
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) {z_base c_cell β'_eff c'_rect : ℝ} (hz_base : 0 < z_base)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (K_old : Finset (Site4D Nf) → ℝ)
    (hW_cont : ∀ γ : Finset (Site4D Nf), Continuous (W γ))
    (hW_gi : ∀ γ : Finset (Site4D Nf), IsGaugeInvariantObs (W γ))
    (hW_empty : ∀ V : Link4D Nc → G, W ∅ V = c_cell * (Fintype.card (Site4D Nc) : ℝ))
    (hloc : ∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D Nc → G),
      (coarsePolymerProj hNf γ).Nonempty →
      torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ r₀ →
      patchAt4D r₀ V₁ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) =
        patchAt4D r₀ V₂ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) →
      W γ V₁ = W γ V₂)
    (hshift : ∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)) (V : Link4D Nc → G),
      W (equivShiftFinePolymer hNf v γ) V = W γ (fun e ↦ V (e.1 + v, e.2)))
    (hWK : ∀ (γ : Finset (Site4D Nf)) (V : Link4D Nc → G), |W γ V| ≤ |K_old γ|)
    (hK_shift : ∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)),
      |K_old (equivShiftFinePolymer hNf v γ)| = |K_old γ|) :
    let z_cell : ℝ := z_base * Real.exp c_cell
    let Φ_new : (PatchLinkIdx r₀ → G) → ℝ := shortPolymerToPatch4D r₀ hNf W
    let R_long : (Link4D Nc → G) → ℝ := fun V ↦
      ∑ Γ_c : Finset (Site4D Nc), reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c
    0 < z_cell ∧
    Continuous Φ_new ∧
    IsPatchGaugeInvariant Φ_new ∧
    Continuous R_long ∧
    (∀ p : PatchLinkIdx r₀ → G, |Φ_new p| ≤ 16 * sitePolymerNorm kappaBanachUV Nf K_old) ∧
    (∀ V : Link4D Nc → G,
      |R_long V| ≤
        (Fintype.card (Site4D Nc) : ℝ) * (16 * sitePolymerNorm kappaBanachUV Nf K_old) *
          Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ))) ∧
    (∀ V : Link4D Nc → G,
      z_base ^ (Fintype.card (Site4D Nc)) *
          dressedBoltzmann4D s β'_eff c'_rect (fun V' ↦ ∑ γ : Finset (Site4D Nf), W γ V') V =
        z_cell ^ (Fintype.card (Site4D Nc)) *
          dressedBoltzmann4D s β'_eff c'_rect
            (fun V' ↦ localPatchAction4D Φ_new V' + R_long V') V) := by
  intro z_cell Φ_new R_long
  have hz_cell : 0 < z_cell := mul_pos hz_base (Real.exp_pos c_cell)
  have hΦ_cont : Continuous Φ_new := continuous_shortPolymerToPatch4D r₀ hNf hW_cont
  have hΦ_gi : IsPatchGaugeInvariant Φ_new :=
    isPatchGaugeInvariant_shortPolymerToPatch4D hr₀ hNc hNf hloc hW_gi
  have hR_cont : Continuous R_long := by
    refine continuous_finsetSum _ fun Γ_c _ ↦ ?_
    unfold reblockPolymerActivity
    split_ifs
    · exact continuous_finsetSum _ fun γ _ ↦ hW_cont γ
    · exact continuous_const
  have hsup_all := shortPolymerToPatch4D_sup_and_osc_le hNc hNf W K_old hWK
  have hΦ_bd : ∀ p : PatchLinkIdx r₀ → G,
      |Φ_new p| ≤ 16 * sitePolymerNorm kappaBanachUV Nf K_old := fun p ↦
    (hsup_all.2.1 p).trans (hsup_all.2.2.2.2 hK_shift)
  have hR_bd : ∀ V : Link4D Nc → G,
      |R_long V| ≤
        (Fintype.card (Site4D Nc) : ℝ) * (16 * sitePolymerNorm kappaBanachUV Nf K_old) *
          Real.exp (-kappaBanachUV * ((2 * r₀ + 1 : ℕ) : ℝ)) := fun V ↦
    (reblockLongPolymer_tail_le hNf r₀ W K_old hWK V).2
  refine ⟨hz_cell, hΦ_cont, hΦ_gi, hR_cont, hΦ_bd, hR_bd, fun V ↦ ?_⟩
  have hsum_eq := shortPolymerToPatch4D_sum_eq hNc hNf W hloc hshift V
  change z_base ^ (Fintype.card (Site4D Nc)) *
      (wilsonBoltzmann4D s β'_eff V *
        Real.exp (c'_rect * symanzikRectAction4D s V + ∑ γ : Finset (Site4D Nf), W γ V)) =
    z_cell ^ (Fintype.card (Site4D Nc)) *
      (wilsonBoltzmann4D s β'_eff V *
        Real.exp (c'_rect * symanzikRectAction4D s V + (localPatchAction4D Φ_new V + R_long V)))
  rw [hsum_eq, hW_empty V]
  have hexp_pow : (Real.exp c_cell) ^ (Fintype.card (Site4D Nc)) =
      Real.exp (c_cell * (Fintype.card (Site4D Nc) : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm]
  have hz_pow : z_cell ^ (Fintype.card (Site4D Nc)) =
      z_base ^ (Fintype.card (Site4D Nc)) * Real.exp (c_cell * (Fintype.card (Site4D Nc) : ℝ)) := by
    dsimp [z_cell]
    rw [mul_pow, hexp_pow]
  rw [hz_pow]
  have hexp_split :
      Real.exp (c'_rect * symanzikRectAction4D s V +
          (c_cell * (Fintype.card (Site4D Nc) : ℝ) + localPatchAction4D Φ_new V + R_long V)) =
      Real.exp (c_cell * (Fintype.card (Site4D Nc) : ℝ)) *
        Real.exp (c'_rect * symanzikRectAction4D s V +
          (localPatchAction4D Φ_new V + R_long V)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [Φ_new, R_long]
    ring
  dsimp [Φ_new, R_long] at hexp_split ⊢
  rw [hexp_split]
  ring

end SFRB1

/-! ## Section 2 (`SFRB2`): Torus-Universal Fine-Cube Patch Potential (`j`-Independence) -/

section SFRB2

/-- Torus-independent fine-lattice hypercube `[0, 2 * r₀ + 1]⁴` covering all fine sites whose
    coarse projection `(u μ).val / 2` lands in `[0, r₀]⁴`. -/
abbrev FineCubeSite4D (r₀ : ℕ) : Type := Fin 4 → Fin (2 * (r₀ + 1))

/-- Coarse-coordinate halving map `FineCubeSite4D r₀ → (Fin 4 → Fin (r₀ + 1))`. -/
def coarseProjFineCube {r₀ : ℕ} (u : FineCubeSite4D r₀) : Fin 4 → Fin (r₀ + 1) :=
  fun μ ↦ ⟨(u μ).val / 2, by have := u μ |>.isLt; omega⟩

/-- Torus-independent (`0` `Nc` or `Nf` parameter!) range-`r₀` patch potential induced by a local
    fine-cube polymer rule `w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ`. -/
def patchFromFineCubeRule {G : Type*} (r₀ : ℕ)
    (w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ)
    (p : PatchLinkIdx r₀ → G) : ℝ :=
  ∑ s : CanonicalPatchShape4D r₀,
    ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
        γ₀.image coarseProjFineCube = s.carrier),
      w_cube γ₀ p

/-- **`SFRB2a` (`continuous_and_gaugeInv_patchFromFineCubeRule`):**
    Torus-universal continuity, `IsPatchGaugeInvariant`, and supremum bound for
    `patchFromFineCubeRule r₀ w_cube`. -/
theorem continuous_and_gaugeInv_patchFromFineCubeRule
    {G : Type*} [Group G] [TopologicalSpace G] (r₀ : ℕ)
    {w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ}
    {k_cube : Finset (FineCubeSite4D r₀) → ℝ}
    (hcont : ∀ γ₀ : Finset (FineCubeSite4D r₀), Continuous (w_cube γ₀))
    (hgi : ∀ γ₀ : Finset (FineCubeSite4D r₀), IsPatchGaugeInvariant (w_cube γ₀))
    (hbd : ∀ (γ₀ : Finset (FineCubeSite4D r₀)) (p : PatchLinkIdx r₀ → G),
      |w_cube γ₀ p| ≤ |k_cube γ₀|) :
    Continuous (patchFromFineCubeRule r₀ w_cube) ∧
    IsPatchGaugeInvariant (patchFromFineCubeRule r₀ w_cube) ∧
    (∀ p : PatchLinkIdx r₀ → G,
      |patchFromFineCubeRule r₀ w_cube p| ≤ ∑ γ₀ : Finset (FineCubeSite4D r₀), |k_cube γ₀|) := by
  have hc : Continuous (patchFromFineCubeRule r₀ w_cube) := by
    unfold patchFromFineCubeRule
    exact continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun γ₀ _ ↦ hcont γ₀
  have hg : IsPatchGaugeInvariant (patchFromFineCubeRule r₀ w_cube) := by
    intro g P
    unfold patchFromFineCubeRule
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ₀ _ ↦ hgi γ₀ g P
  refine ⟨hc, hg, fun p ↦ ?_⟩
  unfold patchFromFineCubeRule
  have h1 : |∑ s : CanonicalPatchShape4D r₀,
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = s.carrier), w_cube γ₀ p| ≤
      ∑ s : CanonicalPatchShape4D r₀,
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = s.carrier), |k_cube γ₀| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ₀ _ ↦ hbd γ₀ p)
  refine h1.trans ?_
  have hshape_inj : Function.Injective
      (fun s : CanonicalPatchShape4D r₀ ↦ s.carrier) := fun _ _ h ↦ CanonicalPatchShape4D.ext h
  have himg : (∑ c ∈ Finset.univ.image (fun s : CanonicalPatchShape4D r₀ ↦ s.carrier),
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = c), |k_cube γ₀|) =
      ∑ s : CanonicalPatchShape4D r₀,
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = s.carrier), |k_cube γ₀| :=
    Finset.sum_image fun _ _ _ _ h ↦ hshape_inj h
  have hsub : (∑ c ∈ Finset.univ.image (fun s : CanonicalPatchShape4D r₀ ↦ s.carrier),
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = c), |k_cube γ₀|) ≤
      ∑ c : Finset (Fin 4 → Fin (r₀ + 1)),
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = c), |k_cube γ₀| :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfib : (∑ c : Finset (Fin 4 → Fin (r₀ + 1)),
        ∑ γ₀ ∈ Finset.univ.filter (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
          γ₀.image coarseProjFineCube = c), |k_cube γ₀|) =
      ∑ γ₀ : Finset (FineCubeSite4D r₀), |k_cube γ₀| :=
    Finset.sum_fiberwise Finset.univ (fun γ₀ : Finset (FineCubeSite4D r₀) ↦
      γ₀.image coarseProjFineCube) (fun γ₀ ↦ |k_cube γ₀|)
  exact himg.ge.trans (hsub.trans_eq hfib)

/-- Canonical embedding of `FineCubeSite4D r₀` into `Site4D Nf` anchored at `0`. -/
def embedFineCubeSite4D {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (r₀ : ℕ) (u : FineCubeSite4D r₀) : Site4D Nf :=
  fun μ ↦ ((u μ).val : ZMod (Nf μ))

private lemma embedFineCubeSite4D_injective
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (embedFineCubeSite4D (Nf := Nf) r₀) := by
  intro u₁ u₂ h
  funext μ
  have hμ := congrFun h μ
  have hv := congrArg ZMod.val hμ
  have hlt1 : (u₁ μ).val < Nf μ := by
    have := (u₁ μ).isLt; have := hNc μ; have := hNf μ; omega
  have hlt2 : (u₂ μ).val < Nf μ := by
    have := (u₂ μ).isLt; have := hNc μ; have := hNf μ; omega
  simp only [embedFineCubeSite4D] at hv
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

private lemma coarseOfFineSite_embedFineCubeSite4D
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (u : FineCubeSite4D r₀) :
    coarseOfFineSite hNf (embedFineCubeSite4D (Nf := Nf) r₀ u) =
      offsetSite4D (0 : Site4D Nc) (coarseProjFineCube u) := by
  funext μ
  have hlt : (u μ).val < Nf μ := by
    have := (u μ).isLt; have := hNc μ; have := hNf μ; omega
  change ((((embedFineCubeSite4D (Nf := Nf) r₀ u μ).val / 2 : ℕ) : ZMod (Nc μ))) =
    (0 : ZMod (Nc μ)) + (((u μ).val / 2 : ℕ) : ZMod (Nc μ))
  simp only [embedFineCubeSite4D, zero_add]
  rw [ZMod.val_natCast_of_lt hlt]

/-- **`SFRB2b` (`shortPolymerToPatch4D_eq_patchFromFineCubeRule`):**
    **Exact Torus-Universality Theorem:** on **any** doubled torus `Nf μ = 2 * Nc μ` with
    `∀ μ, 3 * r₀ + 1 ≤ Nc μ` (including `boxHalf4D (2 ^ j * M₀)` and `boxFull4D (2 ^ j * M₀)` for
    all `j : ℕ`), if `W` agrees on `[0, 2 * r₀ + 1]⁴` with `w_cube`, then
    `shortPolymerToPatch4D r₀ hNf W = patchFromFineCubeRule r₀ w_cube` identically (`=`)! -/
theorem shortPolymerToPatch4D_eq_patchFromFineCubeRule
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [One G] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (hW_cube : ∀ (γ₀ : Finset (FineCubeSite4D r₀)) (V : Link4D Nc → G),
      γ₀.Nonempty →
      W (γ₀.image (embedFineCubeSite4D (Nf := Nf) r₀)) V =
        w_cube γ₀ (patchAt4D r₀ V (0 : Site4D Nc))) :
    shortPolymerToPatch4D r₀ hNf W = patchFromFineCubeRule r₀ w_cube := by
  have hrN : ∀ μ : Fin 4, r₀ < Nc μ := fun μ ↦ by have := hNc μ; omega
  have hinj_emb : Function.Injective (embedFineCubeSite4D (Nf := Nf) r₀) :=
    embedFineCubeSite4D_injective hNc hNf
  have hinj_off : Function.Injective
      (offsetSite4D (0 : Site4D Nc) : (Fin 4 → Fin (r₀ + 1)) → Site4D Nc) := by
    intro w₁ w₂ h
    funext μ
    have hμ := congrFun h μ
    change (0 : ZMod (Nc μ)) + ((w₁ μ).val : ZMod (Nc μ)) =
      (0 : ZMod (Nc μ)) + ((w₂ μ).val : ZMod (Nc μ)) at hμ
    rw [zero_add, zero_add] at hμ
    have hv := congrArg ZMod.val hμ
    have hlt1 : (w₁ μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (w₁ μ).isLt) (hrN μ)
    have hlt2 : (w₂ μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (w₂ μ).isLt) (hrN μ)
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext hv
  funext p
  unfold shortPolymerToPatch4D patchFromFineCubeRule
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Bijection between `γ₀` in `FineCubeSite4D r₀` and `γ` in `Site4D Nf` projecting to `s.carrier`.
  let fwd (γ₀ : Finset (FineCubeSite4D r₀)) : Finset (Site4D Nf) :=
    γ₀.image (embedFineCubeSite4D (Nf := Nf) r₀)
  let bwd (γ : Finset (Site4D Nf)) : Finset (FineCubeSite4D r₀) :=
    Finset.univ.filter (fun u : FineCubeSite4D r₀ ↦ embedFineCubeSite4D (Nf := Nf) r₀ u ∈ γ)
  refine (Finset.sum_nbij' fwd bwd
    (fun γ₀ hγ₀ ↦ ?_) (fun γ hγ ↦ ?_)
    (fun γ₀ _ ↦ ?_) (fun γ hγ ↦ ?_)
    (fun γ₀ hγ₀ ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ₀ ⊢
    unfold coarsePolymerProj fwd
    rw [Finset.image_image]
    have hcomp : (coarseOfFineSite hNf ∘ embedFineCubeSite4D (Nf := Nf) r₀) =
        (offsetSite4D (0 : Site4D Nc) ∘ coarseProjFineCube) :=
      funext fun u ↦ coarseOfFineSite_embedFineCubeSite4D hNc hNf u
    rw [hcomp, ← Finset.image_image, hγ₀]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    -- First show `fwd (bwd γ) = γ` whenever `coarsePolymerProj hNf γ = s.carrier.image ...`.
    have hfb : fwd (bwd γ) = γ := by
      ext y
      simp only [fwd, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hex ↦ by obtain ⟨u, hu, rfl⟩ := hex; exact hu, fun hy ↦ ?_⟩
      have hcy : coarseOfFineSite hNf y ∈ s.carrier.image (offsetSite4D (0 : Site4D Nc)) := by
        rw [← hγ]; exact Finset.mem_image_of_mem _ hy
      obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hcy
      have hy_lt : ∀ μ : Fin 4, (y μ).val < 2 * (r₀ + 1) := fun μ ↦ by
        have hμ := congrFun hw_eq μ
        have hyN : (y μ).val < Nf μ := ZMod.val_lt (y μ)
        have hdiv_lt : (y μ).val / 2 < Nc μ := by have := hNf μ; omega
        have hw_lt : (w μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (w μ).isLt) (hrN μ)
        change (0 : ZMod (Nc μ)) + ((w μ).val : ZMod (Nc μ)) =
          ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))) at hμ
        rw [zero_add] at hμ
        have hv := congrArg ZMod.val hμ
        rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt hw_lt] at hv
        have hw_le : (w μ).val ≤ r₀ := Nat.lt_succ_iff.mp (w μ).isLt
        omega
      refine ⟨fun μ ↦ ⟨(y μ).val, hy_lt μ⟩, ?_, ?_⟩
      · convert hy using 1
        funext μ
        simp [embedFineCubeSite4D]
      · funext μ
        simp [embedFineCubeSite4D]
    have himg_eq : (fwd (bwd γ)).image (coarseOfFineSite hNf) =
        s.carrier.image (offsetSite4D (0 : Site4D Nc)) := by
      rw [hfb]; exact hγ
    unfold fwd at himg_eq
    rw [Finset.image_image] at himg_eq
    have hcomp : (coarseOfFineSite hNf ∘ embedFineCubeSite4D (Nf := Nf) r₀) =
        (offsetSite4D (0 : Site4D Nc) ∘ coarseProjFineCube) :=
      funext fun u ↦ coarseOfFineSite_embedFineCubeSite4D hNc hNf u
    rw [hcomp, ← Finset.image_image] at himg_eq
    exact Finset.image_injective hinj_off himg_eq
  · ext u
    simp [fwd, bwd, hinj_emb.eq_iff]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    ext y
    simp only [fwd, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hex ↦ by obtain ⟨u, hu, rfl⟩ := hex; exact hu, fun hy ↦ ?_⟩
    have hcy : coarseOfFineSite hNf y ∈ s.carrier.image (offsetSite4D (0 : Site4D Nc)) := by
      rw [← hγ]; exact Finset.mem_image_of_mem _ hy
    obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hcy
    have hy_lt : ∀ μ : Fin 4, (y μ).val < 2 * (r₀ + 1) := fun μ ↦ by
      have hμ := congrFun hw_eq μ
      have hyN : (y μ).val < Nf μ := ZMod.val_lt (y μ)
      have hdiv_lt : (y μ).val / 2 < Nc μ := by have := hNf μ; omega
      have hw_lt : (w μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (w μ).isLt) (hrN μ)
      change (0 : ZMod (Nc μ)) + ((w μ).val : ZMod (Nc μ)) =
        ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))) at hμ
      rw [zero_add] at hμ
      have hv := congrArg ZMod.val hμ
      rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt hw_lt] at hv
      have hw_le : (w μ).val ≤ r₀ := Nat.lt_succ_iff.mp (w μ).isLt
      omega
    refine ⟨fun μ ↦ ⟨(y μ).val, hy_lt μ⟩, ?_, ?_⟩
    · convert hy using 1
      funext μ
      simp [embedFineCubeSite4D]
    · funext μ
      simp [embedFineCubeSite4D]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ₀
    have hne₀ : γ₀.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.image_empty] at hγ₀
      exact Finset.not_nonempty_empty (hγ₀ ▸ s.nonempty)
    rw [hW_cube γ₀ (extendPatchConfig4D (Nc := Nc) p) hne₀,
      patchAt4D_extendPatchConfig4D hrN p]

end SFRB2
/-! ## Section 3 (`SFRB3`): Fine-Cube Reblocked `DyadicGradedTower` Step Assembly -/

section SFRB3

local instance instNeZeroTwoPowMul_sfrb (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_sfrb (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_sfrb (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`SFRB3a` (`dyadicGradedTower_step_from_fineCube_reblock`):**
    Complete downward `DyadicGradedTower` step (`W → W'` across all `j : ℕ`) constructing the
    reblocked patch potential `Φ'_loc := Φ_reblock + patchFromFineCubeRule r₀ w_cube` via `SFRB2a`
    and `DWPR2a` (`symanzikRect_and_patch_twoChannel_contraction`), automatically discharging
    `Continuous Φ'_loc`, `IsPatchGaugeInvariant Φ'_loc`, `|c'_rect| ≤ C_rect`, `|Φ'_loc p| ≤ B_Φ`,
    and `j`-independence across `boxHalf4D (2 ^ j * M₀)` and `boxFull4D (2 ^ j * M₀)`! -/
theorem dyadicGradedTower_step_from_fineCube_reblock
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    {δ a₀ B_Φ β_lo β_target β_hi C_rect η_wrap η_l1 κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach)
    (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hβt_pos : 0 < β_target) (hCr_nn : 0 ≤ C_rect) (hBΦ_nn : 0 ≤ B_Φ)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (W : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 M₀)
    (hhot : β_target < W.β_eff)
    {z_cell β'_eff c'_rect δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hδ_l1_nn : 0 ≤ δ_l1)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi)
    (hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff)
    (hrect_cap : C_r1 / β_target ≤ (1 - ρ_r) * C_rect)
    (Φ_reblock : (PatchLinkIdx r₀ → G) → ℝ)
    (hreb_cont : Continuous Φ_reblock) (hreb_gi : IsPatchGaugeInvariant Φ_reblock)
    (hreb_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ_reblock p| ≤ ρ_p * B_Φ)
    (w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ)
    (k_cube : Finset (FineCubeSite4D r₀) → ℝ)
    (hw_cont : ∀ γ₀ : Finset (FineCubeSite4D r₀), Continuous (w_cube γ₀))
    (hw_gi : ∀ γ₀ : Finset (FineCubeSite4D r₀), IsPatchGaugeInvariant (w_cube γ₀))
    (hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D r₀)) (p : PatchLinkIdx r₀ → G),
      |w_cube γ₀ p| ≤ |k_cube γ₀|)
    (hk_new : (∑ γ₀ : Finset (FineCubeSite4D r₀), |k_cube γ₀|) ≤
      C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2)
    (hpatch_cap : C_p1 / β_target + C_p2 / β_target ^ 2 ≤ (1 - ρ_p) * B_Φ)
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
          (fun U' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) U' +
            R'_wrap_h j U') U)
    (hsmall_f : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
      cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
        (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
          (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
            (W.level (j + 1)).R_wrap_f Vf'))
        ∅ V =
      z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
          (fun V' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) V' +
            R'_wrap_f j V') V)
    (hmayer_h_l1 : ∀ j : ℕ,
      ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
              (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Uf' +
                (W.level (j + 1)).R_wrap_h Uf'))
            Λ U| ∂(linkHaar4D G (boxHalf4D (2 ^ j * M₀))) ≤
      δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D (2 ^ j * M₀))
          (fun U' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) U' +
            R'_wrap_h j U')))
    (hmayer_f_l1 : ∀ j : ℕ,
      ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D (2 ^ j * M₀))))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
            (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
              (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
                (W.level (j + 1)).R_wrap_f Vf'))
            Λ V| ∂(linkHaar4D G (boxFull4D (2 ^ j * M₀))) ≤
      (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D (2 ^ j * M₀))
          (fun V' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) V' +
            R'_wrap_f j V'))) :
    let Φ'_loc : (PatchLinkIdx r₀ → G) → ℝ :=
      fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p
    let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
    |c'_rect| ≤ C_rect ∧
    Continuous Φ'_loc ∧
    IsPatchGaugeInvariant Φ'_loc ∧
    (∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ) ∧
    ∃ W' : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect
        η'_w (η_wrap * 0 + (η_l1 + δ_l1 + 2 * η_l1 * δ_l1)) M₀,
      W'.β_bare = W.β_bare ∧
      W'.sharpnesses = W.sharpnesses ++ [a₀] ∧
      W'.β_eff = β'_eff ∧
      W'.c_rect = c'_rect ∧
      W'.Φ_loc = Φ'_loc := by
  intro Φ'_loc η'_w
  have hc_in : |W.c_rect| ≤ C_rect := by
    rw [← W.hrect_eq 0]; exact (W.htube 0).hrect_bd
  obtain ⟨hc'_bd, hpatch_ch⟩ := symanzikRect_and_patch_twoChannel_contraction
    hβt_pos hhot hCr_nn hBΦ_nn hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn
    hc_in hrect_step hrect_cap
  obtain ⟨hnew_cont, hnew_gi, hnew_sup⟩ :=
    continuous_and_gaugeInv_patchFromFineCubeRule r₀ hw_cont hw_gi hw_bd
  have hΦ'_cont : Continuous Φ'_loc := hreb_cont.add hnew_cont
  have hΦ'_gi : IsPatchGaugeInvariant Φ'_loc := fun g P ↦ by
    dsimp [Φ'_loc]; rw [hreb_gi g P, hnew_gi g P]
  have hΦ'_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ :=
    hpatch_ch Φ_reblock (patchFromFineCubeRule r₀ w_cube) hreb_bd
      (fun p ↦ (hnew_sup p).trans hk_new) hpatch_cap
  obtain ⟨W', hb, hsh, heff, hrect, hΦ⟩ :=
    dyadicGradedTower_step_from_level_mayer G F r₀ M₀ ha₀ hκ hB_ban h4_le W
      hz_cell hδ_l1_nn hβ'_lo hβ'_hi hc'_bd Φ'_loc hΦ'_cont hΦ'_gi hΦ'_bd
      R'_wrap_h R'_wrap_f hR'_h_cont hR'_f_cont hR'_h_ct hR'_f_ct
      hNf_h hNf_f hsmall_h hsmall_f hmayer_h_l1 hmayer_f_l1
  have hz0 : η_wrap * 0 + (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) = η_l1 + δ_l1 + 2 * η_l1 * δ_l1 := by
    ring
  rw [hz0]
  exact ⟨hc'_bd, hΦ'_cont, hΦ'_gi, hΦ'_bd, W', hb, hsh, heff, hrect, hΦ⟩

end SFRB3

/-! ## Section 4 (`SFRB4`): General-Range `GradedBudgetExitTube` Two-Loop `Form B` Weld -/

section SFRB4

/-- **`SFRB4a` (`faithful_twoLoopSchedule_formB_of_gradedBudgetExit`):**
    General-range `GradedBudgetExitTube` upgrade of `CSXD3e` producing the **exact existential
    signature of `Layer1UnbContract.formB_faithful`** (`InterfaceCheck.lean:1325–1334`):
    given Combes–Thomas rate `κ > 0`, Banach wrapping constant `B_banach ≥ 0`, crossover Poincaré
    gap `γ₀ > 0`, and rungwise `GradedBudgetExitTube` landing witnesses along
    `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc`, `DWPR1` + `EPFC4` automatically select `M₀` so
    that **every** rung `m : ℕ` satisfies `swapDefect4D ≤ 1 / 80` on `dyadicConfBase M₀ m` and
    `cubicDefect ≤ 1 / 120` on `8 * dyadicConfBase M₀ m` on `[SimplyConnectedSpace G_sc]`
    (contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`). -/
theorem faithful_twoLoopSchedule_formB_of_gradedBudgetExit
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ β_floor β_target C_rect κ B_banach γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hγ₀ : 0 < γ₀)
    (hexit_schedule : ∀ (M₀ : ℕ) [NeZero M₀],
      8 * r₀ ≤ M₀ →
      8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 2560 →
      ∃ (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ)
        (T_exit : ℕ → GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀)
        (η_w η_l1 : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) ∧
        Tendsto δβ_sc atTop (𝓝 0) ∧
        (∀ m : ℕ, (T_exit m).β_bare = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) ∧
        (∀ m : ℕ, (T_exit m).sharpnesses.length = m) ∧
        (∀ m : ℕ, η_w m ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))) ∧
        (∀ m : ℕ, η_l1 m ≤ 1 / 5120) ∧
        (∀ m : ℕ,
          GradedBudgetExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect
            (η_w m) (η_l1 m) (T_exit m)))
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
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ∃ (ℓ_conf : ℝ) (_ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
      (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have hβ_max_nn : 0 ≤ max (|β_floor|) (|β_target|) := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨M_min, h8r_min, _, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ hβ_max_nn hC_rect hγ₀
  obtain ⟨M_wrap, hMw_pos, _, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 2560)
  let M₀ : ℕ := max M_min M_wrap
  have hM₀_ge_min : M_min ≤ M₀ := le_max_left _ _
  have hM₀_ge_wrap : M_wrap ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMw_pos hM₀_ge_wrap
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM₀_ge_min
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 2560 := by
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
  obtain ⟨β_sc₀, δβ_sc, T_exit, η_w, η_l1, hβ0, hδ_lo, hδ_zero, hTbare, hTlen,
      hηw_bd, hηl1_bd, hT_gr⟩ :=
    hexit_schedule M₀ h8r_M₀ hηw_M₀
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc
    (hℓ := zero_lt_one) hM₀_pos hβ0 hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m := hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc) atTop atTop :=
    hasymp.2.2.1
  have hrung : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := fun m ↦ by
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect
        (T_exit m) :=
      (bareWilson_and_gradedBudget_to_exitTube G_sc F_sc r₀ hr₀).2 M₀ (T_exit m)
        (hT_gr m) ((hηw_bd m).trans hηw_M₀) (hηl1_bd m)
    have hβ_abs : |(T_exit m).β_eff| ≤ max (|β_floor|) (|β_target|) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ max (|β_floor|) (|β_target|) := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ max (|β_floor|) (|β_target|) := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM₀_ge_min hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd (T_exit m).hΦ_cont (T_exit m).hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ (T_exit m) hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hdm_pos : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀_pos m
    have hside_eq : 2 ^ (T_exit m).sharpnesses.length * M₀ = dyadicConfBase M₀ m := by
      rw [hTlen m]; rfl
    have : NeZero (2 ^ (T_exit m).sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc (T_exit m).sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) := by
      rw [(T_exit m).hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).hβ_bare (2 ^ (T_exit m).sharpnesses.length * M₀),
        hTbare m, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      (hsched_pos m).le hdm_pos hbridge).1
    exact ⟨hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨m₁, hm₁⟩ := (hsched_top.eventually_ge_atTop B_min).exists
    exact ⟨faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m₁, hm₁,
      dyadicConfBase M₀ m₁, dyadicConfBase_pos hM₀_pos m₁, (hrung m₁).1⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hnot_so3, 1, zero_lt_one, M₀, inferInstance, β_sc₀, δβ_sc,
    hβ0, hδ_lo, hδ_zero, hrung, hunb_swap, hunb_cub⟩

end SFRB4

end

end Aperanton.SmallFieldPolymerReblockAndFormBWeld4D
