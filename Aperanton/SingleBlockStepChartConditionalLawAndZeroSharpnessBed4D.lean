/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
import Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-!
# Single-Block-Step Fibre as an Exact Conditional Chart Law of `ymExpect4D` and Sharpness-Zero
  (`a = 0`) Coincidence Bed (`Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D`,
  `SBCL1`–`SBCL3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §23
(`2026-12-07 03:08 EST`, `HEAD = fbd0814c23`), answering Section 14 (lines 330–339, sub-step `(i)`)
of `STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md`.

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: Fubini Markov block-kernel pushforward (`HB3a`, `integral_stapledBlockKer`), zero-ghost
intra-block spanning-tree gauge reduction (`CovariantStapledBlockGauge4D`), `carrierOnto L` Haar
pushforward, `BIGS2b` (`finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral`), Root 827 `CTOB1`
(`a = 0` sharpness-zero bed), and Root 841 (`SBFM` curved Haar-Jacobian Maurey concentration).
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`
imports, and zero scratch imports.

## What this file proves

1. **`SBCL1` (`coarseGibbsMean4D`, `coarseBoltzmann4D_stapled_laws`,
   `ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect`, `treeGaugeFixedNonTree`,
   `treeGaugeFixedNonTree_props`, `integral_linkHaar4D_treePreimage_eq_nonTree_integral`):**
   - Defines `coarseGibbsMean4D G s a β Φ` with respect to `coarseBoltzmann4D G (stapledBlockKer G
     s a) s β` on `linkHaar4D G Nc`, proving `0 < coarseBoltzmann4D ... V`,
     `∫ V, coarseBoltzmann4D ... V = wilsonPartition4D G s β Nf`, and for every measurable fine
     event `G_sf : Set (Link4D Nf → G)` and continuous `F : (Link4D Nf → G) → ℝ` the exact one-step
     `ymExpect4D` tower identity
     `ymExpect4D G s β Nf (G_sf.indicator F) =
       coarseGibbsMean4D G s a β (condFluctExpect G s a β (G_sf.indicator F))`;
   - Defines the canonical intra-block spanning-tree gauge-fixed non-tree projection
     `treeGaugeFixedNonTree hNf U : NonTreeLink4D Nc Nf → G :=
       fun w ↦ gaugeTransform4D (intraBlockTreeGauge hNf U) U w.1`
     (which rotates all `15 |Nc|` intra-block tree links simultaneously to `1 ∈ G` without
     requiring the raw fine configuration `U` to be near `1` on tree links), proving continuity,
     exact intra-block gauge invariance (`coarseGaugeOf g = 1`), exact retraction on
     `extendTreeOne W`, and the zero-ghost Fubini reduction on measurable non-tree events `S_nt`
     with unit Jacobian `1`.
2. **`SBCL2` (`nonTreeBgToGroupField`, `nonTreeChartEvent4D`, `stapledChartNegLogDensity`,
   `stapledBlockKer_carrierOnto_eq`,
   `condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect`):**
   - Proves across every compact connected simple Lie group `(G, L)` (`H = carrierRange L`,
     `m = blockFibreLieDim L`, `D = blockFibreDim L Nc Nf`), every doubled 4D torus
     `Nf = 2 * Nc`, every non-tree background `W_bg : NonTreeLink4D Nc Nf → G`, every coarse
     configuration `V : Link4D Nc → G`, and every chart radius `0 < r_sf` with
     `√m * r_sf < haarChartRadius H hCl` that:
     (a) `nonTreeChartEvent4D L hNf W_bg r_sf` is measurable, intra-block-gauge-invariant, and has
         `0 < condFluctExpect G L.carrier.wilsonPlaq a β (G_chart.indicator 1) V ≤ 1`;
     (b) For every continuous `F_H : (Link4D Nf → H) → ℝ` whose pullback along `carrierOnto L` is
         intra-block-gauge-invariant, `condFluctExpect` on `nonTreeChartEvent4D` factors **exactly**
         as `P_fluct(G_chart | V) * boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity ...)
         (fun x ↦ F_H (blockFibreGroupField ... x))` (with `(haarChartConst H hCl) ^ K > 0`
         cancelling identically between numerator and denominator);
     (c) Substituting into `SBCL1` expresses `ymExpect4D` on `nonTreeChartEvent4D` as the exact
         `coarseGibbsMean4D` over `V` of `P_fluct(G_chart | V) * boxProbExpect ...`, and for every
         nonnegative observable `0 ≤ F_H` majorizes `ymExpect4D` on `nonTreeChartEvent4D` by
         `coarseGibbsMean4D ... (boxProbExpect ...)` with prefactor `1`.
3. **`SBCL3` (`stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity`,
   `ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect`,
   `latticeCurvedPlaqDipole4D`, `ymExpect4D_zero_beta_chartEvent_plaqDipole_subgaussian_mgf`):**
   - Degenerate sharpness-zero (`a = 0`, Root 819 / Root 827 `CTOB1`) bed: at `a = 0`
     (`stapledBlockKer = 1`, `Real.log 1 = 0`), `stapledChartNegLogDensity L Nc Nf 0 β W_bg V`
     equals Root 841's `curvedBlockFibreNegLogDensity L Nc Nf 0 β (nonTreeBgToGroupField L W_bg)
     (fun _ ↦ 0)` **identically** for every `V`, `ymExpect4D` on `nonTreeChartEvent4D` decouples
     into `ymExpect4D(G_chart.indicator 1) * curvedBlockFibreExpect L Nc Nf 0 β r_sf ...`, and at
     `β = 0` (`kappaBlockFibre L 0 0 = killingRatio L / 48 > 0` from Haar-Jacobian Ricci curvature
     alone, valid around **any** non-tree background `W_bg` with zero smallness hypothesis on
     `W_bg`) yields an unconditional sub-Gaussian plaquette-dipole MGF bound directly under
     `ymExpect4D G L.carrier.wilsonPlaq 0 Nf`.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- This module proves sub-step `(i)` of `HANDOFF_TO_f0b73852.md` §14 (lines 330–339) for ONE block
  step: the exact chart conditional law linking `ymExpect4D` and `condFluctExpect` on
  `nonTreeChartEvent4D` to `boxProbExpect` with `stapledChartNegLogDensity`, plus the `a = 0`
  coincidence bed with Root 841's `curvedBlockFibreNegLogDensity`.
- Sub-steps `(ii)`–`(iv)` of `HANDOFF_TO_f0b73852.md` §14 remain open:
  - `(ii)` for `a > 0`, `stapledChartNegLogDensity` uses the exact curved log-kernel
    `-Real.log (stapledBlockKer ...)` rather than Root 841's quadratic proxy, and after
    `intraBlockTreeGauge` a general small-plaquette fine configuration has non-tree background
    `W_bg` near `1` on intra-cell loops rather than within `10⁻⁸` of `1` on every torus link;
  - `(iii)` composing the single-step conditional law across all `K` dyadic RG block steps;
  - `(iv)` controlling the complementary large-field event `(nonTreeChartEvent4D ...)ᶜ` (and as
    noted in Root 841, at `a = 8` for `SU(2)` the `a > 0` midpoint-convexity box radius
    `r_sf ≤ 1.38 × 10⁻⁹` holds typical `O(1 / √β)` fluctuations only for `β ≳ 10¹⁷`).
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: UNCONDITIONAL, and it binds `ymExpect4D`.
No moment, Herbst or log-Sobolev premise: the hypotheses are the doubled torus, a chart radius
below the Haar chart radius, and a continuous observable invariant under the gauge changes
inside the blocks. WHAT IT IS: for ONE block step, the exact identity that writes `ymExpect4D`
of such an observable on the chart event around one non-tree background as the coarse Gibbs
mean of (the conditional weight of the event) times (an expectation on the box of chart
coordinates with the density `stapledChartNegLogDensity`). WHAT IT IS NOT: (1) at a sharpness
`a > 0` that density carries the exact logarithm of the block kernel, not the quadratic
penalty of root 841's density; the two agree at `a = 0` only, so root 841's convexity is not
yet a statement on this density; (2) one event around one background: a cover of the fibre by
such events, and the complement of the events, are open; (3) one step: the composition over
the scales is open. The moment bound of its last theorem is at the coupling zero (Haar).
-/

set_option autoImplicit false

namespace Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

noncomputable section

/-!
## Section 1 (`SBCL1`): Exact One-Step `ymExpect4D` Tower Law and Zero-Ghost Intra-Block
   Tree-Gauge Event Reduction
-/

section TowerAndTreeGauge

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Coarse-lattice Gibbs expectation with respect to the pushed-forward stapled block Boltzmann
    weight `coarseBoltzmann4D G (stapledBlockKer G s a) s β` on `linkHaar4D G Nc`. -/
def coarseGibbsMean4D {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (Φ : (Link4D Nc → G) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V * Φ V
        ∂(linkHaar4D G Nc)) /
    (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
        ∂(linkHaar4D G Nc))

/-- **`SBCL1a` (`coarseBoltzmann4D_stapled_laws`):**
    For every continuous `s : G → ℝ` and all `a β : ℝ`:
    1. `coarseBoltzmann4D G (stapledBlockKer G s a) s β V` is continuous in `V` and strictly
       positive at every coarse configuration `V : Link4D Nc → G`;
    2. Its `linkHaar4D G Nc` integral equals `wilsonPartition4D G s β Nf > 0`. -/
theorem coarseBoltzmann4D_stapled_laws {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) :
    Continuous (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β) ∧
    (∀ V : Link4D Nc → G,
      0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V) ∧
    (∫ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
          ∂(linkHaar4D G Nc)) =
      wilsonPartition4D G s β Nf := by
  have hK_cont : Continuous
      (Function.uncurry (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a)) :=
    continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  have hcb_cont : Continuous
      (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β) := by
    unfold coarseBoltzmann4D
    exact continuous_integral_compact (linkHaar4D G Nf)
      (fun V U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U)
      ((hK_cont.comp (Continuous.prodMk continuous_snd continuous_fst)).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd))
  have hcb_pos : ∀ V : Link4D Nc → G,
      0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
    intro V
    let fV : (Link4D Nf → G) → ℝ := fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U
    have hfV_cont : Continuous fV :=
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
        (continuous_wilsonBoltzmann4D G hs β)
    have hfV_pos : ∀ U : Link4D Nf → G, 0 < fV U := fun U ↦
      mul_pos (stapledBlockKer_pos G hs a U V) (Real.exp_pos _)
    have hne : (Set.univ : Set (Link4D Nf → G)).Nonempty := ⟨fun _ ↦ 1, Set.mem_univ _⟩
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hfV_cont.continuousOn
    have hle : ∀ U : Link4D Nf → G, fV U₀ ≤ fV U := fun U ↦ hmin (Set.mem_univ U)
    have hInt : Integrable fV (linkHaar4D G Nf) :=
      hfV_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_ge : fV U₀ ≤ ∫ U : Link4D Nf → G, fV U ∂(linkHaar4D G Nf) := by
      have hc : (∫ _U : Link4D Nf → G, fV U₀ ∂(linkHaar4D G Nf)) = fV U₀ := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← hc]
      exact integral_mono (integrable_const _) hInt hle
    exact lt_of_lt_of_le (hfV_pos U₀) hint_ge
  exact ⟨hcb_cont, hcb_pos,
    wilsonPartition4D_soft_block_eq G hK_cont (integral_stapledBlockKer G hs a) hs β⟩

/-- **`SBCL1b` (`ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect`):**
    Exact one-step `ymExpect4D` conditional tower law: for every continuous `s : G → ℝ`, every
    `a β : ℝ`, every measurable fine-lattice event `G_sf : Set (Link4D Nf → G)`, and every
    continuous observable `F : (Link4D Nf → G) → ℝ`,
    `ymExpect4D G s β Nf (G_sf.indicator F) =
      coarseGibbsMean4D G s a β (condFluctExpect G s a β (G_sf.indicator F))`
    (and taking `G_sf = Set.univ` yields `ymExpect4D G s β Nf F = coarseGibbsMean4D G s a β
    (condFluctExpect G s a β F)`). -/
theorem ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {G_sf : Set (Link4D Nf → G)} (hG_sf : MeasurableSet G_sf)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β Nf (G_sf.indicator F) =
      coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) s a β
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (G_sf.indicator F)) ∧
    ymExpect4D G s β Nf F =
      coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) s a β
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) := by
  have hmain : ∀ {E : Set (Link4D Nf → G)}, MeasurableSet E →
      ymExpect4D G s β Nf (E.indicator F) =
        coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) s a β
          (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (E.indicator F)) := by
    intro E hE
    obtain ⟨_, hcb_pos, hZ_eq⟩ :=
      coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc) hs a β
    unfold coarseGibbsMean4D condFluctExpect ymExpect4D
    rw [hZ_eq]
    congr 1
    have hcancel : ∀ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
          ((∫ U : Link4D Nf → G,
              stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
                wilsonBoltzmann4D s β U * E.indicator F U ∂(linkHaar4D G Nf)) /
            coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V) =
          ∫ U : Link4D Nf → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
              wilsonBoltzmann4D s β U * E.indicator F U ∂(linkHaar4D G Nf) :=
      fun V ↦ mul_div_cancel₀ _ (hcb_pos V).ne'
    simp_rw [hcancel]
    let H_cont : (Link4D Nf → G) × (Link4D Nc → G) → ℝ := fun p ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.1 p.2 *
        wilsonBoltzmann4D s β p.1 * F p.1
    have hH_cont : Continuous H_cont :=
      ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_fst)).mul
        (hF.comp continuous_fst)
    have hH_int : Integrable H_cont ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
      hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hInd_int : Integrable ((Prod.fst ⁻¹' E).indicator H_cont)
        ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
      hH_int.indicator (hE.preimage measurable_fst)
    have hpt : (Prod.fst ⁻¹' E).indicator H_cont =
        Function.uncurry (fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
            wilsonBoltzmann4D s β U * E.indicator F U) := by
      funext ⟨U, V⟩
      dsimp only [Function.uncurry]
      by_cases hU : U ∈ E
      · have hp : (U, V) ∈ Prod.fst ⁻¹' E := hU
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hU]
      · have hp : (U, V) ∉ Prod.fst ⁻¹' E := hU
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hU, mul_zero]
    rw [hpt] at hInd_int
    rw [← MeasureTheory.integral_integral_swap hInd_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hmul : (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          wilsonBoltzmann4D s β U * E.indicator F U) =
        fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          (wilsonBoltzmann4D s β U * E.indicator F U) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hmul, MeasureTheory.integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]
  refine ⟨hmain hG_sf, ?_⟩
  have huniv := hmain MeasurableSet.univ
  rwa [Set.indicator_univ] at huniv

/-- Canonical intra-block spanning-tree gauge-fixed non-tree projection: rotates all `15 |Nc|`
    intra-block spanning-tree links simultaneously to `1 ∈ G` via `intraBlockTreeGauge hNf U` and
    reads the resulting `49 |Nc|` non-tree links. -/
def treeGaugeFixedNonTree {H_grp : Type*} [Group H_grp] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → H_grp) : NonTreeLink4D Nc Nf → H_grp :=
  fun w ↦ gaugeTransform4D (intraBlockTreeGauge hNf U) U w.1

private lemma condStepSite_four_id_eq_add_fineOffset {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) :
    condStepSite
      (condStepSite
        (condStepSite (condStepSite z 0 (η 0)) 1 (η 1))
        2 (η 2))
      3 (η 3) = z + fineOffset (Nf := Nf) η := by
  funext ρ
  have hcs : ∀ (w : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite w ν b ρ =
        w ρ + (if ρ = ν then (boolStep b : ZMod (Nf ρ)) else 0) := by
    intro w ν b
    cases b
    · simp [condStepSite, boolStep]
    · by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · simp [condStepSite, shiftSite4D, h]
  rw [hcs, hcs, hcs, hcs]
  dsimp only [Pi.add_apply, fineOffset]
  fin_cases ρ <;> simp

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`SBCL1c` (`treeGaugeFixedNonTree_props`):**
    Structural laws of `treeGaugeFixedNonTree hNf`:
    1. Continuity on `Link4D Nf → G`;
    2. Exact invariance under every intra-block gauge transformation (`coarseGaugeOf g = 1`);
    3. Exact retraction on `extendTreeOne W` (`treeGaugeFixedNonTree hNf (extendTreeOne W) = W`);
    4. Exact reconstruction `gaugeTransform4D (intraBlockTreeGauge hNf U) U =
       extendTreeOne (treeGaugeFixedNonTree hNf U)`. -/
theorem treeGaugeFixedNonTree_props {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (treeGaugeFixedNonTree (H_grp := G) hNf) ∧
    (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U) ∧
    (∀ W : NonTreeLink4D Nc Nf → G, treeGaugeFixedNonTree hNf (extendTreeOne W) = W) ∧
    (∀ U : Link4D Nf → G,
      gaugeTransform4D (intraBlockTreeGauge hNf U) U =
        extendTreeOne (treeGaugeFixedNonTree hNf U)) := by
  have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous (fun U : Link4D Nf → G ↦ condStepHol U y ν b) := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hc_tree : ∀ y : Site4D Nf,
      Continuous (fun U : Link4D Nf → G ↦ intraBlockTreeGauge hNf U y) := fun y ↦ by
    unfold intraBlockTreeGauge fwdTransPath
    exact (((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul (hc_step _ _ _)
  have hc_proj : Continuous (treeGaugeFixedNonTree (H_grp := G) hNf) := by
    refine continuous_pi fun w ↦ ?_
    unfold treeGaugeFixedNonTree gaugeTransform4D
    exact ((hc_tree w.1.1).mul (continuous_apply w.1)).mul
      (hc_tree (shiftSite4D w.1.1 w.1.2)).inv
  have hgt_tree : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ (U : Link4D Nf → G) (y : Site4D Nf),
        intraBlockTreeGauge hNf (gaugeTransform4D g U) y =
          intraBlockTreeGauge hNf U y * (g y)⁻¹ := by
    intro g hgc U y
    set p := (blockSiteEquiv hNf).symm y
    have hy_eq : dblSite4D (Nf := Nf) p.1 + fineOffset (Nf := Nf) p.2 = y := by
      change blockSite4D p.1 p.2 = y
      exact (blockSiteEquiv hNf).apply_symm_apply y
    have hcs_gt : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
        condStepHol (gaugeTransform4D g U) z ν b =
          g z * condStepHol U z ν b * (g (condStepSite z ν b))⁻¹ := fun z ν b ↦ by
      cases b
      · simp [condStepHol, condStepSite]
      · simp [condStepHol, condStepSite, gaugeTransform4D]
    change fwdTransPath (gaugeTransform4D g U) (dblSite4D p.1) p.2 1 =
      fwdTransPath U (dblSite4D p.1) p.2 1 * (g y)⁻¹
    unfold fwdTransPath
    dsimp only [Equiv.Perm.coe_one, id_eq]
    rw [hcs_gt, hcs_gt, hcs_gt, hcs_gt,
      condStepSite_four_id_eq_add_fineOffset (dblSite4D p.1) p.2, hy_eq]
    have hg0 : g (dblSite4D p.1) = 1 := congrFun hgc p.1
    rw [hg0]
    group
  have hinv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U := by
    intro g hgc U
    funext w
    set g_tr := intraBlockTreeGauge hNf (gaugeTransform4D g U)
    have h1 : g_tr w.1.1 = intraBlockTreeGauge hNf U w.1.1 * (g w.1.1)⁻¹ :=
      hgt_tree g hgc U w.1.1
    have h2 : g_tr (shiftSite4D w.1.1 w.1.2) =
        intraBlockTreeGauge hNf U (shiftSite4D w.1.1 w.1.2) *
          (g (shiftSite4D w.1.1 w.1.2))⁻¹ :=
      hgt_tree g hgc U (shiftSite4D w.1.1 w.1.2)
    change g_tr w.1.1 * (g w.1.1 * U w.1 * (g (shiftSite4D w.1.1 w.1.2))⁻¹) *
        (g_tr (shiftSite4D w.1.1 w.1.2))⁻¹ =
      intraBlockTreeGauge hNf U w.1.1 * U w.1 *
        (intraBlockTreeGauge hNf U (shiftSite4D w.1.1 w.1.2))⁻¹
    rw [h1, h2]
    group
  have hret : ∀ W : NonTreeLink4D Nc Nf → G,
      treeGaugeFixedNonTree hNf (extendTreeOne W) = W := by
    intro W
    have hg1 : intraBlockTreeGauge hNf (extendTreeOne W) = fun _ ↦ 1 := by
      have heq := intraBlockTreeGauge_eq_of_tree_eq hNf
        (U₁ := extendTreeOne W) (U₂ := fun _ ↦ (1 : G))
        (fun e he ↦ by simp [extendTreeOne, he])
      rw [heq]
      funext y
      unfold intraBlockTreeGauge fwdTransPath
      have h1 : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
          condStepHol (fun _ : Link4D Nf ↦ (1 : G)) z ν b = 1 := fun z ν b ↦ by
        cases b <;> rfl
      simp only [h1, mul_one]
    funext w
    unfold treeGaugeFixedNonTree
    rw [hg1]
    simp [gaugeTransform4D, extendTreeOne, w.2]
  have hrec : ∀ U : Link4D Nf → G,
      gaugeTransform4D (intraBlockTreeGauge hNf U) U =
        extendTreeOne (treeGaugeFixedNonTree hNf U) := by
    intro U
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      rw [intraBlockTreeGauge_fixes_tree hNf U t]
      simp [extendTreeOne, he]
    · simp [extendTreeOne, he, treeGaugeFixedNonTree]
  exact ⟨hc_proj, hinv, hret, hrec⟩

/-- **`SBCL1d` (`integral_linkHaar4D_treePreimage_eq_nonTree_integral`):**
    Zero-ghost Fubini reduction on measurable non-tree events: for every measurable non-tree set
    `S_nt : Set (NonTreeLink4D Nc Nf → G)` and every continuous intra-block-gauge-invariant
    observable `Φ : (Link4D Nf → G) → ℝ`,
    `(∫ U in treeGaugeFixedNonTree hNf ⁻¹' S_nt, Φ U ∂(linkHaar4D G Nf)) =
      ∫ W in S_nt, Φ (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)`
    with exact unit Jacobian `1`. -/
theorem integral_linkHaar4D_treePreimage_eq_nonTree_integral
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {S_nt : Set (NonTreeLink4D Nc Nf → G)} (hS_nt : MeasurableSet S_nt)
    {Φ : (Link4D Nf → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Φ (gaugeTransform4D g U) = Φ U) :
    MeasurableSet (treeGaugeFixedNonTree (H_grp := G) hNf ⁻¹' S_nt) ∧
    (∫ U in treeGaugeFixedNonTree hNf ⁻¹' S_nt, Φ U ∂(linkHaar4D G Nf)) =
      ∫ W in S_nt, Φ (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf) := by
  obtain ⟨hc_proj, _, _, hrec⟩ := treeGaugeFixedNonTree_props G hNf
  have hpre_meas : MeasurableSet (treeGaugeFixedNonTree (H_grp := G) hNf ⁻¹' S_nt) :=
    hS_nt.preimage hc_proj.measurable
  refine ⟨hpre_meas, ?_⟩
  rw [← integral_indicator hpre_meas, ← integral_indicator hS_nt]
  let P : Link4D Nf → Prop := fun e ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ G) P
  let μ_tr : Measure (Subtype P → G) :=
    @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_tr :=
    @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _
      (fun _ ↦ probHaar G) _
  have hmp : MeasurePreserving me (linkHaar4D G Nf)
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    unfold linkHaar4D nonTreeHaar4D
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D Nf ↦ probHaar G) P
  have hsymm_eq : ∀ p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G),
      me.symm p = mergeTreeNonTree p.1 p.2 := by
    rintro ⟨U_tr, W⟩
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
  have hmp_symm : MeasurePreserving me.symm
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) (linkHaar4D G Nf) := hmp.symm
  rw [← hmp_symm.map_eq, me.symm.measurableEmbedding.integral_map]
  have hmerge_cont : Continuous fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
      mergeTreeNonTree p.1 p.2 := by
    refine continuous_pi fun e ↦ ?_
    unfold mergeTreeNonTree
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : TreeLink4D Nc Nf)).comp continuous_fst
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp continuous_snd
  have hΦ_prod_cont : Continuous
      (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦ Φ (me.symm p)) := by
    simp_rw [hsymm_eq]; exact hΦ_cont.comp hmerge_cont
  have hΦ_prod_int : Integrable
      (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦ Φ (me.symm p))
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) :=
    hΦ_prod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInd_prod_int : Integrable
      (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
        ((treeGaugeFixedNonTree hNf ⁻¹' S_nt).indicator Φ) (me.symm p))
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    have heq : (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
          ((treeGaugeFixedNonTree hNf ⁻¹' S_nt).indicator Φ) (me.symm p)) =
        (me.symm ⁻¹' (treeGaugeFixedNonTree hNf ⁻¹' S_nt)).indicator
          (fun p ↦ Φ (me.symm p)) := by
      funext p
      by_cases hp : me.symm p ∈ treeGaugeFixedNonTree hNf ⁻¹' S_nt
      · have hp' : p ∈ me.symm ⁻¹' (treeGaugeFixedNonTree hNf ⁻¹' S_nt) := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ me.symm ⁻¹' (treeGaugeFixedNonTree hNf ⁻¹' S_nt) := hp
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [heq]
    exact hΦ_prod_int.indicator (hpre_meas.preimage me.symm.measurable)
  rw [MeasureTheory.integral_prod _ hInd_prod_int]
  set I₀ : ℝ := ∫ W : NonTreeLink4D Nc Nf → G,
    S_nt.indicator (fun W' ↦ Φ (extendTreeOne W')) W ∂(nonTreeHaar4D G Nc Nf)
  have hc_ext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hslice_const : ∀ U_tr : TreeLink4D Nc Nf → G,
      (∫ W : NonTreeLink4D Nc Nf → G,
        ((treeGaugeFixedNonTree hNf ⁻¹' S_nt).indicator Φ) (me.symm (U_tr, W))
          ∂(nonTreeHaar4D G Nc Nf)) = I₀ := by
    intro U_tr
    simp_rw [hsymm_eq]
    set g₀ : Site4D Nf → G :=
      intraBlockTreeGauge hNf (mergeTreeNonTree U_tr (fun _ ↦ 1))
    have hg₀_coarse : coarseGaugeOf (Nc := Nc) g₀ = 1 :=
      coarseGaugeOf_intraBlockTreeGauge hNf _
    let bilat : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
      fun W w ↦ g₀ w.1.1 * W w * (g₀ (shiftSite4D w.1.1 w.1.2))⁻¹
    have hbilat_mp : MeasurePreserving bilat
        (nonTreeHaar4D G Nc Nf) (nonTreeHaar4D G Nc Nf) := by
      have hb_cont : Continuous bilat :=
        continuous_pi fun w ↦
          ((continuous_const.mul (continuous_apply w)).mul continuous_const)
      refine ⟨hb_cont.measurable, ?_⟩
      unfold nonTreeHaar4D
      symm
      refine Measure.pi_eq fun s_pi hs_pi ↦ ?_
      rw [Measure.map_apply hb_cont.measurable (MeasurableSet.univ_pi hs_pi)]
      have hpre_pi : bilat ⁻¹' (Set.univ.pi s_pi) =
          Set.univ.pi (fun w : NonTreeLink4D Nc Nf ↦
            (fun u : G ↦ g₀ w.1.1 * u * (g₀ (shiftSite4D w.1.1 w.1.2))⁻¹) ⁻¹' (s_pi w)) := by
        ext W; simp [bilat]
      rw [hpre_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      exact (measurePreserving_bilateral_mul G (g₀ w.1.1)
        (g₀ (shiftSite4D w.1.1 w.1.2))⁻¹).measure_preimage (hs_pi w).nullMeasurableSet
    have hpt_W : ∀ W : NonTreeLink4D Nc Nf → G,
        ((treeGaugeFixedNonTree hNf ⁻¹' S_nt).indicator Φ) (mergeTreeNonTree U_tr W) =
          S_nt.indicator (fun W' ↦ Φ (extendTreeOne W')) (bilat W) := by
      intro W
      have hg_eq : intraBlockTreeGauge hNf (mergeTreeNonTree U_tr W) = g₀ :=
        intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by
          simp [mergeTreeNonTree, he]
      have hproj_eq : treeGaugeFixedNonTree hNf (mergeTreeNonTree U_tr W) = bilat W := by
        funext w
        unfold treeGaugeFixedNonTree
        rw [hg_eq]
        simp [bilat, gaugeTransform4D, mergeTreeNonTree, w.2]
      have hval_eq : Φ (mergeTreeNonTree U_tr W) = Φ (extendTreeOne (bilat W)) := by
        rw [← hΦ_inv g₀ hg₀_coarse (mergeTreeNonTree U_tr W), ← hg_eq,
          hrec (mergeTreeNonTree U_tr W), hproj_eq]
      by_cases hmem : bilat W ∈ S_nt
      · have hm' : mergeTreeNonTree U_tr W ∈ treeGaugeFixedNonTree hNf ⁻¹' S_nt := by
          simpa [hproj_eq] using hmem
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hmem, hval_eq]
      · have hm' : mergeTreeNonTree U_tr W ∉ treeGaugeFixedNonTree hNf ⁻¹' S_nt := by
          simpa [hproj_eq] using hmem
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hmem]
    simp_rw [hpt_W]
    have hsm : AEStronglyMeasurable (S_nt.indicator fun W' ↦ Φ (extendTreeOne W'))
        (Measure.map bilat (nonTreeHaar4D G Nc Nf)) := by
      rw [hbilat_mp.map_eq]
      exact ((hΦ_cont.comp hc_ext).measurable.indicator hS_nt).aestronglyMeasurable
    have hmap := integral_map hbilat_mp.measurable.aemeasurable hsm
    rw [hbilat_mp.map_eq] at hmap
    exact hmap.symm
  simp_rw [hslice_const]
  rw [integral_const, probReal_univ, one_smul]

end TowerAndTreeGauge

/-!
## Section 2 (`SBCL2`): Exact Pullback of `condFluctExpect` and `ymExpect4D` onto `boxProbExpect`
   on `[-r_sf, r_sf]^D`
-/

/-- Unitary fine-lattice background `Link4D Nf → carrierRange L` extending any non-tree background
    `W_bg : NonTreeLink4D Nc Nf → G` by `1 ∈ carrierRange L` on all `15 |Nc|` intra-block tree
    links. -/
def nonTreeBgToGroupField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W_bg : NonTreeLink4D Nc Nf → G) : Link4D Nf → carrierRange L :=
  extendTreeOne fun w ↦ carrierOnto L (W_bg w)

/-- Intra-block-gauge-invariant Lie-chart small-field event around any non-tree background `W_bg`:
    after rotating all `15 |Nc|` intra-block tree links to `1 ∈ G` via `intraBlockTreeGauge`, every
    non-tree link `w` lies in `carrierOnto L (W_bg w) * expCubeSet H hCl r_sf`. -/
def nonTreeChartEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G) (r_sf : ℝ) : Set (Link4D Nf → G) :=
  { U : Link4D Nf → G |
    ∀ w : NonTreeLink4D Nc Nf,
      carrierOnto L (treeGaugeFixedNonTree hNf U w) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg w) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf }

/-- Exact curved single-block-step chart negative log-density on `[-r_sf, r_sf]^D` combining:
    1. `-wilsonAction4D (matrixPlaq L) β U_x`,
    2. `-Real.log (stapledBlockKer H (matrixPlaq L) a U_x (carrierOnto L ∘ V))`,
    3. `-∑ k : Fin K, Real.log (max ((1 / 2) ^ m) (haarExpJacobian (chartToLie ...)))`. -/
def stapledChartNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let U_x := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x
  (-wilsonAction4D (matrixPlaq L) β U_x) -
    Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_x
      (fun ℓ ↦ carrierOnto L (V ℓ))) -
    ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
      (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))

private lemma cubeIterIntegral_eq_boxIterIntegral :
    ∀ (D : ℕ) (a b : ℝ) (f : (Fin D → ℝ) → ℝ),
      cubeIterIntegral D a b f = boxIterIntegral D a b f
  | 0, _, _, _ => rfl
  | D + 1, a, b, f => by
      simp only [cubeIterIntegral, boxIterIntegral]
      congr 1; funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral D a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma continuous_boxIterIntegral_param (n : ℕ) (a b : ℝ) :
    ∀ {P : Type*} [TopologicalSpace P] {h_j : P → (Fin n → ℝ) → ℝ},
      Continuous (Function.uncurry h_j) →
      Continuous (fun p : P ↦ boxIterIntegral n a b (h_j p)) := by
  induction n with
  | zero =>
      intro P _ h_j hhj
      dsimp only [boxIterIntegral]
      exact hhj.comp (Continuous.prodMk continuous_id continuous_const)
  | succ d ih =>
      intro P _ h_j hhj
      dsimp only [boxIterIntegral]
      let h_next : (P × ℝ) → (Fin d → ℝ) → ℝ :=
        fun q xs ↦ h_j q.1 (Fin.cons q.2 xs)
      have hh_next : Continuous (Function.uncurry h_next) := by
        refine hhj.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
        refine continuous_pi fun idx ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_snd.comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hstep : Continuous (fun q : P × ℝ ↦ boxIterIntegral d a b (h_next q)) :=
        ih hh_next
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : P) (t : ℝ) ↦ boxIterIntegral d a b (fun xs ↦ h_j p (Fin.cons t xs)))
        hstep a b

/-- **`SBCL2a` (`stapledBlockKer_carrierOnto_eq`):**
    Exact compatibility of `stapledBlockKer` under `carrierOnto L : G →* carrierRange L`: because
    `L.carrier.wilsonPlaq g = matrixPlaq L (carrierOnto L g)` and `probHaar_map_carrierOnto L`
    pushes `probHaar G` forward to `probHaar (carrierRange L)` (handling nontrivial centers `Z(G)`
    without restriction), `stapledBlockKer` on `G` equals `stapledBlockKer` on `carrierRange L`. -/
theorem stapledBlockKer_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V =
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (fun e ↦ carrierOnto L (U e)) (fun ℓ ↦ carrierOnto L (V ℓ)) := by
  let H := carrierRange L
  let U_H : Link4D Nf → H := fun e ↦ carrierOnto L (U e)
  have hcs_hom : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepHol U_H y ν b = carrierOnto L (condStepHol U y ν b) := fun y ν b ↦ by
    cases b
    · simp [condStepHol]
    · rfl
  have hfwd_hom : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath U_H z η σ = carrierOnto L (fwdTransPath U z η σ) := fun z η σ ↦ by
    unfold fwdTransPath
    simp only [hcs_hom, map_mul]
  have hpath_hom : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy U_H ℓ η σ = carrierOnto L (stapledPathHolonomy U ℓ η σ) :=
    fun ℓ η σ ↦ by
      unfold stapledPathHolonomy longTwoStep
      simp only [hfwd_hom, U_H, map_mul, map_inv]
  have hact_eq : ∀ (ℓ : Link4D Nc) (v : G),
      stapledLinkAct L.carrier.wilsonPlaq a U ℓ v =
        stapledLinkAct (matrixPlaq L) a U_H ℓ (carrierOnto L v) := fun ℓ v ↦ by
    rw [stapledLinkAct_def, stapledLinkAct_def]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hpath_hom ℓ η σ, ← map_inv, ← map_mul]
    rfl
  have hnorm_eq : ∀ ℓ : Link4D Nc,
      stapledLinkNorm G L.carrier.wilsonPlaq a U ℓ =
        stapledLinkNorm H (matrixPlaq L) a U_H ℓ := fun ℓ ↦ by
    unfold stapledLinkNorm
    simp_rw [hact_eq ℓ]
    have hc_act : Continuous (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a U_H ℓ w)) := by
      have hfn_act : (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a U_H ℓ w)) =
          fun w : H ↦ Real.exp ((a / 192) *
            ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              matrixPlaq L ((stapledPathHolonomy U_H ℓ η σ)⁻¹ * w)) := by
        funext w; rw [stapledLinkAct_def]
      rw [hfn_act]
      exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
          continuous_finsetSum _ fun σ _ ↦
            (continuous_matrixPlaq L).comp (continuous_const.mul continuous_id)))
    have hmp : Measure.map (carrierOnto L) (probHaar G) = probHaar H :=
      probHaar_map_carrierOnto L
    have hsm : AEStronglyMeasurable
        (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a U_H ℓ w))
        (Measure.map (carrierOnto L) (probHaar G)) := by
      rw [hmp]; exact hc_act.aestronglyMeasurable
    have hmap := integral_map (continuous_carrierOnto L).measurable.aemeasurable hsm
    rw [hmp] at hmap
    exact hmap.symm
  unfold stapledBlockKer stapledLinkKer
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [hact_eq ℓ (V ℓ), hnorm_eq ℓ]

/-- **`SBCL2b` (`condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect`):**
    Exact one-step conditional chart law (`HANDOFF_TO_f0b73852.md` §14 lines 330–339, sub-step
    `(i)`): across every compact connected simple Lie group `(G, L)`, every doubled 4D torus
    `Nf = 2 * Nc`, every `a β : ℝ`, every non-tree background `W_bg : NonTreeLink4D Nc Nf → G`, and
    every `0 < r_sf` with `√m * r_sf < haarChartRadius H hCl`:
    1. `nonTreeChartEvent4D L hNf W_bg r_sf` is measurable, intra-block-gauge-invariant, and
       `stapledChartNegLogDensity L Nc Nf a β W_bg V` is continuous on `ℝ^D` for every `V`;
    2. For every coarse field `V : Link4D Nc → G`,
       `0 < condFluctExpect G L.carrier.wilsonPlaq a β (G_chart.indicator 1) V ≤ 1`;
    3. For every continuous `F_H : (Link4D Nf → carrierRange L) → ℝ` whose pullback
       `fun U ↦ F_H (fun e ↦ carrierOnto L (U e))` is intra-block-gauge-invariant,
       `condFluctExpect` on `G_chart` factors **exactly** as `P_fluct(G_chart | V) *
       boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
       (fun x ↦ F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x))`;
    4. `ymExpect4D` on `G_chart` equals the `coarseGibbsMean4D` over `V` of that factored product,
       and when `∀ U_H, 0 ≤ F_H U_H`, is bounded above by `coarseGibbsMean4D` of `boxProbExpect`
       with prefactor `1`. -/
theorem condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
    let D := blockFibreDim L Nc Nf
    let V_bg := nonTreeBgToGroupField L W_bg
    MeasurableSet G_chart ∧
    (∀ V : Link4D Nc → G, Continuous (stapledChartNegLogDensity L Nc Nf a β W_bg V)) ∧
    (∀ V : Link4D Nc → G,
      0 < condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ≤ 1) ∧
    (∀ {F_H : (Link4D Nf → carrierRange L) → ℝ},
      Continuous F_H →
      (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_H (fun e ↦ carrierOnto L (U e))) →
      (∀ V : Link4D Nc → G,
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V =
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
            boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
              (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) ∧
      ymExpect4D G L.carrier.wilsonPlaq β Nf
          (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) =
        coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (fun V ↦
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
                (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
              boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
                (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) ∧
      ((∀ U_H : Link4D Nf → carrierRange L, 0 ≤ F_H U_H) →
        ymExpect4D G L.carrier.wilsonPlaq β Nf
            (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) ≤
          coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (fun V ↦
              boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
                (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let D := blockFibreDim L Nc Nf
  let V_bg := nonTreeBgToGroupField L W_bg
  let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  -- Map `NonTreeLink4D Nc Nf → G` onto `Fin K → H` via `carrierOnto L` and `nonTreeIndexEquiv`:
  let eqvNT := nonTreeIndexEquiv Nc Nf
  let ψ_onto : (NonTreeLink4D Nc Nf → G) → (Fin K → H) :=
    fun W k ↦ carrierOnto L (W (eqvNT.symm k))
  have hψ_cont : Continuous ψ_onto :=
    continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply (eqvNT.symm k))
  have hψ_mp : MeasurePreserving ψ_onto (nonTreeHaar4D G Nc Nf)
      (Measure.pi fun _ : Fin K ↦ probHaar H) := by
    let ψ_1 : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → H) :=
      fun W w ↦ carrierOnto L (W w)
    have hmp1 : MeasurePreserving ψ_1 (nonTreeHaar4D G Nc Nf)
        (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar H) := by
      unfold nonTreeHaar4D
      exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ H) eqvNT
    have hmp2 : MeasurePreserving me_k
        (Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar H)
        (Measure.pi fun _ : Fin K ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin K ↦ probHaar H) eqvNT
    have hcomp : me_k ∘ ψ_1 = ψ_onto := by
      funext W k
      change (me_k (ψ_1 W)) k = carrierOnto L (W (eqvNT.symm k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K ↦ H) eqvNT (ψ_1 W) (eqvNT.symm k)
      rwa [eqvNT.apply_symm_apply] at h
    simpa [hcomp] using hmp2.comp hmp1
  let U_bgK : Fin K → H := fun k ↦ carrierOnto L (W_bg (eqvNT.symm k))
  let S_K : Set (Fin K → H) :=
    { u : Fin K → H |
      ∀ k : Fin K, u k ∈ (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf }
  let S_nt : Set (NonTreeLink4D Nc Nf → G) := ψ_onto ⁻¹' S_K
  have hSK_meas : MeasurableSet S_K :=
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K U_bgK
      (F := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hSnt_meas : MeasurableSet S_nt := hSK_meas.preimage hψ_cont.measurable
  have hGchart_eq : G_chart = treeGaugeFixedNonTree hNf ⁻¹' S_nt := by
    ext U
    change (∀ w : NonTreeLink4D Nc Nf,
        carrierOnto L (treeGaugeFixedNonTree hNf U w) ∈
          (fun g : H ↦ carrierOnto L (W_bg w) * g) '' expCubeSet H hCl r_sf) ↔
      ∀ k : Fin K,
        carrierOnto L (treeGaugeFixedNonTree hNf U (eqvNT.symm k)) ∈
          (fun g : H ↦ carrierOnto L (W_bg (eqvNT.symm k)) * g) '' expCubeSet H hCl r_sf
    constructor
    · intro h k; exact h (eqvNT.symm k)
    · intro h w
      have hw := h (eqvNT w)
      rwa [eqvNT.symm_apply_apply] at hw
  have hGchart_meas : MeasurableSet G_chart := by
    rw [hGchart_eq]
    exact (treeGaugeFixedNonTree_props G hNf).1.measurable hSnt_meas
  -- Continuity of `blockFibreGroupField` and `stapledChartNegLogDensity`:
  have hslice_c : ∀ k : Fin K,
      Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hW_cont : ∀ V : Link4D Nc → G,
      Continuous (stapledChartNegLogDensity L Nc Nf a β W_bg V) := fun V ↦ by
    unfold stapledChartNegLogDensity
    have hw_c : Continuous (fun x : Fin D → ℝ ↦
        -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))).neg
    have hker_c : Continuous (fun x : Fin D → ℝ ↦
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ)))) :=
      ((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hgrp_c).log
        (fun x ↦ (stapledBlockKer_pos H hH_cont a _ _).ne')
    have hjac_c : Continuous (fun x : Fin D → ℝ ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))).log
          (fun _ ↦ (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
            (le_max_left _ _)).ne')
    exact (hw_c.sub hker_c).sub hjac_c
  -- Pointwise Boltzmann × kernel × Jacobian identity on `[-r_sf, r_sf]^D`:
  have hexp_negW : ∀ (V : Link4D Nc → G) (x : Fin D → ℝ),
      (∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf) →
      Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x) =
        stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ)) *
          wilsonBoltzmann4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x) *
          ∏ k : Fin K,
            haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))) := by
    intro V x hx
    have hnorm_k : ∀ k : Fin K,
        frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 := by
      intro k
      rw [frobNorm_chartToLie]
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2.trans
        (hr_lt.le.trans (haarChartRadius_le_tenth H hCl))
    unfold stapledChartNegLogDensity
    dsimp only
    have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
        ∑ k : Fin K, Real.log
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))]
    rw [hsum_eq]
    set A_w := wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)
    set L_k := Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
      (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ)))
    set S_j := ∑ k : Fin K, Real.log
      (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))
    have halg : -(-A_w - L_k - S_j) = L_k + A_w + S_j := by ring
    rw [halg, Real.exp_add, Real.exp_add,
      Real.exp_log (stapledBlockKer_pos H hH_cont a _ _), Real.exp_sum]
    unfold wilsonBoltzmann4D
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (haarExpJacobian_pos (hnorm_k k))
  -- Core numerator evaluation lemma on `G_chart` for any intra-block-invariant `F_H`:
  have hbox_congr_on : ∀ (n : ℕ) {f g : (Fin n → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc (-r_sf) r_sf) → f x = g x) →
      boxIterIntegral n (-r_sf) r_sf f = boxIterIntegral n (-r_sf) r_sf g := by
    intro n
    induction n with
    | zero =>
        intro f g _ _ hfg
        exact hfg Fin.elim0 fun i ↦ i.elim0
    | succ d ih =>
        intro f g hf hg hfg
        dsimp only [boxIterIntegral]
        have hle : -r_sf ≤ r_sf := by linarith
        refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
        rw [Set.uIcc_of_le hle] at hx₀
        have hc_cons : Continuous (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) x₀ xs) := by
          refine continuous_pi fun i ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact continuous_const
          · exact continuous_apply j
        refine ih (hf.comp hc_cons) (hg.comp hc_cons) fun xs hxs ↦ hfg (Fin.cons x₀ xs) fun i ↦ ?_
        refine Fin.cases hx₀ (fun j ↦ hxs j) i
  have hnum_eval : ∀ (V : Link4D Nc → G) {F_H : (Link4D Nf → H) → ℝ},
      Continuous F_H →
      (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_H (fun e ↦ carrierOnto L (U e))) →
      (∫ U : Link4D Nf → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (G_chart.indicator (fun U' ↦ F_H (fun e ↦ carrierOnto L (U' e))) U)
            ∂(linkHaar4D G Nf)) =
        (haarChartConst H hCl) ^ K *
          boxIterIntegral D (-r_sf) r_sf
            (fun x : Fin D → ℝ ↦
              F_H (blockFibreGroupField L Nc Nf V_bg x) *
                Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x)) := by
    intro V F_H hFH_cont hFH_inv
    let Φ : (Link4D Nf → G) → ℝ := fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
        F_H (fun e ↦ carrierOnto L (U e))
    have hΦ_cont : Continuous Φ :=
      ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_cont a V).mul
        (continuous_wilsonBoltzmann4D G hs_cont β)).mul
        (hFH_cont.comp (continuous_pi fun e ↦
          (continuous_carrierOnto L).comp (continuous_apply e)))
    have hΦ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G, Φ (gaugeTransform4D g U) = Φ U := fun g hgc U ↦ by
      dsimp only [Φ]
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs_cont hs_conj a hgc U V,
        wilsonBoltzmann4D_gauge_invariant L.carrier.wilsonPlaq hs_conj β g U,
        hFH_inv g hgc U]
    have hind_eq : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (G_chart.indicator (fun U' ↦ F_H (fun e ↦ carrierOnto L (U' e))) U)) =
        G_chart.indicator Φ := by
      funext U
      by_cases hU : U ∈ G_chart
      · simp [Φ, Set.indicator_of_mem hU]
      · simp [Φ, Set.indicator_of_notMem hU]
    rw [hind_eq, integral_indicator hGchart_meas, hGchart_eq,
      (integral_linkHaar4D_treePreimage_eq_nonTree_integral G hNf hSnt_meas hΦ_cont hΦ_inv).2]
    -- Rewrite `Φ (extendTreeOne W)` as `F_K (ψ_onto W)` on `Fin K → H`:
    let liftK : (Fin K → H) → (Link4D Nf → H) :=
      fun u ↦ extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦ u (eqvNT w))
    have hliftK_cont : Continuous liftK := by
      refine continuous_pi fun e ↦ ?_
      dsimp only [liftK]
      unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_eq_left he]
        exact continuous_apply (eqvNT ⟨e, he⟩)
      · simp_rw [dite_eq_right he]; exact continuous_const
    let F_K : (Fin K → H) → ℝ := fun u ↦
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (liftK u)
          (fun ℓ ↦ carrierOnto L (V ℓ)) *
        wilsonBoltzmann4D (matrixPlaq L) β (liftK u) *
        F_H (liftK u)
    have hFK_cont : Continuous F_K :=
      (((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
          (fun ℓ ↦ carrierOnto L (V ℓ))).comp hliftK_cont).mul
        ((continuous_wilsonBoltzmann4D H hH_cont β).comp hliftK_cont)).mul
        (hFH_cont.comp hliftK_cont)
    have hlift_onto : ∀ W : NonTreeLink4D Nc Nf → G,
        (fun e : Link4D Nf ↦ carrierOnto L (extendTreeOne W e)) = liftK (ψ_onto W) := by
      intro W; funext e
      dsimp only [liftK, ψ_onto]
      unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [eqvNT.symm_apply_apply]
      · rw [dite_eq_right he, dite_eq_right he, map_one]
    have hwb_onto : ∀ U' : Link4D Nf → G,
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U' =
          wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U' e)) := fun U' ↦ by
      unfold wilsonBoltzmann4D wilsonAction4D
      congr 1; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      unfold plaquetteHolonomy4D
      have hhom : carrierOnto L
          (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹) =
          carrierOnto L (U' (p.1, p.2.1.1)) *
            carrierOnto L (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
            (carrierOnto L (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
            (carrierOnto L (U' (p.1, p.2.1.2)))⁻¹ := by
        simp [map_mul, map_inv]
      rw [← hhom]; rfl
    have hΦ_eq_FK : ∀ W : NonTreeLink4D Nc Nf → G,
        S_nt.indicator (fun W' ↦ Φ (extendTreeOne W')) W =
          S_K.indicator F_K (ψ_onto W) := by
      intro W
      have hval : Φ (extendTreeOne W) = F_K (ψ_onto W) := by
        dsimp only [Φ, F_K]
        rw [stapledBlockKer_carrierOnto_eq L a (extendTreeOne W) V,
          hwb_onto (extendTreeOne W), hlift_onto W]
      by_cases hm : ψ_onto W ∈ S_K
      · have hm' : W ∈ S_nt := hm
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hval]
      · have hm' : W ∉ S_nt := hm
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
    rw [← integral_indicator hSnt_meas]
    simp_rw [hΦ_eq_FK]
    have hsm_K : AEStronglyMeasurable (S_K.indicator F_K)
        (Measure.map ψ_onto (nonTreeHaar4D G Nc Nf)) := by
      rw [hψ_mp.map_eq]
      exact (hFK_cont.measurable.indicator hSK_meas).aestronglyMeasurable
    have hmap_K := integral_map hψ_mp.measurable.aemeasurable hsm_K
    rw [hψ_mp.map_eq] at hmap_K
    rw [← hmap_K, integral_indicator hSK_meas]
    have hbigs2 := (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K U_bgK
      hFK_cont hr_pos hr_lt).2
    rw [hbigs2, cubeIterIntegral_eq_boxIterIntegral]
    congr 1
    have hlift_x : ∀ x : Fin D → ℝ,
        liftK (fun k : Fin K ↦ U_bgK k *
          expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x k))) =
          blockFibreGroupField L Nc Nf V_bg x := by
      intro x; funext e
      dsimp only [liftK, V_bg, U_bgK]
      unfold blockFibreGroupField nonTreeBgToGroupField
        blockFibreEuclField extendTreeOne extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [eqvNT.symm_apply_apply]
      · rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one]
    have hexp_k_c : ∀ k : Fin K,
        Continuous (fun x : Fin (K * m) → ℝ ↦
          U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x k))) :=
      fun k ↦ continuous_const.mul ((continuous_expEucl H hCl).comp (hslice_c k))
    have hjac_prod_c : Continuous (fun x : Fin (K * m) → ℝ ↦
        ∏ k : Fin K,
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
      continuous_finsetProd Finset.univ fun k _ ↦ (continuous_jacEucl H hCl).comp (hslice_c k)
    have hint1_cont : Continuous (fun x : Fin D → ℝ ↦
        F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x k))) *
          ∏ k : Fin K,
            haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
      (hFK_cont.comp (continuous_pi hexp_k_c)).mul hjac_prod_c
    have hint2_cont : Continuous (fun x : Fin D → ℝ ↦
        F_H (blockFibreGroupField L Nc Nf V_bg x) *
          Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x)) :=
      (hFH_cont.comp hgrp_c).mul (Real.continuous_exp.comp (hW_cont V).neg)
    refine hbox_congr_on D hint1_cont hint2_cont fun x hx ↦ ?_
    rw [hexp_negW V x hx]
    dsimp only [F_K]
    rw [hlift_x x]
    ring
  -- Positivity of the box denominator `boxIterIntegral D (-r_sf) r_sf (exp (-W_V))`:
  have hbox_den_pos : ∀ V : Link4D Nc → G,
      0 < boxIterIntegral D (-r_sf) r_sf
        (fun x : Fin D → ℝ ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x)) := by
    intro V
    let gV : (Fin D → ℝ) → ℝ :=
      fun x ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x)
    have hgV_cont : Continuous gV := Real.continuous_exp.comp (hW_cont V).neg
    have hcube_compact : IsCompact { x : Fin D → ℝ | ∀ i, x i ∈ Set.Icc (-r_sf) r_sf } := by
      have heq : { x : Fin D → ℝ | ∀ i, x i ∈ Set.Icc (-r_sf) r_sf } =
          Set.Icc (fun _ : Fin D ↦ -r_sf) (fun _ : Fin D ↦ r_sf) := by
        ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]
      rw [heq]; exact isCompact_Icc
    have hcube_ne : ({ x : Fin D → ℝ | ∀ i, x i ∈ Set.Icc (-r_sf) r_sf }).Nonempty :=
      ⟨fun _ ↦ 0, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hcube_compact.exists_isMinOn hcube_ne hgV_cont.continuousOn
    have hmin_pos : 0 < gV x₀ := Real.exp_pos _
    have hbox_const_pos : ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ},
        Continuous f →
        (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → gV x₀ ≤ f x) →
        gV x₀ * (2 * r_sf) ^ n ≤ boxIterIntegral n (-r_sf) r_sf f := by
      intro n
      induction n with
      | zero =>
          intro f _ hf
          simp only [boxIterIntegral, pow_zero, mul_one]
          exact hf Fin.elim0 fun i ↦ i.elim0
      | succ d ih =>
          intro f hf hle_f
          dsimp only [boxIterIntegral]
          have hle_r : -r_sf ≤ r_sf := by linarith
          have hslice : ∀ t ∈ Set.Icc (-r_sf) r_sf,
              gV x₀ * (2 * r_sf) ^ d ≤
                boxIterIntegral d (-r_sf) r_sf (fun xs ↦ f (Fin.cons t xs)) := by
            intro t ht
            have hc_cons : Continuous
                (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) t xs) := by
              refine continuous_pi fun i ↦ ?_
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · exact continuous_const
              · exact continuous_apply j
            exact ih (hf.comp hc_cons) fun xs hxs ↦ hle_f (Fin.cons t xs) fun i ↦
              Fin.cases ht (fun j ↦ hxs j) i
          have hslice_cont : Continuous (fun t : ℝ ↦
              boxIterIntegral d (-r_sf) r_sf (fun xs ↦ f (Fin.cons t xs))) := by
            refine continuous_boxIterIntegral_param d (-r_sf) r_sf
              (h_j := fun (t : ℝ) (xs : Fin d → ℝ) ↦ f (Fin.cons t xs)) ?_
            refine hf.comp (continuous_pi fun idx ↦ ?_)
            refine Fin.cases ?_ (fun j ↦ ?_) idx
            · exact continuous_fst
            · exact (continuous_apply j).comp continuous_snd
          have hint_mono := intervalIntegral.integral_mono_on hle_r
            (intervalIntegrable_const (μ := volume))
            (hslice_cont.intervalIntegrable (μ := volume) (-r_sf) r_sf)
            hslice
          rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
          have hlen : (r_sf - -r_sf) * (gV x₀ * (2 * r_sf) ^ d) =
              gV x₀ * (2 * r_sf) ^ (d + 1) := by ring
          rwa [hlen] at hint_mono
    have h2r_pos : 0 < (2 * r_sf) ^ D := pow_pos (by linarith) D
    exact lt_of_lt_of_le (mul_pos hmin_pos h2r_pos)
      (hbox_const_pos D hgV_cont fun x hx ↦ hmin hx)
  -- Assemble all four claims of `SBCL2b`:
  have hP_bounds : ∀ V : Link4D Nc → G,
      0 < condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ≤ 1 := by
    intro V
    obtain ⟨_, hcb_pos, _⟩ :=
      coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc) hs_cont a β
    have hnum1 := hnum_eval V (F_H := fun _ ↦ (1 : ℝ)) continuous_const
      (fun _ _ _ ↦ rfl)
    simp only [one_mul] at hnum1
    have hnum_pos : 0 < ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (G_chart.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf) := by
      rw [hnum1]
      exact mul_pos (pow_pos (haarChartConst_pos H hCl) K) (hbox_den_pos V)
    have hnum_le : (∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (G_chart.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf)) ≤
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
          L.carrier.wilsonPlaq β V := by
      unfold coarseBoltzmann4D
      have hdom_cont : Continuous (fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U) :=
        (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_cont a V).mul
          (continuous_wilsonBoltzmann4D G hs_cont β)
      have hdom_int : Integrable (fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U) (linkHaar4D G Nf) :=
        hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hind_int : Integrable (fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (G_chart.indicator (fun _ ↦ (1 : ℝ)) U)) (linkHaar4D G Nf) := by
        have heq : (fun U : Link4D Nf → G ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
              wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
              (G_chart.indicator (fun _ ↦ (1 : ℝ)) U)) =
            G_chart.indicator (fun U ↦
              stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
                wilsonBoltzmann4D L.carrier.wilsonPlaq β U) := by
          funext U
          by_cases hU : U ∈ G_chart
          · simp [Set.indicator_of_mem hU]
          · simp [Set.indicator_of_notMem hU]
        rw [heq]; exact hdom_int.indicator hGchart_meas
      refine integral_mono hind_int hdom_int fun U ↦ ?_
      have hkw_nn : 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U :=
        mul_nonneg (stapledBlockKer_pos G hs_cont a U V).le (Real.exp_pos _).le
      by_cases hU : U ∈ G_chart
      · simp [Set.indicator_of_mem hU]
      · simp [Set.indicator_of_notMem hU, hkw_nn]
    unfold condFluctExpect
    exact ⟨div_pos hnum_pos (hcb_pos V), (div_le_one (hcb_pos V)).mpr hnum_le⟩
  refine ⟨hGchart_meas, hW_cont, hP_bounds, ?_⟩
  intro F_H hFH_cont hFH_inv
  have hcond_eq : ∀ V : Link4D Nc → G,
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V =
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
          boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
            (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x)) := by
    intro V
    have hnumF := hnum_eval V hFH_cont hFH_inv
    have hnum1 := hnum_eval V (F_H := fun _ ↦ (1 : ℝ)) continuous_const
      (fun _ _ _ ↦ rfl)
    simp only [one_mul] at hnum1
    unfold condFluctExpect boxProbExpect
    rw [hnumF, hnum1]
    set cK := (haarChartConst H hCl) ^ K
    set Z_box := boxIterIntegral D (-r_sf) r_sf
      (fun x : Fin D → ℝ ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x))
    set N_box := boxIterIntegral D (-r_sf) r_sf
      (fun x : Fin D → ℝ ↦ F_H (blockFibreGroupField L Nc Nf V_bg x) *
        Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x))
    set CB := coarseBoltzmann4D G
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
      L.carrier.wilsonPlaq β V
    have hZ_ne : Z_box ≠ 0 := (hbox_den_pos V).ne'
    rw [div_mul_div_comm, mul_assoc cK Z_box N_box, mul_comm Z_box N_box,
      ← mul_assoc cK N_box Z_box, mul_div_mul_right _ _ hZ_ne]
  have hF_pull_cont : Continuous (fun U : Link4D Nf → G ↦
      F_H (fun e ↦ carrierOnto L (U e))) :=
    hFH_cont.comp (continuous_pi fun e ↦
      (continuous_carrierOnto L).comp (continuous_apply e))
  have hym_eq : ymExpect4D G L.carrier.wilsonPlaq β Nf
        (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) =
      coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (fun V ↦
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
            boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
              (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) := by
    rw [(ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect G
      (Nf := Nf) (Nc := Nc) hs_cont a β hGchart_meas hF_pull_cont).1]
    unfold coarseGibbsMean4D
    congr 1; congr 1; funext V
    rw [hcond_eq V]
  refine ⟨hcond_eq, hym_eq, ?_⟩
  intro hFH_nn
  have hbox_nn : ∀ V : Link4D Nc → G,
      0 ≤ boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
        (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x)) := by
    intro V
    have hnumF := hnum_eval V hFH_cont hFH_inv
    have hint_nn : 0 ≤ ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (G_chart.indicator (fun U' ↦ F_H (fun e ↦ carrierOnto L (U' e))) U)
          ∂(linkHaar4D G Nf) := by
      refine integral_nonneg fun U ↦ mul_nonneg
        (mul_nonneg (stapledBlockKer_pos G hs_cont a U V).le (Real.exp_pos _).le) ?_
      by_cases hU : U ∈ G_chart
      · simp [Set.indicator_of_mem hU, hFH_nn _]
      · simp [Set.indicator_of_notMem hU]
    rw [hnumF] at hint_nn
    have hcK_pos : 0 < (haarChartConst H hCl) ^ K := pow_pos (haarChartConst_pos H hCl) K
    have hN_nn : 0 ≤ boxIterIntegral D (-r_sf) r_sf
        (fun x : Fin D → ℝ ↦ F_H (blockFibreGroupField L Nc Nf V_bg x) *
          Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x)) :=
      nonneg_of_mul_nonneg_right hint_nn hcK_pos
    exact div_nonneg hN_nn (hbox_den_pos V).le
  -- Joint continuity of `(V, x) ↦ stapledChartNegLogDensity L Nc Nf a β W_bg V x`:
  have hW_joint_cont : Continuous (Function.uncurry fun (V : Link4D Nc → G) (x : Fin D → ℝ) ↦
      stapledChartNegLogDensity L Nc Nf a β W_bg V x) := by
    unfold stapledChartNegLogDensity
    have hw_j : Continuous (fun p : (Link4D Nc → G) × (Fin D → ℝ) ↦
        -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg p.2)) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun p_pl _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p_pl).comp
          (hgrp_c.comp continuous_snd)))).neg
    have hker_j : Continuous (fun p : (Link4D Nc → G) × (Fin D → ℝ) ↦
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg p.2) (fun ℓ ↦ carrierOnto L (p.1 ℓ)))) := by
      have hpair_H : Continuous (fun p : (Link4D Nc → G) × (Fin D → ℝ) ↦
          (blockFibreGroupField L Nc Nf V_bg p.2,
            fun ℓ : Link4D Nc ↦ carrierOnto L (p.1 ℓ))) :=
        Continuous.prodMk (hgrp_c.comp continuous_snd)
          (continuous_pi fun ℓ ↦
            (continuous_carrierOnto L).comp ((continuous_apply ℓ).comp continuous_fst))
      exact ((continuous_stapledBlockKer H (Nf := Nf) (Nc := Nc) hH_cont a).comp
        hpair_H).log (fun _ ↦ (stapledBlockKer_pos H hH_cont a _ _).ne')
    have hjac_j : Continuous (fun p : (Link4D Nc → G) × (Fin D → ℝ) ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice p.2 k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max
          ((continuous_jacEucl H hCl).comp ((hslice_c k).comp continuous_snd))).log
          (fun _ ↦ (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
            (le_max_left _ _)).ne')
    exact (hw_j.sub hker_j).sub hjac_j
  have hN_V_cont : Continuous (fun V : Link4D Nc → G ↦
      boxIterIntegral D (-r_sf) r_sf
        (fun x : Fin D → ℝ ↦ F_H (blockFibreGroupField L Nc Nf V_bg x) *
          Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x))) :=
    continuous_boxIterIntegral_param D (-r_sf) r_sf
      (((hFH_cont.comp hgrp_c).comp continuous_snd).mul
        (Real.continuous_exp.comp hW_joint_cont.neg))
  have hZ_V_cont : Continuous (fun V : Link4D Nc → G ↦
      boxIterIntegral D (-r_sf) r_sf
        (fun x : Fin D → ℝ ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x))) :=
    continuous_boxIterIntegral_param D (-r_sf) r_sf
      (Real.continuous_exp.comp hW_joint_cont.neg)
  have hbox_V_cont : Continuous (fun V : Link4D Nc → G ↦
      boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
        (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) :=
    hN_V_cont.div hZ_V_cont fun V ↦ (hbox_den_pos V).ne'
  have hP_V_cont : Continuous (fun V : Link4D Nc → G ↦
      condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (G_chart.indicator fun _ ↦ (1 : ℝ)) V) := by
    obtain ⟨hcb_cont, hcb_pos, _⟩ :=
      coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc) hs_cont a β
    have hfn : (fun V : Link4D Nc → G ↦
        condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V) =
        fun V ↦ ((haarChartConst H hCl) ^ K *
          boxIterIntegral D (-r_sf) r_sf
            (fun x : Fin D → ℝ ↦
              Real.exp (-stapledChartNegLogDensity L Nc Nf a β W_bg V x))) /
          coarseBoltzmann4D G
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
            L.carrier.wilsonPlaq β V := by
      funext V
      unfold condFluctExpect
      have h1 := hnum_eval V (F_H := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl)
      simp only [one_mul] at h1
      rw [h1]
    rw [hfn]
    exact (continuous_const.mul hZ_V_cont).div hcb_cont fun V ↦ (hcb_pos V).ne'
  obtain ⟨hcb_cont, hcb_pos, hZ_eq⟩ :=
    coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc) hs_cont a β
  rw [hym_eq]
  unfold coarseGibbsMean4D
  rw [hZ_eq]
  have hZf_pos : 0 < wilsonPartition4D G L.carrier.wilsonPlaq β Nf :=
    wilsonPartition4D_pos G hs_cont β Nf
  refine div_le_div_of_nonneg_right ?_ hZf_pos.le
  have hlhs_int : Integrable (fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
          L.carrier.wilsonPlaq β V *
        (condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
          boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
            (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))))
      (linkHaar4D G Nc) :=
    (hcb_cont.mul (hP_V_cont.mul hbox_V_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs_int : Integrable (fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
          L.carrier.wilsonPlaq β V *
        boxProbExpect D (-r_sf) r_sf (stapledChartNegLogDensity L Nc Nf a β W_bg V)
          (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x)))
      (linkHaar4D G Nc) :=
    (hcb_cont.mul hbox_V_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hlhs_int hrhs_int fun V ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hcb_pos V).le
  exact mul_le_of_le_one_left (hbox_nn V) (hP_bounds V).2

/-!
## Section 3 (`SBCL3`): Sharpness-Zero (`a = 0`, Root 819 / Root 827 `CTOB1`) Coincidence Bed
   with Root 841 and Unconditional `β = 0` `ymExpect4D` Dipole MGF
-/

/-- **`SBCL3a` (`stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity`):**
    At sharpness `a = 0` (`stapledBlockKer H (matrixPlaq L) 0 _ _ = 1`, `Real.log 1 = 0`),
    `stapledChartNegLogDensity L Nc Nf 0 β W_bg V` coincides **identically** with Root 841's
    `curvedBlockFibreNegLogDensity L Nc Nf 0 β (nonTreeBgToGroupField L W_bg) (fun _ ↦ 0)` for
    every coarse configuration `V : Link4D Nc → G`. -/
theorem stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G) :
    stapledChartNegLogDensity L Nc Nf 0 β W_bg V =
      curvedBlockFibreNegLogDensity L Nc Nf 0 β (nonTreeBgToGroupField L W_bg) (fun _ ↦ 0) := by
  funext x
  unfold stapledChartNegLogDensity curvedBlockFibreNegLogDensity
  dsimp only [blockFibreLieDim]
  rw [stapledBlockKer_zero (carrierRange L) (matrixPlaq L), Real.log_one]
  ring

/-- **`SBCL3b` (`ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect`):**
    Exact sharpness-zero (`a = 0`, Root 819 / Root 827 `CTOB1` bed) conditional law of
    `ymExpect4D`: at `a = 0`, `condFluctExpect` is independent of `V` and equals `ymExpect4D`, so
    for every `β : ℝ`, every non-tree background `W_bg`, every `0 < r_sf` with
    `√m * r_sf < haarChartRadius H hCl`, and every continuous intra-block-gauge-invariant `F_H`,
    `ymExpect4D` on `nonTreeChartEvent4D L hNf W_bg r_sf` factors **exactly** as
    `ymExpect4D(G_chart.indicator 1) *
      curvedBlockFibreExpect L Nc Nf 0 β r_sf (nonTreeBgToGroupField L W_bg) (fun _ ↦ 0) ...`. -/
theorem ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
    let V_bg := nonTreeBgToGroupField L W_bg
    (0 < ymExpect4D G L.carrier.wilsonPlaq β Nf (G_chart.indicator fun _ ↦ (1 : ℝ)) ∧
      ymExpect4D G L.carrier.wilsonPlaq β Nf (G_chart.indicator fun _ ↦ (1 : ℝ)) ≤ 1) ∧
    (∀ {F_H : (Link4D Nf → carrierRange L) → ℝ},
      Continuous F_H →
      (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_H (fun e ↦ carrierOnto L (U e))) →
      ymExpect4D G L.carrier.wilsonPlaq β Nf
          (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) =
        ymExpect4D G L.carrier.wilsonPlaq β Nf (G_chart.indicator fun _ ↦ (1 : ℝ)) *
          curvedBlockFibreExpect L Nc Nf 0 β r_sf V_bg (fun _ ↦ 0)
            (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) := by
  obtain ⟨_, _, hP_bds, hfact⟩ :=
    condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf 0 β W_bg hr_pos hr_lt
  let V₀ : Link4D Nc → G := fun _ ↦ 1
  have hP0 := hP_bds V₀
  rw [condFluctExpect_zero_eq_ymExpect4D] at hP0
  refine ⟨hP0, fun {F_H} hFH_cont hFH_inv ↦ ?_⟩
  have hc0 := (hfact hFH_cont hFH_inv).1 V₀
  rw [condFluctExpect_zero_eq_ymExpect4D, condFluctExpect_zero_eq_ymExpect4D,
    stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity L Nc Nf β W_bg V₀] at hc0
  exact hc0

/-- Fine-lattice curved plaquette-dipole observable on `Link4D Nf → G` induced by a unitary
    plaquette observable family `φ : Plaquette4D Nf → carrierRange L → ℝ` and weight
    `W_p : Plaquette4D Nf → ℝ`. -/
def latticeCurvedPlaqDipole4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ p : Plaquette4D Nf,
    W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p)

/-- **`SBCL3c` (`ymExpect4D_zero_beta_chartEvent_plaqDipole_subgaussian_mgf`):**
    Unconditional `ymExpect4D` sub-Gaussian plaquette-dipole MGF bound on `nonTreeChartEvent4D` at
    `β = 0` (`kappaBlockFibre L 0 0 = killingRatio L / 48 > 0` from Haar-Jacobian Ricci curvature
    alone): across every compact connected simple Lie group `(G, L)`, every doubled 4D torus
    `Nf = 2 * Nc`, **every** non-tree background `W_bg : NonTreeLink4D Nc Nf → G` (arbitrary, zero
    smallness hypothesis on `W_bg`), every conjugation-invariant `1`-Frobenius-Lipschitz plaquette
    family `φ`, every weight `W_p`, and every `t : ℝ`:
    1. `E_chart` equals the exact conditional `ymExpect4D` mean on `nonTreeChartEvent4D`;
    2. `ymExpect4D G L.carrier.wilsonPlaq 0 Nf
         ((nonTreeChartEvent4D L hNf W_bg r_sf).indicator fun U ↦
           Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_chart))) ≤
         Real.exp ((18432 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) / killingRatio L) * t ^ 2)`. -/
theorem ymExpect4D_zero_beta_chartEvent_plaqDipole_subgaussian_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 44 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {r_sf : ℝ} (W_bg : NonTreeLink4D Nc Nf → G)
        (W_p : Plaquette4D Nf → ℝ)
        (φ : Plaquette4D Nf → carrierRange L → ℝ),
        0 < r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ (p : Plaquette4D Nf) (h u : carrierRange L), φ p (h * u * h⁻¹) = φ p u) →
        (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
        let V_bg := nonTreeBgToGroupField L W_bg
        let E_chart := curvedBlockFibreExpect L Nc Nf 0 0 r_sf V_bg (fun _ ↦ 0)
          (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ)
        E_chart =
          ymExpect4D G L.carrier.wilsonPlaq 0 Nf
              (G_chart.indicator (latticeCurvedPlaqDipole4D L W_p φ)) /
            ymExpect4D G L.carrier.wilsonPlaq 0 Nf (G_chart.indicator fun _ ↦ (1 : ℝ)) ∧
        ∀ t : ℝ,
          ymExpect4D G L.carrier.wilsonPlaq 0 Nf
              (G_chart.indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_chart))) ≤
            Real.exp ((18432 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
              killingRatio L) * t ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (r_jac / 2) (1 / 44)
  have hr_0_pos : 0 < r_0 := lt_min (half_pos hr_jac_pos) (by norm_num)
  have hr_0_lt_chart : r_0 < haarChartRadius H hCl :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hr_jac_pos) hr_jac_le)
  have hr_0_44 : r_0 ≤ 1 / 44 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_lt_chart, hr_0_44, ?_⟩
  intro Nc Nf _ _ hNf r_sf W_bg W_p φ hr_pos hrm_le hφ_conj hφ_lip
  have hr_lt_chart : Real.sqrt (m : ℝ) * r_sf < haarChartRadius H hCl :=
    lt_of_le_of_lt hrm_le hr_0_lt_chart
  have hr_le_jac : Real.sqrt (m : ℝ) * r_sf ≤ r_jac :=
    hrm_le.trans ((min_le_left _ _).trans (half_lt_self hr_jac_pos).le)
  have hr_le_44 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans hr_0_44
  set G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  set V_bg := nonTreeBgToGroupField L W_bg
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set W_f := curvedBlockFibreNegLogDensity L Nc Nf 0 0 V_bg (fun _ ↦ 0)
  set X := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
  set E_chart := curvedBlockFibreExpect L Nc Nf 0 0 r_sf V_bg (fun _ ↦ 0) X
  obtain ⟨⟨hP_pos, hP_le1⟩, hzero_fact⟩ :=
    ymExpect4D_chartEvent_zero_sharpness_eq_curvedBlockFibreExpect L hNf 0 W_bg hr_pos hr_lt_chart
  -- Continuity and full gauge invariance of the `H`-plaquette dipole `F_dip`:
  let F_dip : (Link4D Nf → H) → ℝ := fun U_H ↦
    ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)
  have hφ_cont : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hc : Continuous (fun v : H ↦ frobNorm (v.1.1 - u.1.1)) :=
      continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
    have h0 : Tendsto (fun v : H ↦ frobNorm (v.1.1 - u.1.1)) (𝓝 u) (𝓝 0) := by
      simpa only [sub_self, frobNorm_zero] using hc.tendsto u
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun v ↦ by rw [Real.dist_eq]; exact hφ_lip p v u) h0
  have hF_dip_cont : Continuous F_dip :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((hφ_cont p).comp (continuous_plaquetteHolonomy4D H p))
  have hF_dip_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        F_dip (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          F_dip (fun e ↦ carrierOnto L (U e)) := by
    intro g _ U
    dsimp only [F_dip]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    set gH : Site4D Nf → H := fun y ↦ carrierOnto L (g y)
    set UH : Link4D Nf → H := fun e ↦ carrierOnto L (U e)
    have hplaq_gt : plaquetteHolonomy4D
          (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) p =
        gH p.1 * plaquetteHolonomy4D UH p * (gH p.1)⁻¹ := by
      have hcomm := shiftSite4D_comm p.1 (ne_of_lt p.2.2)
      unfold plaquetteHolonomy4D gaugeTransform4D
      simp only [gH, UH, map_mul, map_inv]
      rw [hcomm]
      group
    rw [hplaq_gt, hφ_conj p (gH p.1) (plaquetteHolonomy4D UH p)]
  -- 1. Exact conditional mean identity:
  have hmean_id : E_chart =
      ymExpect4D G L.carrier.wilsonPlaq 0 Nf
          (G_chart.indicator (latticeCurvedPlaqDipole4D L W_p φ)) /
        ymExpect4D G L.carrier.wilsonPlaq 0 Nf (G_chart.indicator fun _ ↦ (1 : ℝ)) := by
    have hf1 := hzero_fact hF_dip_cont hF_dip_inv
    have hpull_eq : (fun U : Link4D Nf → G ↦ F_dip (fun e ↦ carrierOnto L (U e))) =
        latticeCurvedPlaqDipole4D L W_p φ := rfl
    have hbox_eq : (fun x : Fin D → ℝ ↦ F_dip (blockFibreGroupField L Nc Nf V_bg x)) = X := rfl
    rw [hpull_eq, hbox_eq] at hf1
    rw [hf1, mul_div_cancel_left₀ _ hP_pos.ne']
  -- 2. Midpoint `(killingRatio L / 48)`-strong convexity of `W_f` at `a = 0, β = 0`:
  have hWf_cont : Continuous W_f := by
    have hc := (condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf 0 0 W_bg
      hr_pos hr_lt_chart).2.1 (fun _ ↦ 1)
    rwa [stapledChartNegLogDensity_zero_eq_curvedBlockFibreNegLogDensity] at hc
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2
  have hWf_on_box : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      W_f v = ∑ k : Fin K,
        (-Real.log (haarExpJacobian
          (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))))) := fun {v} hv ↦ by
    dsimp only [W_f]
    unfold curvedBlockFibreNegLogDensity wilsonAction4D
    dsimp only
    rw [Finset.sum_neg_distrib]
    have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
        ∑ k : Fin K, Real.log
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
            1 / 10 := by
          rw [frobNorm_chartToLie]
          exact (hslice_norm hv k).trans (hr_le_44.trans (by norm_num))
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
    rw [hsum_eq]
    ring
  have hWf_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W_f (fun i ↦ (x i + y i) / 2) ≤
        (W_f x + W_f y) / 2 -
          ((killingRatio L / 48) / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro x y hx hy
    let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
    have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
      ⟨by dsimp only [mid]; linarith only [(hx i).1, (hy i).1],
       by dsimp only [mid]; linarith only [(hx i).2, (hy i).2]⟩
    change W_f mid ≤ (W_f x + W_f y) / 2 -
      ((killingRatio L / 48) / 8) * ∑ i : Fin D, (x i - y i) ^ 2
    rw [hWf_on_box hmid_in, hWf_on_box hx, hWf_on_box hy]
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    have hpar : (∑ idx : Fin D, (x idx - y idx) ^ 2) =
        ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      have hpt : ∀ k : Fin K,
          ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 =
            ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 :=
        fun k ↦ EuclideanSpace.real_norm_sq_eq _
      simp_rw [hpt]
      let eqvPair : Fin K × Fin m ≃ Fin (K * m) :=
        { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
            have hk : p.1.1 + 1 ≤ K := p.1.2
            have hj : p.2.1 < m := p.2.2
            have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
            nlinarith⟩
          invFun := fun idx ↦
            (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
             ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
          left_inv := fun ⟨k, j⟩ ↦ by
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
                Nat.div_eq_of_lt j.2, Nat.zero_add]
            · apply Fin.ext; dsimp only
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          right_inv := fun idx ↦ by
            apply Fin.ext; dsimp only
            rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp eqvPair (fun idx : Fin D ↦ (x idx - y idx) ^ 2)).symm
    have h384 : (killingRatio L / 48) / 8 = killingRatio L / 384 := by ring
    rw [h384, hpar]
    have hdiff : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          ∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2 ≤
        -(killingRatio L / 384) *
          ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by
        ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans hr_le_jac)
        ((hslice_norm hy k).trans hr_le_jac)
      linarith only [hjk]
    linarith only [hdiff]
  -- 3. Combine `SBFM2a` Lipschitz bound + `PLHJ2` Maurey MGF + `SBCL3b` factorization:
  obtain ⟨hX_cont, hX_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hr_pos.le hr_le_44
  have hκ_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
  set S_W : ℝ := ∑ p : Plaquette4D Nf, (W_p p) ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL_sq : (Real.sqrt (384 * S_W)) ^ 2 = 384 * S_W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hSW_nn)
  have hlt_r : -r_sf < r_sf := by linarith
  refine ⟨hmean_id, fun t ↦ ?_⟩
  let F_exp : (Link4D Nf → H) → ℝ := fun U_H ↦ Real.exp (t * (F_dip U_H - E_chart))
  have hF_exp_cont : Continuous F_exp :=
    Real.continuous_exp.comp (continuous_const.mul (hF_dip_cont.sub continuous_const))
  have hF_exp_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        F_exp (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          F_exp (fun e ↦ carrierOnto L (U e)) := fun g hgc U ↦ by
    dsimp only [F_exp]; rw [hF_dip_inv g hgc U]
  have hf_exp := hzero_fact hF_exp_cont hF_exp_inv
  have hpull_exp : (fun U : Link4D Nf → G ↦ F_exp (fun e ↦ carrierOnto L (U e))) =
      fun U ↦ Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_chart)) := rfl
  have hbox_exp : (fun x : Fin D → ℝ ↦ F_exp (blockFibreGroupField L Nc Nf V_bg x)) =
      fun x ↦ Real.exp (t * (X x - E_chart)) := rfl
  rw [hpull_exp, hbox_exp] at hf_exp
  rw [hf_exp]
  have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt_r hκ_pos
    (Real.sqrt_nonneg _) hWf_cont hX_cont hWf_sc hX_lip t).2
  rw [hL_sq] at hm
  have hconst_eq : 384 * S_W * t ^ 2 / (killingRatio L / 48) =
      (18432 * S_W / killingRatio L) * t ^ 2 := by ring
  rw [hconst_eq] at hm
  have hbox_nn : 0 ≤ curvedBlockFibreExpect L Nc Nf 0 0 r_sf V_bg (fun _ ↦ 0)
      (fun x ↦ Real.exp (t * (X x - E_chart))) := by
    have hprod_nn : 0 ≤ ymExpect4D G L.carrier.wilsonPlaq 0 Nf
        (G_chart.indicator fun U ↦
          Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_chart))) := by
      unfold ymExpect4D
      refine div_nonneg (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le ?_)
        (wilsonPartition4D_pos G L.carrier.continuous_wilsonPlaq 0 Nf).le
      by_cases hU : U ∈ G_chart
      · simp [Set.indicator_of_mem hU, (Real.exp_pos _).le]
      · simp [Set.indicator_of_notMem hU]
    rw [hf_exp] at hprod_nn
    exact nonneg_of_mul_nonneg_right hprod_nn hP_pos
  exact (mul_le_of_le_one_left hbox_nn hP_le1).trans hm

end

end Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

