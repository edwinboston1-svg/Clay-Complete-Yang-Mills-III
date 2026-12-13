/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
import Aperanton.TouchSplitPocketWeightByRemovalInequality4D
import Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
import Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
import Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
import Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
import Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
import Aperanton.RegionalChartIntegralAtFixedExterior4D
import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

/-!
# Punctured Free-Hole Regional Chart Equipartition, Fading, and Pocket-Removal Closure in 4D

## What this file proves

* Section 1 (ORP1):
  `removal_inequality_twoCellSlice_flatBed`, `restFactor_singleSiteNonOriginGauge_eq`,
  `relTouchFactor`, `restFactor_relPocketRemoval_eq`, `survCellPlaqs`,
  `relTouchFactor_le_of_badCells`, `canonicalCoarseRefField`, `survivingCellBadEvent`,
  `FreeHoleNonTreeIn4D`, `freeHoleBlockFibreDim`, `freeHoleIndexEquiv`,
  `embedFreeHoleToGlobalVec`, and `freeHoleStapledChartNegLogDensity`.
  Establishes Task A2 Step 1's two-cell flat-coarse-field removal bed, proves single-site
  non-origin fine gauge invariance of the remainder factor, proves exact algebraic closure of the
  punctured remainder factor class under further pocket removal, and proves full per-cell Peierls
  gain on the relative touch factor for surviving intra-block and domino bad cells.
* Section 2 (ORP2a):
  `puncturedFreeHole_chart_pairDeficit_mean_le`.
  Proves midpoint strong convexity, fixed-volume coordinate equipartition, and punctured
  concentric-shell fading on the non-touching non-tree chart around a free hole, yielding a
  region-size-free and hole-size-free pair-deficit expectation bound under
  `freeHoleStapledChartNegLogDensity`.

## Domain of the theorems

Section 1's removal bed, gauge invariance, algebraic factorization, and relative Peierls gain hold
for all compact second-countable topological groups with normalized Haar measure and continuous
unitary representations across doubled four-dimensional periodic tori and arbitrary coarse block
regions and decidable link slices. Section 2 holds for every compact connected simple Lie group
across doubled four-dimensional periodic tori and arbitrary coarse block regions and deleted block
sets.
GRADE AT ENTRY (2026-12-09, the desk; root 1001; the text read has the digest
160642052 838724).

WHAT IT BINDS. The objects of the removal of a pocket at a fixed coarse field: the rest
factor restFactor, the touch factor touchFactor and the rest density restDensity of a set of
coarse cells (the modules of the pocket removal inequality and of the touch split), the gauge
move gaugeTransform4D of a fine configuration, the regional chart of one block step (roots
852 and 976), the mean on a chart box boxProbExpect, the pair deficit pairDeficit of the
carrier, the canonical background canonicalCoarseBg of a coarse field, the collar
regCollarBlocks of a region and the ball concentricBlockBall4D of coarse cells.

WHAT IT PROVES.
(1) ORP1 (removal_inequality_twoCellSlice_flatBed, restFactor_singleSiteNonOriginGauge_eq,
    relTouchFactor, restFactor_relPocketRemoval_eq, survCellPlaqs,
    relTouchFactor_le_of_badCells, canonicalCoarseRefField, survivingCellBadEvent): THE
    REMOVAL OF A POCKET FROM A REGION THAT HAS HOLES ALREADY. The bed, on the slice of the
    non-tree links of two cells at the flat coarse field: FROM a gain exp(-m) of the touch
    factor on an event E, a filling bound exp(-(b + w)) on a set N of hole fields and a cost
    c of the mean of w under the rest density, the Haar measure of N times the integral over
    E is at most exp(-m + b + c) times the whole integral. The rest factor does not change
    under a gauge move at one fine site that is not a doubled coarse site. THE FACTORIZATION,
    an identity: restFactor at H_del is exp(beta d n) times relTouchFactor H_del Q times
    restFactor at the union of H_del and Q, n the number of plaquettes that touch Q and not
    H_del. THE GAIN: for H_del and Q disjoint and B inside Q, FROM every cell of B having a
    surviving plaquette of deficit at least delta_f or an undeleted outgoing coarse link at
    least delta_w from the corner path, with 256 delta_f <= delta_w: relTouchFactor is at
    most C_K to the number of active links of Q that are not active for H_del, times
    exp(-#B min(beta delta_f, a (delta_w / 2 - 128 delta_f))), C_K = e (4 d^3 (1 + a))^(2 d^2).
(2) ORP2a (FreeHoleNonTreeIn4D, freeHoleBlockFibreDim, freeHoleIndexEquiv,
    embedFreeHoleToGlobalVec, freeHoleStapledChartNegLogDensity,
    puncturedFreeHole_chart_pairDeficit_mean_le): THE THERMAL MEAN ON THE CHART AROUND A FREE
    HOLE. For 0 < a_ker <= 1 / (10^17 d^2) there are r_sf, r_ext_max, T_c_max > 0 such that
    for every eps_fade > 0 there are n_buf, C_eq, C_bg > 0 with: on every doubled torus, every
    region Lambda and every deleted set H_del of coarse cells, every background equal to the
    canonical background of the coarse field on the links of Lambda that do not touch H_del
    and within 2 r_ext of it on the collar of width 2, every coarse field with plaquette
    deficits at most T_c on the collar of width 1, every beta >= 1: the chart density of the
    free hole is continuous, and for every non-tree link u that does not touch H_del and
    whose ball of radius n_buf + 3 minus H_del lies in Lambda, the mean on the box of radius
    r_sf of the pair deficit at u is at most C_eq (1 + log beta) / beta + C_bg T_c + eps_fade.
    The constants do not read the torus, Lambda, H_del or beta.

HOW IT MEETS THE OTHER ROOTS. It is the first of the three modules into which the other
session split Task A2 of the plan of the seven statements (the weight of the rest by the
induction on the region): the removal bed of the task's Step 1, the closure of the class of
rest factors under a further removal, the gain per bad cell, and the thermal mean of root 976
(Task A1) carried to a region with deleted cells. The two modules after it (the stopping
triple bound; the pocket weight at a fixed coarse field by the induction on the region)
import it; Task A2's EXIT is the statement of the third. The count read from root 961 stays
seven; of the four parts of the rung tool, part (c) has its first half (root 976) and these
pieces of its second.

ITS STRENGTH. No statement takes a named hypothesis. The gain of ORP1 takes the bad cells as
a hypothesis on the configuration; the mean of ORP2a takes the caps on the coarse plaquettes
and on the background. READ AT THE DESK AT ENTRY: the statements read in full are the bed,
the gauge invariance, the factorization, the gain and the mean; the definitions and the
helper lemmas with the suffix orp are read at their names and at the module's own summary.
The mean has instances: the forged control instantiates it on SU(2) at T_c = 0. The module
has 146 private lemmas; its last theorem is compiled under 3,200,000 heartbeats.

THE DOMAIN OF THE THEOREMS. ORP1: every compact second countable group with a continuous
unitary representation, every doubled four-dimensional torus, every set of coarse cells, a
and beta not negative in the gain. ORP2a: every compact connected simple Lie group, every
doubled torus, every region and deleted set, beta >= 1, a_ker in (0, 1 / (10^17 d^2)].

THE CONTROL WORKS: the false claim (on SU(2) at T_c = 0, beta = 2, eps_fade = 1, the mean of
the pair deficit at most 0) is rejected with a type mismatch at the claim, after the
statement with the bound C_eq (1 + log 2) / 2 + 1 is taken from the module's law. The
probe's first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.PuncturedRingChartEquipartitionAndSpanningSoftBumpMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

noncomputable section

lemma orp_ite_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left h

lemma orp_ite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right h

private lemma orp_dite_pos {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = a h := dite_eq_left h

private lemma orp_dite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = b h := dite_eq_right h

/-! ## Section 1 (`ORP1`): Task A2 Step 1 Beds and Algebraic Closure under Pocket Removal -/

/-- **`ORP1` (`removal_inequality_twoCellSlice_flatBed`).**
    Task A2 Step 1 Bed 1: on the two-cell non-tree slice `{z₀, z₁}` at the flat coarse field
    `Vc = fun _ ↦ 1`, splitting out the singleton hole `touchHole hNf {z₀} S_two` of `k = 1`
    pocket `{z₀}` yields the exact `exp (-m + b + c)` removal inequality on product Haar measure. -/
theorem removal_inequality_twoCellSlice_flatBed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (z₀ z₁ : Site4D Nc) (U : Link4D Nf → G) :
    let S_two : Link4D Nf → Prop := fun e ↦
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧
        (fineBlock4D hNf e.1 = z₀ ∨ fineBlock4D hNf e.1 = z₁)
    let P_hole : Subtype S_two → Prop := touchHole hNf ({z₀} : Finset (Site4D Nc)) S_two
    let Vc_flat : Link4D Nc → G := fun _ ↦ 1
    let φ : ({e // P_hole e} → G) × ({e // ¬ P_hole e} → G) → ℝ :=
      fun z ↦ touchFactor G R hNf a β {z₀} Vc_flat (touchPatch hNf {z₀} S_two U z)
    let ψ : ({e // ¬ P_hole e} → G) → ℝ :=
      restDensity G R hNf a β {z₀} S_two Vc_flat U
    ∀ {w : ({e // P_hole e} → G) × ({e // ¬ P_hole e} → G) → ℝ}
      {Bw : ℝ}, Measurable w → (∀ z, |w z| ≤ Bw) →
      ∀ {E : Set (({e // P_hole e} → G) × ({e // ¬ P_hole e} → G))},
      MeasurableSet E → ∀ {m : ℝ}, (∀ z ∈ E, φ z ≤ Real.exp (-m)) →
      ∀ {N : Set ({e // P_hole e} → G)}, MeasurableSet N → ∀ {b : ℝ},
      (∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y)) →
      ∀ {c : ℝ},
      (∀ x ∈ N,
        ∫ y, ψ y * w (x, y) ∂(Measure.pi fun _ : {e // ¬ P_hole e} ↦ probHaar G) ≤
          c * ∫ y, ψ y ∂(Measure.pi fun _ : {e // ¬ P_hole e} ↦ probHaar G)) →
      (Measure.pi fun _ : {e // P_hole e} ↦ probHaar G).real N *
          ∫ u : Subtype S_two → G, E.indicator (fun z ↦ φ z * ψ z.2)
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S_two ↦ G) P_hole u)
            ∂(Measure.pi fun _ : Subtype S_two ↦ probHaar G) ≤
        Real.exp (-m + b + c) *
          ∫ u : Subtype S_two → G,
            φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S_two ↦ G) P_hole u) *
              ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S_two ↦ G) P_hole u).2
            ∂(Measure.pi fun _ : Subtype S_two ↦ probHaar G) := by
  intro S_two P_hole Vc_flat φ ψ w Bw hw_m hw_b E hE m hgain N hN b hfill c hcost
  have hφ_c : Continuous φ :=
    (continuous_touchFactor G R hNf a β {z₀} Vc_flat).comp
      (continuous_touchPatch hNf {z₀} S_two U)
  have hψ_c : Continuous ψ :=
    continuous_restDensity G R hNf a β {z₀} S_two Vc_flat U
  obtain ⟨Bφ, hBφ⟩ := isCompact_range hφ_c |>.bddAbove
  obtain ⟨Bψ, hBψ⟩ := isCompact_range hψ_c |>.bddAbove
  exact removal_inequality_linkSet G S_two P_hole
    hφ_c.measurable hψ_c.measurable hw_m
    (fun z ↦ (touchFactor_pos G R hNf a β {z₀} Vc_flat _).le)
    (fun y ↦ (restDensity_pos G R hNf a β {z₀} S_two Vc_flat U y).le)
    (fun z ↦ hBφ ⟨z, rfl⟩) (fun y ↦ hBψ ⟨y, rfl⟩) hw_b
    hE hgain hN hfill hcost

private lemma condStepHol_gaugeTransform4D_orp {G : Type*} [Group G]
    {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepHol (gaugeTransform4D g U) y ν b =
      g y * condStepHol U y ν b * (g (condStepSite y ν b))⁻¹ := by
  cases b
  · simp [condStepHol, condStepSite]
  · simp [condStepHol, condStepSite, gaugeTransform4D, mul_assoc]

private lemma fwdTransPath_gaugeTransform4D_orp {G : Type*} [Group G]
    {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G)
    (y₀ : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    let y₁ := condStepSite y₀ (σ 0) (η (σ 0))
    let y₂ := condStepSite y₁ (σ 1) (η (σ 1))
    let y₃ := condStepSite y₂ (σ 2) (η (σ 2))
    let y₄ := condStepSite y₃ (σ 3) (η (σ 3))
    fwdTransPath (gaugeTransform4D g U) y₀ η σ =
      g y₀ * fwdTransPath U y₀ η σ * (g y₄)⁻¹ := by
  intro y₁ y₂ y₃ y₄
  unfold fwdTransPath
  dsimp only
  rw [condStepHol_gaugeTransform4D_orp, condStepHol_gaugeTransform4D_orp,
    condStepHol_gaugeTransform4D_orp, condStepHol_gaugeTransform4D_orp]
  dsimp only [y₁, y₂, y₃, y₄]
  group

private lemma longTwoStep_gaugeTransform4D_orp {G : Type*} [Group G]
    {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G)
    (y : Site4D Nf) (μ : Fin 4) :
    longTwoStep (gaugeTransform4D g U) y μ =
      g y * longTwoStep U y μ * (g (shiftSite4D (shiftSite4D y μ) μ))⁻¹ := by
  unfold longTwoStep gaugeTransform4D
  dsimp only
  group

private lemma condStepSite_shift2_comm_orp {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  cases b
  · rfl
  · dsimp only [condStepSite, Bool.cond_true]
    funext α
    by_cases hμ : α = μ <;> by_cases hν : α = ν
    · subst hμ; subst hν; simp [shiftSite4D]
    · subst hμ; simp [shiftSite4D, hν]
    · subst hν; simp [shiftSite4D, hμ]
    · simp [shiftSite4D, hμ, hν]

lemma shift2_dblSite4D_orp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

private lemma condStepSite_four_from_dbl_orp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite (condStepSite (condStepSite
      (condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)))
      (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
      blockSite4D (Nf := Nf) z η := by
  have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · unfold condStepSite shiftSite4D
        rw [Bool.cond_true, Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  simp only [hcs]
  have hsum : (∑ i : Fin 4,
      Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ; simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel

private lemma stapledPathHolonomy_gaugeTransform4D_nonOrigin_orp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (hg : ∀ z : Site4D Nc, g (dblSite4D (Nf := Nf) z) = 1)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (gaugeTransform4D g U) ℓ η σ =
      stapledPathHolonomy U ℓ η σ := by
  let y₀ := dblSite4D (Nf := Nf) ℓ.1
  let y₁ := condStepSite y₀ (σ 0) (η (σ 0))
  let y₂ := condStepSite y₁ (σ 1) (η (σ 1))
  let y₃ := condStepSite y₂ (σ 2) (η (σ 2))
  let y₄ := condStepSite y₃ (σ 3) (η (σ 3))
  let z₀ := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z₁ := condStepSite z₀ (σ 0) (η (σ 0))
  let z₂ := condStepSite z₁ (σ 1) (η (σ 1))
  let z₃ := condStepSite z₂ (σ 2) (η (σ 2))
  let z₄ := condStepSite z₃ (σ 3) (η (σ 3))
  have hz₀_eq : z₀ = shiftSite4D (shiftSite4D y₀ ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_orp hNf ℓ.1 ℓ.2).symm
  have hz₁_eq : z₁ = shiftSite4D (shiftSite4D y₁ ℓ.2) ℓ.2 := by
    dsimp only [z₁, y₁]; rw [hz₀_eq, condStepSite_shift2_comm_orp]
  have hz₂_eq : z₂ = shiftSite4D (shiftSite4D y₂ ℓ.2) ℓ.2 := by
    dsimp only [z₂, y₂]; rw [hz₁_eq, condStepSite_shift2_comm_orp]
  have hz₃_eq : z₃ = shiftSite4D (shiftSite4D y₃ ℓ.2) ℓ.2 := by
    dsimp only [z₃, y₃]; rw [hz₂_eq, condStepSite_shift2_comm_orp]
  have hz₄_eq : z₄ = shiftSite4D (shiftSite4D y₄ ℓ.2) ℓ.2 := by
    dsimp only [z₄, y₄]; rw [hz₃_eq, condStepSite_shift2_comm_orp]
  have hy₄_blk : y₄ = blockSite4D (Nf := Nf) ℓ.1 η :=
    condStepSite_four_from_dbl_orp ℓ.1 η σ
  unfold stapledPathHolonomy
  rw [← hy₄_blk,
    fwdTransPath_gaugeTransform4D_orp g U y₀ η σ,
    fwdTransPath_gaugeTransform4D_orp g U z₀ η σ,
    longTwoStep_gaugeTransform4D_orp g U y₄ ℓ.2]
  dsimp only [y₀, y₁, y₂, y₃, y₄, z₀, z₁, z₂, z₃, z₄] at hz₄_eq ⊢
  rw [← hz₄_eq, hg ℓ.1, hg (shiftSite4D ℓ.1 ℓ.2)]
  group

/-- **`ORP1` (`restFactor_singleSiteNonOriginGauge_eq`).**
    Task A2 Step 1 Bed 2: a single-site fine gauge transformation at any non-origin fine site `w`
    (`∀ z, dblSite4D z ≠ w`, in particular at any internal block site adjacent to a pocket `Λ`)
    leaves `restFactor` identically invariant. -/
theorem restFactor_singleSiteNonOriginGauge_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    {w : Site4D Nf} (hw : ∀ z : Site4D Nc, dblSite4D (Nf := Nf) z ≠ w) (h : G) :
    restFactor G R hNf a β Λ Vc
        (gaugeTransform4D (Function.update (fun _ ↦ (1 : G)) w h) U) =
      restFactor G R hNf a β Λ Vc U := by
  let g : Site4D Nf → G := Function.update (fun _ ↦ (1 : G)) w h
  have hg : ∀ z : Site4D Nc, g (dblSite4D (Nf := Nf) z) = 1 := fun z ↦
    Function.update_of_ne (hw z) h (fun _ : Site4D Nf ↦ (1 : G))
  have hplaq : ∀ p : Plaquette4D Nf,
      charPlaq G R (plaquetteHolonomy4D (gaugeTransform4D g U) p) =
        charPlaq G R (plaquetteHolonomy4D U p) := fun p ↦ by
    have hhol : plaquetteHolonomy4D (gaugeTransform4D g U) p =
        g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by
      unfold plaquetteHolonomy4D gaugeTransform4D
      dsimp only
      have hcomm := shiftSite4D_comm p.1 (ne_of_lt p.2.2)
      rw [hcomm]
      group
    rw [hhol, charPlaq_conj G R]
  have hker : ∀ ℓ : Link4D Nc,
      stapledLinkKer G (charPlaq G R) a (gaugeTransform4D g U) ℓ (Vc ℓ) =
        stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ) := fun ℓ ↦ by
    have hact : ∀ v : G,
        stapledLinkAct (charPlaq G R) a (gaugeTransform4D g U) ℓ v =
          stapledLinkAct (charPlaq G R) a U ℓ v := fun v ↦ by
      simp only [stapledLinkAct_def]
      congr 1
      refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_gaugeTransform4D_nonOrigin_orp hNf g hg U ℓ η σ]
    unfold stapledLinkKer stapledLinkNorm
    simp_rw [hact]
  unfold restFactor
  congr 1
  · exact Finset.prod_congr rfl fun ℓ _ ↦ hker ℓ
  · congr 1; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ hplaq p

/-- Relative touch factor removed from `restFactor H_del` when deleting a further block set `Q`:
    retains strictly the active coarse links and touching plaquettes of `Q` that were not already
    removed by `H_del`. -/
def relTouchFactor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (H_del Q : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
    Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))

/-- **`ORP1` (`restFactor_relPocketRemoval_eq`).**
    Exact algebraic closure of `{restFactor H_del}` under arbitrary further block deletion
    `H_del → H_del ∪ Q`: `restFactor H_del` factors into `exp(β d |touch(Q) \ touch(H_del)|)`
    times `relTouchFactor H_del Q` times `restFactor (H_del ∪ Q)`. -/
theorem restFactor_relPocketRemoval_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (H_del Q : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    restFactor G R hNf a β H_del Vc U =
      Real.exp (β * (d : ℝ) *
          ((plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del).card : ℝ)) *
        relTouchFactor G R hNf a β H_del Q Vc U *
        restFactor G R hNf a β (H_del ∪ Q) Vc U := by
  classical
  have hact_un : regActiveCoarseLinks Nc (H_del ∪ Q) =
      regActiveCoarseLinks Nc H_del ∪ regActiveCoarseLinks Nc Q := by
    ext ℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  have hplaq_un : plaqTouchesRegion hNf (H_del ∪ Q) =
      plaqTouchesRegion hNf H_del ∪ plaqTouchesRegion hNf Q := by
    ext p
    simp only [plaqTouchesRegion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  have hact_part : (regActiveCoarseLinks Nc H_del)ᶜ =
      (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del) ∪
        (regActiveCoarseLinks Nc (H_del ∪ Q))ᶜ := by
    ext ℓ
    rw [hact_un, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_union]
    tauto
  have hact_disj : Disjoint (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del)
      (regActiveCoarseLinks Nc (H_del ∪ Q))ᶜ := by
    refine Finset.disjoint_left.mpr fun ℓ hQ hc ↦ ?_
    rw [hact_un, Finset.mem_compl, Finset.mem_union] at hc
    exact hc (Or.inr (Finset.mem_sdiff.mp hQ).1)
  have hplaq_part : (plaqTouchesRegion hNf H_del)ᶜ =
      (plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del) ∪
        (plaqTouchesRegion hNf (H_del ∪ Q))ᶜ := by
    ext p
    rw [hplaq_un, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_union]
    tauto
  have hplaq_disj : Disjoint (plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del)
      (plaqTouchesRegion hNf (H_del ∪ Q))ᶜ := by
    refine Finset.disjoint_left.mpr fun p hQ hc ↦ ?_
    rw [hplaq_un, Finset.mem_compl, Finset.mem_union] at hc
    exact hc (Or.inr (Finset.mem_sdiff.mp hQ).1)
  unfold restFactor relTouchFactor
  rw [hact_part, Finset.prod_union hact_disj, hplaq_part, Finset.sum_union hplaq_disj]
  set S_rel := plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del
  set S_rem := (plaqTouchesRegion hNf (H_del ∪ Q))ᶜ
  set K_rel := ∏ ℓ ∈ regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del,
    stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)
  set K_rem := ∏ ℓ ∈ (regActiveCoarseLinks Nc (H_del ∪ Q))ᶜ,
    stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)
  have hdef : β * (d : ℝ) * (S_rel.card : ℝ) +
      (-(β * ∑ p ∈ S_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) +
      β * ∑ p ∈ S_rem, charPlaq G R (plaquetteHolonomy4D U p) =
      β * ((∑ p ∈ S_rel, charPlaq G R (plaquetteHolonomy4D U p)) +
        ∑ p ∈ S_rem, charPlaq G R (plaquetteHolonomy4D U p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  calc (K_rel * K_rem) *
        Real.exp (β * ((∑ p ∈ S_rel, charPlaq G R (plaquetteHolonomy4D U p)) +
          ∑ p ∈ S_rem, charPlaq G R (plaquetteHolonomy4D U p)))
      = (K_rel * K_rem) *
          (Real.exp (β * (d : ℝ) * (S_rel.card : ℝ)) *
            Real.exp (-(β * ∑ p ∈ S_rel,
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) *
            Real.exp (β * ∑ p ∈ S_rem, charPlaq G R (plaquetteHolonomy4D U p))) := by
        rw [← Real.exp_add, ← Real.exp_add, hdef]
    _ = Real.exp (β * (d : ℝ) * (S_rel.card : ℝ)) *
          (K_rel * Real.exp (-(β * ∑ p ∈ S_rel,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))) *
          (K_rem * Real.exp (β * ∑ p ∈ S_rem,
            charPlaq G R (plaquetteHolonomy4D U p))) := by ring

/-- The plaquettes based in block `z` that do not touch `H_del`: disjoint across distinct `z` and
    contained in `(plaqTouchesRegion hNf H_del)ᶜ`. -/
def survCellPlaqs {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (H_del : Finset (Site4D Nc))
    (z : Site4D Nc) : Finset (Plaquette4D Nf) :=
  (cellPlaqFinset (Nf := Nf) z).filter (fun q ↦ q ∉ plaqTouchesRegion hNf H_del)

lemma shiftSite4D_blockSite4D_false_orp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {η : Fin 4 → Bool} {ν : Fin 4} (hν : η ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z η) ν =
      blockSite4D (Nf := Nf) z (Function.update η ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hν, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

lemma shiftSite4D_blockSite4D_true_orp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {η : Fin 4 → Bool} {ν : Fin 4} (hν : η ν = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z η) ν =
      blockSite4D (Nf := Nf) (shiftSite4D z ν) (Function.update η ν false) := by
  have h1 := shiftSite4D_blockSite4D_false_orp (Nf := Nf) z
    (η := Function.update η ν false) (ν := ν) (Function.update_self ν false η)
  have hupd : Function.update (Function.update η ν false) ν true = η := by
    funext α
    by_cases hα : α = ν
    · subst hα; simp [hν]
    · simp [hα]
  rw [hupd] at h1
  rw [← h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    shift2_dblSite4D_orp hNf z ν]

private lemma intra_plaq_mem_survCellPlaqs_orp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {H_del : Finset (Site4D Nc)}
    {z : Site4D Nc} (hz : z ∉ H_del)
    {η : Fin 4 → Bool} {μ ν : Fin 4} (hlt : μ < ν)
    (hμ : η μ = false) (hν : η ν = false) :
    (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩) ∈ survCellPlaqs hNf H_del z := by
  let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩)
  have hmem_cell : q ∈ cellPlaqFinset (Nf := Nf) z :=
    Finset.mem_image.mpr
      ⟨(η, (⟨(μ, ν), hlt⟩ : {pq : Fin 4 × Fin 4 // pq.1 < pq.2})), Finset.mem_univ _, rfl⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have h0 : fineBlock4D hNf q.1 = z := fineBlock4D_blockSite4D hNf z η
  have h1 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.1) = z := by
    dsimp only [q]; rw [shiftSite4D_blockSite4D_false_orp z hμ, fineBlock4D_blockSite4D]
  have h2 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.2) = z := by
    dsimp only [q]; rw [shiftSite4D_blockSite4D_false_orp z hν, fineBlock4D_blockSite4D]
  have h3 : fineBlock4D hNf (shiftSite4D (shiftSite4D q.1 q.2.1.1) q.2.1.2) = z := by
    dsimp only [q]
    rw [shiftSite4D_blockSite4D_false_orp z hμ,
      shiftSite4D_blockSite4D_false_orp z (by simp [hne.symm, hν]),
      fineBlock4D_blockSite4D]
  have hcompl := intraBlockPlaqs_disjoint_plaqTouchesRegion hNf H_del hz h0 h1 h2 h3
  unfold survCellPlaqs
  exact Finset.mem_filter.mpr ⟨hmem_cell, Finset.mem_compl.mp hcompl⟩

private lemma domino_plaq_mem_survCellPlaqs_orp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {H_del : Finset (Site4D Nc)}
    {z : Site4D Nc} {μ ν : Fin 4} (hz : z ∉ H_del) (hz_sh : shiftSite4D z μ ∉ H_del)
    {η : Fin 4 → Bool} (hμ : η μ = true) (hν : η ν = false) (hne : μ ≠ ν) :
    (if h : μ < ν then (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), h⟩)
      else (blockSite4D (Nf := Nf) z η, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)) ∈
      survCellPlaqs hNf H_del z := by
  have hdom := (dominoPlaqs_and_coarseLink_disjoint_of_both_outside hNf H_del (z, μ) hz hz_sh).2
  by_cases hlt : μ < ν
  · rw [orp_dite_pos hlt]
    let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩)
    have hmem_cell : q ∈ cellPlaqFinset (Nf := Nf) z :=
      Finset.mem_image.mpr
        ⟨(η, (⟨(μ, ν), hlt⟩ : {pq : Fin 4 × Fin 4 // pq.1 < pq.2})), Finset.mem_univ _, rfl⟩
    have c0 : fineBlock4D hNf q.1 = z ∨ fineBlock4D hNf q.1 = shiftSite4D z μ :=
      Or.inl (fineBlock4D_blockSite4D hNf z η)
    have c1 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.1) = z ∨
        fineBlock4D hNf (shiftSite4D q.1 q.2.1.1) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_true_orp hNf z hμ, fineBlock4D_blockSite4D]
      exact Or.inr rfl
    have c2 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.2) = z ∨
        fineBlock4D hNf (shiftSite4D q.1 q.2.1.2) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_false_orp z hν, fineBlock4D_blockSite4D]
      exact Or.inl rfl
    have c3 : fineBlock4D hNf (shiftSite4D (shiftSite4D q.1 q.2.1.1) q.2.1.2) = z ∨
        fineBlock4D hNf (shiftSite4D (shiftSite4D q.1 q.2.1.1) q.2.1.2) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_true_orp hNf z hμ,
        shiftSite4D_blockSite4D_false_orp (shiftSite4D z μ) (by simp [hne.symm, hν]),
        fineBlock4D_blockSite4D]
      exact Or.inr rfl
    unfold survCellPlaqs
    exact Finset.mem_filter.mpr ⟨hmem_cell, Finset.mem_compl.mp (hdom q c0 c1 c2 c3)⟩
  · rw [orp_dite_neg hlt]
    have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η, ⟨(ν, μ), hgt⟩)
    have hmem_cell : q ∈ cellPlaqFinset (Nf := Nf) z :=
      Finset.mem_image.mpr
        ⟨(η, (⟨(ν, μ), hgt⟩ : {pq : Fin 4 × Fin 4 // pq.1 < pq.2})), Finset.mem_univ _, rfl⟩
    have c0 : fineBlock4D hNf q.1 = z ∨ fineBlock4D hNf q.1 = shiftSite4D z μ :=
      Or.inl (fineBlock4D_blockSite4D hNf z η)
    have c1 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.1) = z ∨
        fineBlock4D hNf (shiftSite4D q.1 q.2.1.1) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_false_orp z hν, fineBlock4D_blockSite4D]
      exact Or.inl rfl
    have c2 : fineBlock4D hNf (shiftSite4D q.1 q.2.1.2) = z ∨
        fineBlock4D hNf (shiftSite4D q.1 q.2.1.2) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_true_orp hNf z hμ, fineBlock4D_blockSite4D]
      exact Or.inr rfl
    have c3 : fineBlock4D hNf (shiftSite4D (shiftSite4D q.1 q.2.1.1) q.2.1.2) = z ∨
        fineBlock4D hNf (shiftSite4D (shiftSite4D q.1 q.2.1.1) q.2.1.2) = shiftSite4D z μ := by
      dsimp only [q]
      rw [shiftSite4D_blockSite4D_false_orp z hν,
        shiftSite4D_blockSite4D_true_orp hNf z (by simp [hne, hμ]),
        fineBlock4D_blockSite4D]
      exact Or.inr rfl
    unfold survCellPlaqs
    exact Finset.mem_filter.mpr ⟨hmem_cell, Finset.mem_compl.mp (hdom q c0 c1 c2 c3)⟩

private lemma orientedPlaq_surv_deficit_le_orp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {H_del : Finset (Site4D Nc)}
    {z : Site4D Nc} (hz : z ∉ H_del)
    {U : Link4D Nf → G} {δ_f : ℝ}
    (hsurv : ∀ q ∈ survCellPlaqs hNf H_del z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {μ ν : Fin 4} (hne : μ ≠ ν) {η : Fin 4 → Bool}
    (hν : η ν = false) (hμ_ok : η μ = true → shiftSite4D z μ ∉ H_del) :
    (d : ℝ) - charPlaq G R (orientedPlaqHol4D U (blockSite4D (Nf := Nf) z η) μ ν) ≤ δ_f := by
  by_cases hlt : μ < ν
  · have hmem : (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩) ∈ survCellPlaqs hNf H_del z := by
      cases hμb : η μ
      · exact intra_plaq_mem_survCellPlaqs_orp hNf hz hlt hμb hν
      · have hm := domino_plaq_mem_survCellPlaqs_orp hNf hz (hμ_ok hμb) hμb hν hne
        rwa [orp_dite_pos hlt] at hm
    have hor : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z η) μ ν =
        plaquetteHolonomy4D U (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩) := rfl
    rw [hor]
    exact hsurv _ hmem
  · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hmem : (blockSite4D (Nf := Nf) z η, ⟨(ν, μ), hgt⟩) ∈ survCellPlaqs hNf H_del z := by
      cases hμb : η μ
      · exact intra_plaq_mem_survCellPlaqs_orp hNf hz hgt hν hμb
      · have hm := domino_plaq_mem_survCellPlaqs_orp hNf hz (hμ_ok hμb) hμb hν hne
        rwa [orp_dite_neg hlt] at hm
    have hor : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z η) μ ν =
        (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) z η, ⟨(ν, μ), hgt⟩))⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D
      dsimp only
      group
    rw [hor, charPlaq_inv G R]
    exact hsurv _ hmem

private lemma condStepSite_blockSite4D_false_orp {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} {b : Bool}
    (hν : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ζ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    have hupd : Function.update ζ ν (ζ ν) = ζ := Function.update_eq_self ν ζ
    rw [hupd]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_orp z (hν rfl)

private lemma stapledPathHolonomy_surv_corner_deficit_le_orp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {H_del : Finset (Site4D Nc)}
    {ℓ : Link4D Nc} (hz : ℓ.1 ∉ H_del) (hz_sh : shiftSite4D ℓ.1 ℓ.2 ∉ H_del)
    {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (hsurv : ∀ q ∈ survCellPlaqs hNf H_del ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    (d : ℝ) - charPlaq G R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
      64 * δ_f := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hstep_lasso : ∀ (ζ : Fin 4 → Bool) (_hζμ : ζ ℓ.2 = false)
      (P Q : G) (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) → (b = true → ζ ν = false) →
      let y := blockSite4D (Nf := Nf) ℓ.1 ζ
      let z := shiftSite4D (shiftSite4D y ℓ.2) ℓ.2
      let Γ_a := P * longTwoStep U y ℓ.2 * Q⁻¹
      let Γ_b := (P * condStepHol U y ν b) * longTwoStep U (condStepSite y ν b) ℓ.2 *
        (Q * condStepHol U z ν b)⁻¹
      (d : ℝ) - charPlaq G R (Γ_b⁻¹ * Γ_a) ≤ 4 * δ_f := by
    intro ζ hζμ P Q ν b hb_ne hb_ζ y z Γ_a Γ_b
    let W_A := longTwoStep U y ℓ.2
    let W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) ℓ.2 *
      (condStepHol U z ν b)⁻¹
    have hconj : Γ_b⁻¹ * Γ_a = Q * (W_B⁻¹ * W_A) * Q⁻¹ := by
      dsimp only [Γ_a, Γ_b, W_A, W_B]; group
    have hconj_pl : charPlaq G R (Γ_b⁻¹ * Γ_a) = charPlaq G R (W_B⁻¹ * W_A) := by
      rw [hconj, charPlaq_conj G R]
    rw [hconj_pl]
    have hlasso := lasso_two_step_wire_ratio_eq U y (μ := ℓ.2) (ν := ν) b hb_ne
    dsimp only at hlasso; rw [hlasso]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, charPlaq_one_dim, sub_self]
      linarith
    · simp only [↓reduceIte]
      have hne : ℓ.2 ≠ ν := (hb_ne hb).symm
      have hζν : ζ ν = false := hb_ζ hb
      have hm := pairDeficit_mul_mul_le R 1 1
        ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
          orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
          U (shiftSite4D y ℓ.2, ℓ.2))
        (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A)
      simp only [pairDeficit_one_left, one_mul] at hm
      have hc1 : charPlaq G R ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
            orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
            U (shiftSite4D y ℓ.2, ℓ.2)) =
          charPlaq G R (orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν) := by
        have he : (U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
            orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
            U (shiftSite4D y ℓ.2, ℓ.2) =
          (U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
            orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
            ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹)⁻¹ := by group
        rw [he, charPlaq_conj G R]
      have hc2 : charPlaq G R (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A) =
          charPlaq G R (orientedPlaqHol4D U y ℓ.2 ν) := by
        have he : W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A =
            W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * (W_A⁻¹)⁻¹ := by group
        rw [he, charPlaq_conj G R]
      rw [hc1, hc2] at hm
      have hsh_y : shiftSite4D y ℓ.2 =
          blockSite4D (Nf := Nf) ℓ.1 (Function.update ζ ℓ.2 true) :=
        shiftSite4D_blockSite4D_false_orp ℓ.1 hζμ
      have hp1 : (d : ℝ) -
          charPlaq G R (orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν) ≤ δ_f := by
        rw [hsh_y]
        exact orientedPlaq_surv_deficit_le_orp R hNf hz hsurv hne
          (by simp [hne.symm, hζν]) (fun _ ↦ hz_sh)
      have hp2 : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U y ℓ.2 ν) ≤ δ_f :=
        orientedPlaq_surv_deficit_le_orp R hNf hz hsurv hne hζν (fun h ↦ by rw [hζμ] at h; cases h)
      linarith
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    dsimp only [ζ1]
    by_cases h : σ 0 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ0_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    dsimp only [ζ2]
    by_cases h : σ 1 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ1_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ1_μ
  have hζ3_μ : ζ3 ℓ.2 = false := by
    dsimp only [ζ3]
    by_cases h : σ 2 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ2_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ2_μ
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_orp ℓ.1 (fun _ ↦ rfl)
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_orp ℓ.1 h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_orp ℓ.1 h2_ν
  have hy4 : y4 = blockSite4D (Nf := Nf) ℓ.1 η :=
    condStepSite_four_from_dbl_orp ℓ.1 η σ
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_orp hNf ℓ.1 ℓ.2).symm
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 := by
    dsimp only [z1, y1]; rw [hz0, condStepSite_shift2_comm_orp]
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 := by
    dsimp only [z2, y2]; rw [hz1, condStepSite_shift2_comm_orp]
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 := by
    dsimp only [z3, y3]; rw [hz2, condStepSite_shift2_comm_orp]
  let c0 := condStepHol U y0 (σ 0) (η (σ 0))
  let c1 := condStepHol U y1 (σ 1) (η (σ 1))
  let c2 := condStepHol U y2 (σ 2) (η (σ 2))
  let c3 := condStepHol U y3 (σ 3) (η (σ 3))
  let d0 := condStepHol U z0 (σ 0) (η (σ 0))
  let d1 := condStepHol U z1 (σ 1) (η (σ 1))
  let d2 := condStepHol U z2 (σ 2) (η (σ 2))
  let d3 := condStepHol U z3 (σ 3) (η (σ 3))
  let Γ0 := (1 : G) * longTwoStep U y0 ℓ.2 * (1 : G)⁻¹
  let Γ1 := ((1 : G) * c0) * longTwoStep U y1 ℓ.2 * ((1 : G) * d0)⁻¹
  let Γ2 := (((1 : G) * c0) * c1) * longTwoStep U y2 ℓ.2 * (((1 : G) * d0) * d1)⁻¹
  let Γ3 := ((((1 : G) * c0) * c1) * c2) * longTwoStep U y3 ℓ.2 *
    ((((1 : G) * d0) * d1) * d2)⁻¹
  let Γ4 := (((((1 : G) * c0) * c1) * c2) * c3) * longTwoStep U y4 ℓ.2 *
    (((((1 : G) * d0) * d1) * d2) * d3)⁻¹
  have hne_of_true : ∀ i : Fin 4, η (σ i) = true → σ i ≠ ℓ.2 := fun i hi heq ↦ by
    rw [heq, hημ] at hi; cases hi
  have hs0 : (d : ℝ) - charPlaq G R (Γ1⁻¹ * Γ0) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ0 hζ0_μ 1 1 (σ 0) (η (σ 0)) (hne_of_true 0) (fun _ ↦ rfl)
    dsimp only at h; rw [← hy0, ← hz0] at h; exact h
  have hs1 : (d : ℝ) - charPlaq G R (Γ2⁻¹ * Γ1) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ1 hζ1_μ (1 * c0) (1 * d0) (σ 1) (η (σ 1)) (hne_of_true 1) h1_ν
    dsimp only at h; rw [← hy1, ← hz1] at h; exact h
  have hs2 : (d : ℝ) - charPlaq G R (Γ3⁻¹ * Γ2) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ2 hζ2_μ (1 * c0 * c1) (1 * d0 * d1) (σ 2) (η (σ 2))
      (hne_of_true 2) h2_ν
    dsimp only at h; rw [← hy2, ← hz2] at h; exact h
  have hs3 : (d : ℝ) - charPlaq G R (Γ4⁻¹ * Γ3) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ3 hζ3_μ (1 * c0 * c1 * c2) (1 * d0 * d1 * d2)
      (σ 3) (η (σ 3)) (hne_of_true 3) h3_ν
    dsimp only at h; rw [← hy3, ← hz3] at h; exact h
  have hΓ4_eq : Γ4 = stapledPathHolonomy U ℓ η σ := by
    dsimp only [Γ4, c0, c1, c2, c3, d0, d1, d2, d3]
    rw [hy4]; unfold stapledPathHolonomy fwdTransPath
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]; group
  have htel : (stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U y0 ℓ.2 =
      ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) * ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0)) := by
    rw [← hΓ4_eq]; dsimp only [Γ0]; group
  rw [htel]
  have hm1 := pairDeficit_mul_mul_le R 1 1 ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2))
    ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0))
  have hm2 := pairDeficit_mul_mul_le R 1 1 (Γ4⁻¹ * Γ3) (Γ3⁻¹ * Γ2)
  have hm3 := pairDeficit_mul_mul_le R 1 1 (Γ2⁻¹ * Γ1) (Γ1⁻¹ * Γ0)
  simp only [pairDeficit_one_left, one_mul] at hm1 hm2 hm3
  linarith

/-- **`ORP1` (`relTouchFactor_le_of_badCells`).**
    Full per-cell Peierls gain on `relTouchFactor H_del Q` (`Disjoint H_del Q`, `B ⊆ Q`): whenever
    every `z ∈ B` has either a surviving plaquette in `survCellPlaqs hNf H_del z` of deficit at
    least `δ_f` or an undeleted outgoing coarse link (`shiftSite4D z μ ∉ H_del`) whose value is at
    least `δ_w` (`256 * δ_f ≤ δ_w`) from the corner path, `relTouchFactor H_del Q` is bounded by
    `C_K^|active(Q) \ active(H_del)| * exp(- |B| * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))`. -/
theorem relTouchFactor_le_of_badCells
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (H_del Q B : Finset (Site4D Nc)) (hdisj : Disjoint H_del Q) (hB : B ⊆ Q)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hbad : ∀ z ∈ B,
      (∃ q ∈ survCellPlaqs hNf H_del z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) ∨
      (∃ μ : Fin 4, shiftSite4D z μ ∉ H_del ∧
        δ_w ≤ (d : ℝ) - charPlaq G R
          ((longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ)))) :
    relTouchFactor G R hNf a β H_del Q Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del).card *
        Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) := by
  classical
  set CK : ℝ := Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
  have hCK0 : 0 ≤ CK := by dsimp [CK]; positivity
  set P_rel := plaqTouchesRegion hNf Q \ plaqTouchesRegion hNf H_del
  set A_rel := regActiveCoarseLinks Nc Q \ regActiveCoarseLinks Nc H_del
  let WireCond : Link4D Nc → Prop := fun ℓ ↦
    ℓ.1 ∉ H_del ∧ shiftSite4D ℓ.1 ℓ.2 ∉ H_del ∧
      (∀ q ∈ survCellPlaqs hNf H_del ℓ.1,
        (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f) ∧
      δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * Vc ℓ)
  let v₀ : Link4D Nc → G := fun ℓ ↦
    if WireCond ℓ then longTwoStep U (dblSite4D ℓ.1) ℓ.2 else Vc ℓ
  have hg₀ : 0 ≤ δ_w / 2 - 128 * δ_f := by linarith
  have ht_cond : ∀ ℓ : Link4D Nc, WireCond ℓ →
      δ_w / 2 - 128 * δ_f ≤
        stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ) := fun ℓ hc ↦ by
    have hv : v₀ ℓ = longTwoStep U (dblSite4D ℓ.1) ℓ.2 := orp_ite_pos hc _ _
    have h1 := half_deficit_sub_le_stapledPathDeficit G R U ℓ (Vc ℓ) (v₀ ℓ)
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hsum : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ((d : ℝ) - 64 * δ_f) ≤
        ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          charPlaq G R
            ((stapledPathHolonomy U ℓ η' σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) :=
      Finset.sum_le_sum fun η' hη' ↦ Finset.sum_le_sum fun σ _ ↦ by
        have h := stapledPathHolonomy_surv_corner_deficit_le_orp R hNf hc.1 hc.2.1 hδf hc.2.2.1
          hη' σ
        linarith
    have hR : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ((d : ℝ) - 64 * δ_f) =
        192 * ((d : ℝ) - 64 * δ_f) := by
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
        nsmul_eq_mul]
      push_cast; ring
    rw [hR] at hsum
    have h2 : stapledPathDeficit R U ℓ (longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤ 64 * δ_f := by
      unfold stapledPathDeficit; linarith
    have h3 := hc.2.2.2
    rw [hv] at h1 ⊢
    linarith
  have ht_nn : ∀ ℓ : Link4D Nc,
      0 ≤ stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ) := fun ℓ ↦ by
    by_cases hc : WireCond ℓ
    · exact hg₀.trans (ht_cond ℓ hc)
    · have hv : v₀ ℓ = Vc ℓ := orp_ite_neg hc _ _
      rw [hv, sub_self]
  have hd_nn : ∀ p : Plaquette4D Nf,
      0 ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) := fun p ↦ by
    simpa only [pairDeficit_one_left] using pairDeficit_nonneg R 1 (plaquetteHolonomy4D U p)
  have hP_sub : ∀ z ∈ B, survCellPlaqs hNf H_del z ⊆ P_rel := fun z hz q hq ↦ by
    unfold survCellPlaqs at hq
    obtain ⟨hq_cell, hq_notH⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl ?_⟩, hq_notH⟩
    rw [fineBlock4D_of_mem_cellPlaqFinset hNf hq_cell]
    exact hB hz
  have hdisj_surv : (↑B : Set (Site4D Nc)).PairwiseDisjoint
      (fun z ↦ survCellPlaqs hNf H_del z) := by
    intro z _ z' _ hne
    change Disjoint (survCellPlaqs hNf H_del z) (survCellPlaqs hNf H_del z')
    refine Finset.disjoint_left.mpr fun q hq hq' ↦ hne ?_
    unfold survCellPlaqs at hq hq'
    have h1 := fineBlock4D_of_mem_cellPlaqFinset hNf (Finset.mem_filter.mp hq).1
    have h2 := fineBlock4D_of_mem_cellPlaqFinset hNf (Finset.mem_filter.mp hq').1
    exact h1.symm.trans h2
  let survOut : Site4D Nc → Finset (Link4D Nc) := fun z ↦
    (Finset.univ : Finset (Fin 4)).filter (fun μ ↦ shiftSite4D z μ ∉ H_del) |>.image (z, ·)
  have hA_sub : ∀ z ∈ B, survOut z ⊆ A_rel := fun z hz ℓ hℓ ↦ by
    obtain ⟨μ, hμ_filt, rfl⟩ := Finset.mem_image.mp hℓ
    have hsh_notH : shiftSite4D z μ ∉ H_del := (Finset.mem_filter.mp hμ_filt).2
    have hz_notH : z ∉ H_del := Finset.disjoint_right.mp hdisj (hB hz)
    refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hB hz)⟩, fun hH ↦ ?_⟩
    rcases (Finset.mem_filter.mp hH).2 with h1 | h2
    · exact hz_notH h1
    · exact hsh_notH h2
  have hdisj_out : (↑B : Set (Site4D Nc)).PairwiseDisjoint survOut := by
    intro z _ z' _ hne
    change Disjoint (survOut z) (survOut z')
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ hne ?_
    obtain ⟨μ1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨μ2, _, heq⟩ := Finset.mem_image.mp h2
    exact (Prod.mk.inj heq).1.symm
  have hcell_gain : ∀ z ∈ B,
      min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
        β * ∑ q ∈ survCellPlaqs hNf H_del z,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) +
          a * ∑ ℓ ∈ survOut z,
            (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) := by
    intro z hz
    have hz_notH : z ∉ H_del := Finset.disjoint_right.mp hdisj (hB hz)
    by_cases hpl : ∃ q ∈ survCellPlaqs hNf H_del z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)
    · obtain ⟨q₀, hq₀_mem, hq₀_ge⟩ := hpl
      have hs1 : δ_f ≤ ∑ q ∈ survCellPlaqs hNf H_del z,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :=
        hq₀_ge.trans (Finset.single_le_sum (fun q _ ↦ hd_nn q) hq₀_mem)
      have hs2 : 0 ≤ a * ∑ ℓ ∈ survOut z,
          (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) :=
        mul_nonneg ha (Finset.sum_nonneg fun ℓ _ ↦ ht_nn ℓ)
      have hm_le : min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤ β * δ_f := min_le_left _ _
      linarith [mul_le_mul_of_nonneg_left hs1 hβ]
    · push Not at hpl
      rcases hbad z hz with ⟨q₀, hq₀_mem, hq₀_ge⟩ | ⟨μ₀, hsh_notH, hwire_ge⟩
      · exact absurd hq₀_ge (not_le.mpr (hpl q₀ hq₀_mem))
      · have hwc : WireCond (z, μ₀) :=
          ⟨hz_notH, hsh_notH, fun q hq ↦ (hpl q hq).le, hwire_ge⟩
        have hmem_out : (z, μ₀) ∈ survOut z :=
          Finset.mem_image.mpr ⟨μ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh_notH⟩, rfl⟩
        have hs2 : δ_w / 2 - 128 * δ_f ≤ ∑ ℓ ∈ survOut z,
            (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) :=
          (ht_cond (z, μ₀) hwc).trans (Finset.single_le_sum (fun ℓ _ ↦ ht_nn ℓ) hmem_out)
        have hs1 : 0 ≤ β * ∑ q ∈ survCellPlaqs hNf H_del z,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :=
          mul_nonneg hβ (Finset.sum_nonneg fun q _ ↦ hd_nn q)
        have hm_le : min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
            a * (δ_w / 2 - 128 * δ_f) := min_le_right _ _
        linarith [mul_le_mul_of_nonneg_left hs2 ha]
  have hsum_P : ∑ z ∈ B, ∑ q ∈ survCellPlaqs hNf H_del z,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) ≤
      ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) := by
    rw [← Finset.sum_biUnion hdisj_surv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hP_sub)
      fun p _ _ ↦ hd_nn p
  have hsum_A : ∑ z ∈ B, ∑ ℓ ∈ survOut z,
        (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) ≤
      ∑ ℓ ∈ A_rel, (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) := by
    rw [← Finset.sum_biUnion hdisj_out]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hA_sub)
      fun ℓ _ _ ↦ ht_nn ℓ
  have htot_gain : (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) ≤
      β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
        a * ∑ ℓ ∈ A_rel,
          (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) := by
    have hsum_B := Finset.sum_le_sum hcell_gain
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_B
    linarith [mul_le_mul_of_nonneg_left hsum_P hβ, mul_le_mul_of_nonneg_left hsum_A ha]
  have hker : ∀ ℓ ∈ A_rel,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ) ≤
        CK * Real.exp (-a * (stapledPathDeficit R U ℓ (Vc ℓ) -
          stapledPathDeficit R U ℓ (v₀ ℓ))) := fun ℓ _ ↦ by
    have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U ℓ (Vc ℓ) (v₀ ℓ)
    rwa [abs_of_nonneg ha] at h
  have hprod := Finset.prod_le_prod₀
    (fun ℓ _ ↦ (stapledLinkKer_pos G (continuous_charPlaq G R) a U ℓ (Vc ℓ)).le) hker
  have hexpo : ∑ ℓ ∈ A_rel,
      -a * (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) =
      -(a * ∑ ℓ ∈ A_rel,
        (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, hexpo] at hprod
  unfold relTouchFactor
  calc (∏ ℓ ∈ A_rel, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
        Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))
      ≤ (CK ^ A_rel.card * Real.exp (-(a * ∑ ℓ ∈ A_rel,
          (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ))))) *
        Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = CK ^ A_rel.card *
          Real.exp (-(β * ∑ p ∈ P_rel, ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
            a * ∑ ℓ ∈ A_rel,
              (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ CK ^ A_rel.card *
          Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hCK0 _)


/-! ## Section 2a (`ORP2a`): Canonical Reference, Punctured Chart, & Convexity -/

open Matrix
open scoped Matrix Matrix.Norms.Frobenius
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D

/-- Canonical unit-tree-gauge reference fine field of a coarse field `Vc`: sets every intra-block
    link (`ξ μ = false`, including every tree link) to `1` and every face-exit link (`ξ μ = true`)
    to `Vc (z, μ)`. Satisfies `stapledPathHolonomy = Vc` (`r_align = 0`) everywhere. -/
def canonicalCoarseRefField {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G) : Link4D Nf → G :=
  fun e ↦
    let p := (blockSiteEquiv hNf).symm e.1
    bif p.2 e.2 then Vc (p.1, e.2) else 1

private lemma canonicalCoarseRefField_blockSite4D_orp {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    canonicalCoarseRefField hNf Vc (blockSite4D (Nf := Nf) z ξ, μ) =
      bif ξ μ then Vc (z, μ) else 1 := by
  unfold canonicalCoarseRefField
  dsimp only
  have heq : (blockSiteEquiv hNf) (z, ξ) = blockSite4D (Nf := Nf) z ξ := rfl
  rw [← heq, (blockSiteEquiv hNf).symm_apply_apply (z, ξ)]

lemma canonicalCoarseRefField_tree_eq_one_orp {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G)
    {e : Link4D Nf} (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    canonicalCoarseRefField hNf Vc e = 1 := by
  let p := (blockSiteEquiv hNf).symm e.1
  have hp : blockSite4D (Nf := Nf) p.1 p.2 = e.1 := (blockSiteEquiv hNf).apply_symm_apply e.1
  have he_eq : e = (blockSite4D (Nf := Nf) p.1 p.2, e.2) := Prod.ext hp.symm rfl
  rw [he_eq] at he ⊢
  cases hpar : p.2 e.2
  · rw [canonicalCoarseRefField_blockSite4D_orp, hpar]; rfl
  · exact absurd he (not_mem_treeLinkFinset_of_exit hNf p.1 hpar)

lemma carrierOnto_canonicalCoarseRefField_eq_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G) (e : Link4D Nf) :
    carrierOnto L (canonicalCoarseRefField hNf Vc e) =
      nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc) e := by
  let p := (blockSiteEquiv hNf).symm e.1
  have hp : blockSite4D (Nf := Nf) p.1 p.2 = e.1 := (blockSiteEquiv hNf).apply_symm_apply e.1
  have he_eq : e = (blockSite4D (Nf := Nf) p.1 p.2, e.2) := Prod.ext hp.symm rfl
  rw [he_eq, canonicalCoarseRefField_blockSite4D_orp,
    nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D]
  cases p.2 e.2 <;> simp

lemma canonicalCoarseRefField_stapledPath_and_plaq_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G) :
    (∀ ℓ : Link4D Nc, stapledPathDeficit L.carrier.rep
        (canonicalCoarseRefField hNf Vc) ℓ (Vc ℓ) = 0) ∧
    (∀ p : Plaquette4D Nf,
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p) ≤
        pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2))) ∧
    (∀ (a β T_c : ℝ) (P : Finset (Site4D Nc)),
      0 ≤ β → 0 ≤ T_c →
      (∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 P →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
      touchCost L.carrier.rep hNf a β P Vc (canonicalCoarseRefField hNf Vc) ≤
        (384 * β * T_c) * (P.card : ℝ)) := by
  let U_ref := canonicalCoarseRefField hNf Vc
  have hchar_onto : ∀ g : G, charPlaq G L.carrier.rep g = matrixPlaq L (carrierOnto L g) :=
    fun g ↦ wilsonPlaq_eq_matrixPlaq L g
  have hstap_zero : ∀ ℓ : Link4D Nc,
      stapledPathDeficit L.carrier.rep U_ref ℓ (Vc ℓ) = 0 := fun ℓ ↦ by
    unfold stapledPathDeficit
    have hsum : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G L.carrier.rep ((stapledPathHolonomy U_ref ℓ η σ)⁻¹ * Vc ℓ)) =
        192 * (L.repDim : ℝ) := by
      have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          charPlaq G L.carrier.rep ((stapledPathHolonomy U_ref ℓ η σ)⁻¹ * Vc ℓ) =
            (L.repDim : ℝ) := fun η hη σ ↦ by
        rw [hchar_onto]
        have hhom : carrierOnto L ((stapledPathHolonomy U_ref ℓ η σ)⁻¹ * Vc ℓ) =
            (stapledPathHolonomy (nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ) := by
          have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
              carrierOnto L (condStepHol U_ref y ν b) =
                condStepHol (nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) y ν b :=
            fun y ν b ↦ by
              cases b
              · simp [condStepHol]
              · simp [condStepHol, U_ref, carrierOnto_canonicalCoarseRefField_eq_orp]
          have hfwd : ∀ (y₀ : Site4D Nf) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
              carrierOnto L (fwdTransPath U_ref y₀ η' σ') =
                fwdTransPath (nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) y₀ η' σ' :=
            fun y₀ η' σ' ↦ by
              unfold fwdTransPath
              simp only [map_mul, hcond]
          have hlong : ∀ (y : Site4D Nf) (μ : Fin 4),
              carrierOnto L (longTwoStep U_ref y μ) =
                longTwoStep (nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) y μ :=
            fun y μ ↦ by
              unfold longTwoStep
              simp only [map_mul, U_ref, carrierOnto_canonicalCoarseRefField_eq_orp]
          unfold stapledPathHolonomy
          simp only [map_mul, map_inv, hfwd, hlong]
        rw [hhom, (canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1,
          inv_mul_cancel]
        change (Matrix.trace (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)).re = (L.repDim : ℝ)
        rw [Matrix.trace_one, Fintype.card_fin]
        exact Complex.natCast_re L.repDim
      have hc24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpt η hη σ]
      simp only [Finset.sum_const, Finset.card_univ, hc24, card_faceOffsets4D ℓ.2, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]; ring
  have hplaq_le : ∀ p : Plaquette4D Nf,
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_ref p) ≤
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) :=
    fun p ↦ by
      have hhol : carrierOnto L (plaquetteHolonomy4D U_ref p) =
          plaquetteHolonomy4D (nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) p := by
        unfold plaquetteHolonomy4D
        simp only [map_mul, map_inv, U_ref, carrierOnto_canonicalCoarseRefField_eq_orp]
      rw [pairDeficit_one_left, pairDeficit_one_left, hchar_onto, hchar_onto, hhol,
        canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf Vc p]
      split_ifs with hc
      · exact le_rfl
      · change (L.repDim : ℝ) - (Matrix.trace (1 : Matrix (Fin L.repDim) _ ℂ)).re ≤ _
        rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, sub_self,
          ← hchar_onto, ← pairDeficit_one_left]
        exact pairDeficit_nonneg L.carrier.rep 1 _
  refine ⟨hstap_zero, hplaq_le, fun a β T_c P hβ hTc hVc ↦ ?_⟩
  have hcol_sub : ∀ p ∈ plaqTouchesRegion hNf P,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 P := fun p hp ↦ by
    have hstep1 : ∀ (y : Site4D Nf) (μ : Fin 4),
        siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y μ)) ≤ 1 := fun y μ ↦ by
      let q := (blockSiteEquiv hNf).symm y
      have hy : y = blockSite4D (Nf := Nf) q.1 q.2 := ((blockSiteEquiv hNf).apply_symm_apply y).symm
      rw [hy, fineBlock4D_blockSite4D]
      cases hq : q.2 μ
      · rw [shiftSite4D_blockSite4D_false_orp q.1 hq, fineBlock4D_blockSite4D, siteInfDist_self]
        omega
      · rw [shiftSite4D_blockSite4D_true_orp hNf q.1 hq, fineBlock4D_blockSite4D]
        exact siteInfDist_shiftSite4D_le_one q.1 μ
    rcases (Finset.mem_filter.mp hp).2 with h0 | h1 | h2 | h3
    · exact subset_regCollarBlocks 1 P h0
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf (shiftSite4D p.1 p.2.1.1),
        h1, hstep1 p.1 p.2.1.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf (shiftSite4D p.1 p.2.1.2),
        h2, hstep1 p.1 p.2.1.2⟩
    · let c3 := shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2
      have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
      have hd1 : siteInfDist p.1 c3 ≤ 1 := by
        unfold siteInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ2 : ρ = p.2.1.2
        · rw [hρ2]
          have hc3_eq : c3 p.2.1.2 = shiftSite4D p.1 p.2.1.2 p.2.1.2 := by
            dsimp only [c3]; simp [shiftSite4D, hne.symm]
          rw [hc3_eq]
          exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (p.1 α)
            (shiftSite4D p.1 p.2.1.2 α)) (Finset.mem_univ p.2.1.2)).trans
            (siteInfDist_shiftSite4D_le_one p.1 p.2.1.2)
        · have hc3_1 : c3 ρ = shiftSite4D p.1 p.2.1.1 ρ := by
            dsimp only [c3]; simp [shiftSite4D, hρ2]
          rw [hc3_1]
          by_cases hρ1 : ρ = p.2.1.1
          · rw [hρ1]
            exact (Finset.le_sup (f := fun α ↦ torusCoordDist (Nf α) (p.1 α)
              (shiftSite4D p.1 p.2.1.1 α)) (Finset.mem_univ p.2.1.1)).trans
              (siteInfDist_shiftSite4D_le_one p.1 p.2.1.1)
          · simp [shiftSite4D, hρ1, torusCoordDist]
      have hd_blk : siteInfDist (fineBlock4D hNf p.1) (fineBlock4D hNf c3) ≤ 1 := by
        have h2 := siteInfDist_fineBlock4D_le_half_add_one hNf p.1 c3
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf c3, h3, hd_blk⟩
  unfold touchCost
  have hsum_A : (∑ ℓ ∈ regActiveCoarseLinks Nc P, stapledPathDeficit L.carrier.rep U_ref ℓ (Vc ℓ)) =
      0 := Finset.sum_eq_zero fun ℓ _ ↦ hstap_zero ℓ
  rw [hsum_A, mul_zero, add_zero]
  have hsum_P : (∑ p ∈ plaqTouchesRegion hNf P,
      ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_ref p))) ≤
      ((plaqTouchesRegion hNf P).card : ℝ) * T_c := by
    calc (∑ p ∈ plaqTouchesRegion hNf P,
            ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U_ref p)))
        ≤ ∑ _p ∈ plaqTouchesRegion hNf P, T_c := Finset.sum_le_sum fun p hp ↦ by
            rw [← pairDeficit_one_left]
            exact (hplaq_le p).trans (hVc (fineBlock4D hNf p.1, p.2) (hcol_sub p hp))
      _ = ((plaqTouchesRegion hNf P).card : ℝ) * T_c := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_P : ((plaqTouchesRegion hNf P).card : ℝ) ≤ 384 * (P.card : ℝ) := by
    exact_mod_cast card_plaqTouchesRegion_le hNf P
  nlinarith [mul_le_mul_of_nonneg_left hsum_P hβ,
    mul_le_mul_of_nonneg_right hcard_P (mul_nonneg hβ hTc)]

/-- Punctured surviving bad-cell event on `z ∉ H_del`: either a surviving plaquette based in `z`
    has deficit at least `δ_f`, or an undeleted outgoing coarse link `(z, μ)` (`shiftSite4D z μ ∉
    H_del`) has corner 2-step wire deficit at least `δ_w`. -/
def survivingCellBadEvent {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ)
    (H_del : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (z : Site4D Nc) : Prop :=
  (∃ q ∈ survCellPlaqs hNf H_del z,
    δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) ∨
  (∃ μ : Fin 4, shiftSite4D z μ ∉ H_del ∧
    δ_w ≤ (d : ℝ) - charPlaq G R ((longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ)))

lemma survivingCellBadEvent_mono_del_orp {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ)
    {H₁ H₂ : Finset (Site4D Nc)} (hsub : H₁ ⊆ H₂)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) (z : Site4D Nc) :
    survivingCellBadEvent R hNf δ_f δ_w H₂ Vc U z →
      survivingCellBadEvent R hNf δ_f δ_w H₁ Vc U z := by
  rintro (⟨q, hq, hdef⟩ | ⟨μ, hsh, hw⟩)
  · refine Or.inl ⟨q, ?_, hdef⟩
    unfold survCellPlaqs at hq ⊢
    obtain ⟨hc, hnot2⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hc, fun h1 ↦ hnot2 ?_⟩
    obtain ⟨_, hcor⟩ := Finset.mem_filter.mp h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
    rcases hcor with h | h | h | h
    · exact Or.inl (hsub h)
    · exact Or.inr (Or.inl (hsub h))
    · exact Or.inr (Or.inr (Or.inl (hsub h)))
    · exact Or.inr (Or.inr (Or.inr (hsub h)))
  · exact Or.inr ⟨μ, fun h1 ↦ hsh (hsub h1), hw⟩

private lemma plaq_topLink_surv_pairDeficit_le_orp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {H_del : Finset (Site4D Nc)}
    {z : Site4D Nc} (hz : z ∉ H_del) {U : Link4D Nf → G} {δ_f : ℝ}
    (hU_surv : ∀ q ∈ survCellPlaqs hNf H_del z, pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f)
    {μ ν : Fin 4} (hlt : μ < ν) {η : Fin 4 → Bool}
    (hημ : η μ = false) (hην : η ν = false)
    {B_bot B_l B_r : ℝ}
    (hbot : pairDeficit R 1 (U (blockSite4D z η, μ)) ≤ B_bot)
    (hl : pairDeficit R 1 (U (blockSite4D z η, ν)) ≤ B_l)
    (hr : pairDeficit R 1 (U (blockSite4D z (Function.update η μ true), ν)) ≤ B_r) :
    pairDeficit R 1 (U (blockSite4D z (Function.update η ν true), μ)) ≤
      4 * B_l + 4 * δ_f + 4 * B_bot + 4 * B_r := by
  let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η, ⟨(μ, ν), hlt⟩)
  have hq_mem : q ∈ survCellPlaqs hNf H_del z :=
    intra_plaq_mem_survCellPlaqs_orp hNf hz hlt hημ hην
  have hq_def : pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := hU_surv q hq_mem
  have hsh_μ := shiftSite4D_blockSite4D_false_orp (Nf := Nf) z hημ
  have hsh_ν := shiftSite4D_blockSite4D_false_orp (Nf := Nf) z hην
  have hid : U (blockSite4D z (Function.update η ν true), μ) =
      ((U (blockSite4D z η, ν))⁻¹ * (plaquetteHolonomy4D U q)⁻¹) *
        (U (blockSite4D z η, μ) * U (blockSite4D z (Function.update η μ true), ν)) := by
    dsimp only [q]; unfold plaquetteHolonomy4D; dsimp only
    rw [hsh_μ, hsh_ν]; group
  rw [hid]
  have h1 : (1 : G) = ((1 : G) * (1 : G)) * ((1 : G) * (1 : G)) := by group
  conv_lhs => rw [h1]
  have hm0 := pairDeficit_mul_mul_le R ((1 : G) * 1) (1 * 1)
    ((U (blockSite4D z η, ν))⁻¹ * (plaquetteHolonomy4D U q)⁻¹)
    (U (blockSite4D z η, μ) * U (blockSite4D z (Function.update η μ true), ν))
  have hm1 := pairDeficit_mul_mul_le R 1 1
    (U (blockSite4D z η, ν))⁻¹ (plaquetteHolonomy4D U q)⁻¹
  have hm2 := pairDeficit_mul_mul_le R 1 1
    (U (blockSite4D z η, μ)) (U (blockSite4D z (Function.update η μ true), ν))
  have hinv_l : pairDeficit R 1 (U (blockSite4D z η, ν))⁻¹ =
      pairDeficit R 1 (U (blockSite4D z η, ν)) := by
    have he : (1 : G) = (1 : G)⁻¹ := by group
    conv_lhs => rw [he]
    exact pairDeficit_inv R 1 _
  have hinv_q : pairDeficit R 1 (plaquetteHolonomy4D U q)⁻¹ =
      pairDeficit R 1 (plaquetteHolonomy4D U q) := by
    have he : (1 : G) = (1 : G)⁻¹ := by group
    conv_lhs => rw [he]
    exact pairDeficit_inv R 1 _
  rw [hinv_l, hinv_q] at hm1
  linarith

private lemma mem_treeLinkFinset_prefix_orp {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (z : Site4D Nc) :
    (dblSite4D (Nf := Nf) z, (0 : Fin 4)) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧
    (∀ b₀ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, false, false, false], (1 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, b₁, false, false], (2 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ b₂ : Bool,
      (blockSite4D (Nf := Nf) z ![b₀, b₁, b₂, false], (3 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) := by
  refine ⟨?_, fun b₀ ↦ ?_, fun b₀ b₁ ↦ ?_, fun b₀ b₁ b₂ ↦ ?_⟩
  · rw [← blockSite4D_zeroParity z]
    refine mem_treeLinkFinset_of_tail_false z fun ρ _ ↦ rfl
  · refine mem_treeLinkFinset_of_tail_false z fun ρ hρ ↦ ?_
    fin_cases ρ <;> first | exact absurd hρ (by decide) | rfl
  · refine mem_treeLinkFinset_of_tail_false z fun ρ hρ ↦ ?_
    fin_cases ρ <;> first | exact absurd hρ (by decide) | rfl
  · refine mem_treeLinkFinset_of_tail_false z fun ρ hρ ↦ ?_
    fin_cases ρ <;> first | exact absurd hρ (by decide) | rfl

private lemma fwdTransPath_id_eq_one_of_unitTree_orp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {U : Link4D Nf → G}
    (htree : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1)
    (w : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath U (dblSite4D (Nf := Nf) w) η 1 = 1 := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := mem_treeLinkFinset_prefix_orp (Nf := Nf) w
  let ζ0 : Fin 4 → Bool := ![false, false, false, false]
  let ζ1 : Fin 4 → Bool := ![η 0, false, false, false]
  let ζ2 : Fin 4 → Bool := ![η 0, η 1, false, false]
  let ζ3 : Fin 4 → Bool := ![η 0, η 1, η 2, false]
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 := by
    have hz : ζ0 = fun _ ↦ false := by funext i; fin_cases i <;> rfl
    rw [hz, blockSite4D_zeroParity]
  have hs0 : condStepSite (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) =
      blockSite4D (Nf := Nf) w ζ1 := by
    rw [condStepSite_blockSite4D_false_orp w (fun _ ↦ rfl)]
    congr 1; funext i; fin_cases i <;> simp [ζ0, ζ1]
  have hs1 : condStepSite (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) =
      blockSite4D (Nf := Nf) w ζ2 := by
    rw [condStepSite_blockSite4D_false_orp w (fun _ ↦ rfl)]
    congr 1; funext i; fin_cases i <;> simp [ζ1, ζ2]
  have hs2 : condStepSite (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) =
      blockSite4D (Nf := Nf) w ζ3 := by
    rw [condStepSite_blockSite4D_false_orp w (fun _ ↦ rfl)]
    congr 1; funext i; fin_cases i <;> simp [ζ2, ζ3]
  have hc0 : condStepHol U (dblSite4D (Nf := Nf) w) 0 (η 0) = 1 := by
    cases η 0 <;> simp [condStepHol, htree _ ht0]
  have hc1 : condStepHol U (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) = 1 := by
    cases η 1 <;> simp [condStepHol, ζ1, htree _ (ht1 (η 0))]
  have hc2 : condStepHol U (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) = 1 := by
    cases η 2 <;> simp [condStepHol, ζ2, htree _ (ht2 (η 0) (η 1))]
  have hc3 : condStepHol U (blockSite4D (Nf := Nf) w ζ3) 3 (η 3) = 1 := by
    cases η 3 <;> simp [condStepHol, ζ3, htree _ (ht3 (η 0) (η 1) (η 2))]
  unfold fwdTransPath
  change condStepHol U (dblSite4D w) 0 (η 0) *
    condStepHol U (condStepSite (dblSite4D w) 0 (η 0)) 1 (η 1) *
    condStepHol U (condStepSite (condStepSite (dblSite4D w) 0 (η 0)) 1 (η 1)) 2 (η 2) *
    condStepHol U
      (condStepSite (condStepSite (condStepSite (dblSite4D w) 0 (η 0)) 1 (η 1)) 2 (η 2))
      3 (η 3) = 1
  rw [hc0]
  conv_lhs => rw [hy0]
  rw [hs0, hc1, hs1, hc2, hs2, hc3]
  group

set_option maxHeartbeats 600000 in
-- Single-block 4-axis comb-tree surviving plaquette and wire deficit reconstruction
lemma survivingCell_unitTree_pairDeficit_le_orp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hδw : 0 ≤ δ_w)
    {H_del : Finset (Site4D Nc)} {Vc : Link4D Nc → G} {U : Link4D Nf → G}
    (htree : ∀ t ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U t = 1)
    {z : Site4D Nc} (hz : z ∉ H_del)
    (hgood : ¬ survivingCellBadEvent R hNf δ_f δ_w H_del Vc U z) :
    ∀ e : Link4D Nf, fineBlock4D hNf e.1 = z → ¬ linkTouchesRegion hNf H_del e →
      pairDeficit R (canonicalCoarseRefField hNf Vc e) (U e) ≤ 5588 * δ_f + 4 * δ_w := by
  have hcell : ∀ q ∈ survCellPlaqs hNf H_del z,
      pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := fun q hq ↦ by
    have hlt : ¬ (δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) :=
      fun hbad ↦ hgood (Or.inl ⟨q, hq, hbad⟩)
    rw [pairDeficit_one_left]
    exact (not_le.mp hlt).le
  have hlts : ∀ μ : Fin 4, shiftSite4D z μ ∉ H_del →
      pairDeficit R (Vc (z, μ)) (longTwoStep U (dblSite4D z) μ) ≤ δ_w := fun μ hsh ↦ by
    have hlt : ¬ (δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ))) :=
      fun hbad ↦ hgood (Or.inr ⟨μ, hsh, hbad⟩)
    rw [pairDeficit_comm]
    exact (not_le.mp hlt).le
  obtain ⟨ht0, ht1, ht2, ht3⟩ := mem_treeLinkFinset_prefix_orp (Nf := Nf) z
  have hself0 : pairDeficit R 1 (1 : G) = 0 := pairDeficit_self R 1
  have hμ3 : ∀ η : Fin 4 → Bool, η 3 = false →
      pairDeficit R 1 (U (blockSite4D z η, 3)) ≤ 0 := fun η h3 ↦ by
    have hη : η = ![η 0, η 1, η 2, false] := by funext i; fin_cases i <;> simp [h3]
    rw [hη, htree _ (ht3 (η 0) (η 1) (η 2)), hself0]
  have hμ2 : ∀ η : Fin 4 → Bool, η 2 = false →
      pairDeficit R 1 (U (blockSite4D z η, 2)) ≤ 4 * δ_f := fun η h2 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![η 0, η 1, false, false] := by funext i; fin_cases i <;> simp [h2, h3]
      rw [hη, htree _ (ht2 (η 0) (η 1)), hself0]; positivity
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![η 0, η 1, false, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h2, h3t]
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 2)) ≤ 0 := by
        dsimp only [η_b]; rw [htree _ (ht2 (η 0) (η 1)), hself0]
      have hp := plaq_topLink_surv_pairDeficit_le_orp R hNf hz hcell (by decide : (2 : Fin 4) < 3)
        (rfl : η_b 2 = false) (rfl : η_b 3 = false)
        hb0 (hμ3 η_b rfl) (hμ3 (Function.update η_b 2 true) rfl)
      linarith
  have hμ1_f3 : ∀ b₀ b₂ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![b₀, false, b₂, false], 1)) ≤ 40 * δ_f := by
    intro b₀ b₂
    cases b₂
    · rw [htree _ (ht1 b₀), hself0]; positivity
    · let η_b : Fin 4 → Bool := ![b₀, false, false, false]
      have hupd : Function.update η_b 2 true = ![b₀, false, true, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 1)) ≤ 0 := by
        dsimp only [η_b]; rw [htree _ (ht1 b₀), hself0]
      have hp := plaq_topLink_surv_pairDeficit_le_orp R hNf hz hcell (by decide : (1 : Fin 4) < 2)
        (rfl : η_b 1 = false) (rfl : η_b 2 = false)
        hb0 (hμ2 η_b rfl) (hμ2 (Function.update η_b 1 true) rfl)
      linarith
  have hμ1 : ∀ η : Fin 4 → Bool, η 1 = false →
      pairDeficit R 1 (U (blockSite4D z η, 1)) ≤ 164 * δ_f := fun η h1 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![η 0, false, η 2, false] := by funext i; fin_cases i <;> simp [h1, h3]
      rw [hη]; exact (hμ1_f3 (η 0) (η 2)).trans (by linarith)
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![η 0, false, η 2, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h1, h3t]
      rw [← hupd]
      have hp := plaq_topLink_surv_pairDeficit_le_orp R hNf hz hcell (by decide : (1 : Fin 4) < 3)
        (rfl : η_b 1 = false) (rfl : η_b 3 = false)
        (hμ1_f3 (η 0) (η 2)) (hμ3 η_b rfl) (hμ3 (Function.update η_b 1 true) rfl)
      linarith
  have hμ0_f23 : ∀ b₁ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![false, b₁, false, false], 0)) ≤ 324 * δ_f := by
    have hzf : (![false, false, false, false] : Fin 4 → Bool) = fun _ ↦ false := by
      funext i; fin_cases i <;> rfl
    intro b₁
    cases b₁
    · rw [hzf, blockSite4D_zeroParity, htree _ ht0, hself0]; positivity
    · let η_b : Fin 4 → Bool := ![false, false, false, false]
      have hupd : Function.update η_b 1 true = ![false, true, false, false] := by
        funext i; fin_cases i <;> rfl
      have hup0 : Function.update η_b 0 true = ![true, false, false, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hb0 : pairDeficit R 1 (U (blockSite4D z η_b, 0)) ≤ 0 := by
        have hz0 : blockSite4D (Nf := Nf) z η_b = dblSite4D z := by
          dsimp only [η_b]; rw [hzf]; exact blockSite4D_zeroParity z
        rw [hz0, htree _ ht0, hself0]
      have hr1 :
          pairDeficit R 1 (U (blockSite4D z (Function.update η_b 0 true), 1)) ≤ 40 * δ_f := by
        rw [hup0]; exact hμ1_f3 true false
      have hp := plaq_topLink_surv_pairDeficit_le_orp R hNf hz hcell (by decide : (0 : Fin 4) < 1)
        (rfl : η_b 0 = false) (rfl : η_b 1 = false)
        hb0 (hμ1_f3 false false) hr1
      linarith
  have hμ0_f3 : ∀ b₁ b₂ : Bool,
      pairDeficit R 1 (U (blockSite4D z ![false, b₁, b₂, false], 0)) ≤ 1332 * δ_f := by
    intro b₁ b₂
    cases b₂
    · exact (hμ0_f23 b₁).trans (by linarith)
    · let η_b : Fin 4 → Bool := ![false, b₁, false, false]
      have hupd : Function.update η_b 2 true = ![false, b₁, true, false] := by
        funext i; fin_cases i <;> rfl
      rw [← hupd]
      have hp := plaq_topLink_surv_pairDeficit_le_orp R hNf hz hcell (by decide : (0 : Fin 4) < 2)
        (rfl : η_b 0 = false) (rfl : η_b 2 = false)
        (hμ0_f23 b₁) (hμ2 η_b rfl) (hμ2 (Function.update η_b 0 true) rfl)
      linarith
  have hμ0 : ∀ η : Fin 4 → Bool, η 0 = false →
      pairDeficit R 1 (U (blockSite4D z η, 0)) ≤ 2666 * δ_f := fun η h0 ↦ by
    by_cases h3 : η 3 = false
    · have hη : η = ![false, η 1, η 2, false] := by funext i; fin_cases i <;> simp [h0, h3]
      rw [hη]; exact (hμ0_f3 (η 1) (η 2)).trans (by linarith)
    · have h3t : η 3 = true := Bool.eq_true_of_not_eq_false h3
      let η_b : Fin 4 → Bool := ![false, η 1, η 2, false]
      have hupd : Function.update η_b 3 true = η := by
        funext i; fin_cases i <;> simp [η_b, h0, h3t]
      rw [← hupd]
      let q : Plaquette4D Nf := (blockSite4D (Nf := Nf) z η_b, ⟨(0, 3), by decide⟩)
      have hq_mem : q ∈ survCellPlaqs hNf H_del z :=
        intra_plaq_mem_survCellPlaqs_orp hNf hz (by decide) (rfl : η_b 0 = false)
          (rfl : η_b 3 = false)
      have hq_def : pairDeficit R 1 (plaquetteHolonomy4D U q) ≤ δ_f := hcell q hq_mem
      have hsh0 := shiftSite4D_blockSite4D_false_orp (Nf := Nf) z (rfl : η_b 0 = false)
      have hsh3 := shiftSite4D_blockSite4D_false_orp (Nf := Nf) z (rfl : η_b 3 = false)
      have hside_l : U (blockSite4D z η_b, 3) = 1 := htree _ (ht3 false (η 1) (η 2))
      have hside_r : U (blockSite4D z (Function.update η_b 0 true), 3) = 1 := by
        have heq : Function.update η_b 0 true = ![true, η 1, η 2, false] := by
          funext i; fin_cases i <;> rfl
        rw [heq]; exact htree _ (ht3 true (η 1) (η 2))
      have hid : U (blockSite4D z (Function.update η_b 3 true), 0) =
          (plaquetteHolonomy4D U q)⁻¹ * U (blockSite4D z η_b, 0) := by
        dsimp only [q]; unfold plaquetteHolonomy4D; dsimp only
        rw [hsh0, hsh3, hside_l, hside_r]; group
      rw [hid]
      have h1 : (1 : G) = (1 : G) * 1 := by group
      conv_lhs => rw [h1]
      have hm := pairDeficit_mul_mul_le R 1 1 (plaquetteHolonomy4D U q)⁻¹ (U (blockSite4D z η_b, 0))
      have hinv_q : pairDeficit R 1 (plaquetteHolonomy4D U q)⁻¹ =
          pairDeficit R 1 (plaquetteHolonomy4D U q) := by
        have he : (1 : G) = (1 : G)⁻¹ := by group
        conv_lhs => rw [he]
        exact pairDeficit_inv R 1 _
      rw [hinv_q] at hm
      linarith [hμ0_f3 (η 1) (η 2)]
  have hintra : ∀ (η : Fin 4 → Bool) (μ : Fin 4), η μ = false →
      pairDeficit R 1 (U (blockSite4D z η, μ)) ≤ 2666 * δ_f := fun η μ hμ ↦ by
    fin_cases μ
    · exact hμ0 η hμ
    · exact (hμ1 η hμ).trans (by linarith)
    · exact (hμ2 η hμ).trans (by linarith)
    · exact (hμ3 η hμ).trans (by linarith)
  intro e he_z hnot_touch
  let η : Fin 4 → Bool := ((blockSiteEquiv hNf).symm e.1).2
  have he_eq : e = (blockSite4D (Nf := Nf) z η, e.2) := by
    have h1 : blockSite4D ((blockSiteEquiv hNf).symm e.1).1 η = e.1 :=
      (blockSiteEquiv hNf).apply_symm_apply e.1
    have h2 : z = ((blockSiteEquiv hNf).symm e.1).1 := by
      rw [← he_z]; conv_lhs => rw [← h1]
      exact fineBlock4D_blockSite4D hNf _ η
    exact Prod.ext (by rw [h2, h1]) rfl
  rw [he_eq, canonicalCoarseRefField_blockSite4D_orp]
  cases hpar : η e.2
  · simp only [Bool.cond_false]
    exact (hintra η e.2 hpar).trans (by linarith)
  · simp only [Bool.cond_true]
    have hsh_not : shiftSite4D z e.2 ∉ H_del := fun hsh_in ↦ by
      apply hnot_touch
      rw [he_eq]
      refine Or.inr ?_
      dsimp only
      rw [shiftSite4D_blockSite4D_true_orp hNf z hpar, fineBlock4D_blockSite4D]
      exact hsh_in
    let η₀ := Function.update η e.2 false
    have hη₀_mem : η₀ ∈ faceOffsets4D e.2 := by simp [faceOffsets4D, η₀]
    have hη_eq : Function.update η₀ e.2 true = η := by
      funext ρ; by_cases h : ρ = e.2
      · subst h; simp [η₀, hpar]
      · simp [η₀, h]
    have hstap_eq : stapledPathHolonomy U (z, e.2) η₀ 1 =
        U (blockSite4D z η₀, e.2) * U (blockSite4D z η, e.2) := by
      unfold stapledPathHolonomy
      rw [fwdTransPath_id_eq_one_of_unitTree_orp htree z η₀,
        fwdTransPath_id_eq_one_of_unitTree_orp htree (shiftSite4D z e.2) η₀]
      unfold longTwoStep
      rw [shiftSite4D_blockSite4D_false_orp z (by simp [η₀] : η₀ e.2 = false), hη_eq]
      group
    have hcorner : pairDeficit R (stapledPathHolonomy U (z, e.2) η₀ 1)
        (longTwoStep U (dblSite4D z) e.2) ≤ 64 * δ_f :=
      stapledPathHolonomy_surv_corner_deficit_le_orp R hNf hz hsh_not hδf
        (fun q hq ↦ by simpa only [pairDeficit_one_left] using hcell q hq) hη₀_mem 1
    have hstap_vc : pairDeficit R (Vc (z, e.2)) (stapledPathHolonomy U (z, e.2) η₀ 1) ≤
        2 * δ_w + 128 * δ_f := by
      have htri := pairDeficit_triangle R (Vc (z, e.2)) (longTwoStep U (dblSite4D z) e.2)
        (stapledPathHolonomy U (z, e.2) η₀ 1)
      rw [pairDeficit_comm R (longTwoStep U (dblSite4D z) e.2)] at htri
      linarith [hlts e.2 hsh_not]
    have hid_e : U (blockSite4D z η, e.2) =
        (U (blockSite4D z η₀, e.2))⁻¹ * stapledPathHolonomy U (z, e.2) η₀ 1 := by
      rw [hstap_eq]; group
    have hvc_1 : Vc (z, e.2) = (1 : G) * Vc (z, e.2) := (one_mul _).symm
    rw [hid_e]
    conv_lhs => rw [hvc_1]
    have hm := pairDeficit_mul_mul_le R 1 (Vc (z, e.2))
      (U (blockSite4D z η₀, e.2))⁻¹ (stapledPathHolonomy U (z, e.2) η₀ 1)
    have hinv0 : pairDeficit R 1 (U (blockSite4D z η₀, e.2))⁻¹ =
        pairDeficit R 1 (U (blockSite4D z η₀, e.2)) := by
      have he : (1 : G) = (1 : G)⁻¹ := by group
      conv_lhs => rw [he]
      exact pairDeficit_inv R 1 _
    rw [hinv0] at hm
    linarith [hintra η₀ e.2 (by simp [η₀])]

/-- The free non-tree links in a block region `Λ` that do not touch the deleted pocket `H_del`. -/
abbrev FreeHoleNonTreeIn4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc)) : Type :=
  { w : NonTreeLink4D Nc Nf // fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 }

/-- Lie-chart Euclidean dimension of `FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del`. -/
abbrev freeHoleBlockFibreDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc)) : ℕ :=
  Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del) * blockFibreLieDim L

/-- Canonical index equivalence for `FreeHoleNonTreeIn4D`. -/
def freeHoleIndexEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc)) :
    FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ≃
      Fin (Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)) :=
  Fintype.equivFin (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)

/-- Zero-extended embedding from `Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ` into the global
    non-tree chart vector space `Fin (blockFibreDim L Nc Nf) → ℝ`: sets `0` outside `Λ` and `0`
    on every link touching `H_del`. -/
def embedFreeHoleToGlobalVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (x_f : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ := fun idx ↦
  let m := blockFibreLieDim L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  let k : Fin (Fintype.card (NonTreeLink4D Nc Nf)) :=
    ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩
  let j : Fin m := ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩
  let w := (nonTreeIndexEquiv Nc Nf).symm k
  if hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 then
    coordBlockSlice x_f (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩) j
  else 0

lemma coordBlockSlice_embedFreeHole_in_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (x_f : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ)
    (w : NonTreeLink4D Nc Nf)
    (hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1) :
    coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) (nonTreeIndexEquiv Nc Nf w) =
      coordBlockSlice x_f (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩) := by
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  funext j
  let idx : Fin (blockFibreDim L Nc Nf) :=
    ⟨(nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1, by
      have hk : (nonTreeIndexEquiv Nc Nf w).1 + 1 ≤
          Fintype.card (NonTreeLink4D Nc Nf) := (nonTreeIndexEquiv Nc Nf w).2
      have hj : j.1 < blockFibreLieDim L := j.2
      have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
      change (nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1 <
        Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
      nlinarith⟩
  change embedFreeHoleToGlobalVec L hNf Λ H_del x_f idx =
    coordBlockSlice x_f (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩) j
  unfold embedFreeHoleToGlobalVec
  dsimp only
  generalize hk_g :
    (⟨idx.1 / blockFibreLieDim L, _⟩ : Fin (Fintype.card (NonTreeLink4D Nc Nf))) = k_g
  have hk_val : k_g = nonTreeIndexEquiv Nc Nf w := by
    rw [← hk_g]; apply Fin.ext
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, Nat.zero_add]
  subst hk_val
  rw [(nonTreeIndexEquiv Nc Nf).symm_apply_apply w, dite_eq_left hw]
  congr 1; apply Fin.ext; dsimp only [idx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

private lemma coordBlockSlice_embedFreeHole_out_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (x_f : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ)
    (w : NonTreeLink4D Nc Nf)
    (hw : ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)) :
    coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) (nonTreeIndexEquiv Nc Nf w) =
      0 := by
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  funext j
  let idx : Fin (blockFibreDim L Nc Nf) :=
    ⟨(nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1, by
      have hk : (nonTreeIndexEquiv Nc Nf w).1 + 1 ≤
          Fintype.card (NonTreeLink4D Nc Nf) := (nonTreeIndexEquiv Nc Nf w).2
      have hj : j.1 < blockFibreLieDim L := j.2
      have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
      change (nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1 <
        Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
      nlinarith⟩
  change embedFreeHoleToGlobalVec L hNf Λ H_del x_f idx = 0
  unfold embedFreeHoleToGlobalVec
  dsimp only
  generalize hk_g :
    (⟨idx.1 / blockFibreLieDim L, _⟩ : Fin (Fintype.card (NonTreeLink4D Nc Nf))) = k_g
  have hk_val : k_g = nonTreeIndexEquiv Nc Nf w := by
    rw [← hk_g]; apply Fin.ext
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, Nat.zero_add]
  subst hk_val
  rw [(nonTreeIndexEquiv Nc Nf).symm_apply_apply w, dite_eq_right hw]

lemma embedFreeHoleToGlobalVec_laws_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc)) :
    Continuous (embedFreeHoleToGlobalVec L hNf Λ H_del) ∧
    (∀ x y : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
      embedFreeHoleToGlobalVec L hNf Λ H_del (x + y) =
        embedFreeHoleToGlobalVec L hNf Λ H_del x + embedFreeHoleToGlobalVec L hNf Λ H_del y) ∧
    (∀ (c : ℝ) (x : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ),
      embedFreeHoleToGlobalVec L hNf Λ H_del (c • x) =
        c • embedFreeHoleToGlobalVec L hNf Λ H_del x) ∧
    (∀ {r_sf : ℝ}, 0 ≤ r_sf →
      ∀ x : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ i, embedFreeHoleToGlobalVec L hNf Λ H_del x i ∈ Set.Icc (-r_sf) r_sf) ∧
    (∀ v : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
      (∑ i : Fin (blockFibreDim L Nc Nf), (embedFreeHoleToGlobalVec L hNf Λ H_del v i) ^ 2) =
        ∑ i : Fin (freeHoleBlockFibreDim L hNf Λ H_del), (v i) ^ 2) ∧
    (∀ (V_bg : Link4D Nf → carrierRange L)
      (v : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ) (e : Link4D Nf),
      ¬ (fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e) →
      blockFibreLieField L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del v) e = 0 ∧
      blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del v) e = V_bg e) := by
  let m := blockFibreLieDim L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  have hc : Continuous (embedFreeHoleToGlobalVec L hNf Λ H_del) := by
    refine continuous_pi fun idx ↦ ?_
    unfold embedFreeHoleToGlobalVec coordBlockSlice
    dsimp only; split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hadd : ∀ x y : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
      embedFreeHoleToGlobalVec L hNf Λ H_del (x + y) =
        embedFreeHoleToGlobalVec L hNf Λ H_del x +
          embedFreeHoleToGlobalVec L hNf Λ H_del y := fun x y ↦ by
    funext idx
    change embedFreeHoleToGlobalVec L hNf Λ H_del (x + y) idx =
      embedFreeHoleToGlobalVec L hNf Λ H_del x idx + embedFreeHoleToGlobalVec L hNf Λ H_del y idx
    unfold embedFreeHoleToGlobalVec coordBlockSlice
    dsimp only; split_ifs <;> [rfl; simp]
  have hsmul : ∀ (c : ℝ) (x : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ),
      embedFreeHoleToGlobalVec L hNf Λ H_del (c • x) =
        c • embedFreeHoleToGlobalVec L hNf Λ H_del x := fun c x ↦ by
    funext idx
    change embedFreeHoleToGlobalVec L hNf Λ H_del (c • x) idx =
      c * embedFreeHoleToGlobalVec L hNf Λ H_del x idx
    unfold embedFreeHoleToGlobalVec coordBlockSlice
    dsimp only; split_ifs <;> [rfl; simp]
  have hbox : ∀ {r_sf : ℝ}, 0 ≤ r_sf →
      ∀ x : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ i, embedFreeHoleToGlobalVec L hNf Λ H_del x i ∈ Set.Icc (-r_sf) r_sf :=
    fun {r_sf} hrsf x hx idx ↦ by
      unfold embedFreeHoleToGlobalVec coordBlockSlice
      dsimp only; split_ifs
      · exact hx _
      · exact ⟨by linarith, hrsf⟩
  let hpairEqv : ∀ K₀ : ℕ, Fin K₀ × Fin m ≃ Fin (K₀ * m) := fun K₀ ↦
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
        have hk : p.1.1 + 1 ≤ K₀ := p.1.2
        have hj : p.2.1 < m := p.2.2
        have hmul : (p.1.1 + 1) * m ≤ K₀ * m := Nat.mul_le_mul_right m hk
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
  have hnorm : ∀ v : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ,
      (∑ i : Fin (blockFibreDim L Nc Nf), (embedFreeHoleToGlobalVec L hNf Λ H_del v i) ^ 2) =
        ∑ i : Fin (freeHoleBlockFibreDim L hNf Λ H_del), (v i) ^ 2 := fun v ↦ by
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    let K_f := Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
    have hlhs : (∑ i : Fin (blockFibreDim L Nc Nf),
          (embedFreeHoleToGlobalVec L hNf Λ H_del v i) ^ 2) =
        ∑ w : NonTreeLink4D Nc Nf, ∑ j : Fin m,
          (coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del v)
            (nonTreeIndexEquiv Nc Nf w) j) ^ 2 := by
      rw [← Equiv.sum_comp (hpairEqv K)
        (fun i : Fin (K * m) ↦ (embedFreeHoleToGlobalVec L hNf Λ H_del v i) ^ 2),
        Fintype.sum_prod_type]
      exact (Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
        (fun k : Fin K ↦ ∑ j : Fin m,
          (coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del v) k j) ^ 2)).symm
    have hrhs : (∑ i : Fin (freeHoleBlockFibreDim L hNf Λ H_del), (v i) ^ 2) =
        ∑ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del, ∑ j : Fin m,
          (coordBlockSlice v (freeHoleIndexEquiv hNf Λ H_del u) j) ^ 2 := by
      rw [← Equiv.sum_comp (hpairEqv K_f) (fun i : Fin (K_f * m) ↦ (v i) ^ 2),
        Fintype.sum_prod_type]
      exact (Equiv.sum_comp (freeHoleIndexEquiv hNf Λ H_del)
        (fun k : Fin K_f ↦ ∑ j : Fin m, (coordBlockSlice v k j) ^ 2)).symm
    rw [hlhs, hrhs]
    have hsplit : (∑ w : NonTreeLink4D Nc Nf, ∑ j : Fin m,
          (coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del v)
            (nonTreeIndexEquiv Nc Nf w) j) ^ 2) =
        ∑ w : NonTreeLink4D Nc Nf,
          if hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 then
            ∑ j : Fin m, (coordBlockSlice v (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩) j) ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1
      · rw [dite_eq_left hw, coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del v w hw]
      · rw [dite_eq_right hw, coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del v w hw]; simp
    rw [hsplit]
    let eqvSplit := Equiv.sumCompl
      (fun w : NonTreeLink4D Nc Nf ↦
        fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)
    rw [← Equiv.sum_comp eqvSplit, Fintype.sum_sum_type]
    have h1 : (∑ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
          if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ ∧
              ¬ linkTouchesRegion hNf H_del (eqvSplit (Sum.inl u)).1 then
            ∑ j : Fin m, (coordBlockSlice v
              (freeHoleIndexEquiv hNf Λ H_del ⟨eqvSplit (Sum.inl u), hw⟩) j) ^ 2
          else 0) =
        ∑ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
          ∑ j : Fin m, (coordBlockSlice v (freeHoleIndexEquiv hNf Λ H_del u) j) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del u.1.1 then
          ∑ j : Fin m, (coordBlockSlice v (freeHoleIndexEquiv hNf Λ H_del ⟨u.1, hw⟩) j) ^ 2
        else 0) = _
      rw [dite_eq_left u.2]
    have h2 : (∑ v' : {w : NonTreeLink4D Nc Nf //
            ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)},
          if hw : fineBlock4D hNf (eqvSplit (Sum.inr v')).1.1 ∈ Λ ∧
              ¬ linkTouchesRegion hNf H_del (eqvSplit (Sum.inr v')).1 then
            ∑ j : Fin m, (coordBlockSlice v
              (freeHoleIndexEquiv hNf Λ H_del ⟨eqvSplit (Sum.inr v'), hw⟩) j) ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun v' _ ↦ ?_
      change (if hw : fineBlock4D hNf v'.1.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del v'.1.1 then
          ∑ j : Fin m, (coordBlockSlice v (freeHoleIndexEquiv hNf Λ H_del ⟨v'.1, hw⟩) j) ^ 2
        else 0) = 0
      rw [dite_eq_right v'.2]
    rw [h1, h2, add_zero]
  have hext : ∀ (V_bg : Link4D Nf → carrierRange L)
      (v : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ) (e : Link4D Nf),
      ¬ (fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e) →
      blockFibreLieField L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del v) e = 0 ∧
      blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del v) e = V_bg e :=
    fun V_bg v e hout ↦ by
      have heucl0 : blockFibreEuclField L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del v) e =
          0 := by
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_eq_left he,
            coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del v ⟨e, he⟩ hout]
          rfl
        · rw [dite_eq_right he]
      refine ⟨?_, ?_⟩
      · unfold blockFibreLieField; rw [heucl0, map_zero]; rfl
      · unfold blockFibreGroupField; rw [heucl0, expEucl_zero, mul_one]
  exact ⟨hc, hadd, hsmul, hbox, hnorm, hext⟩

/-- Punctured free-hole chart negative log-density on `[-r_sf, r_sf]^{D_free}`: evaluates the
    surviving plaquette action `(plaqTouchesRegion hNf H_del)ᶜ`, the surviving stapled kernels
    `(regActiveCoarseLinks Nc H_del)ᶜ`, and `haarJacobianChartSum` at
    `embedFreeHoleToGlobalVec L hNf Λ H_del x_f`. -/
def freeHoleStapledChartNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (x_f : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ) : ℝ :=
  let U_x := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
    (embedFreeHoleToGlobalVec L hNf Λ H_del x_f);
  -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U_x p)) -
    (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)))) -
    haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)

lemma stapledLinkKer_carrierOnto_eq_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G (charPlaq G L.carrier.rep) a U ℓ v =
      stapledLinkKer (carrierRange L) (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ
        (carrierOnto L v) := by
  have hact : ∀ w : G,
      stapledLinkAct (charPlaq G L.carrier.rep) a U ℓ w =
        stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ (carrierOnto L w) :=
    fun w ↦ by
      simp only [stapledLinkAct_def]
      congr 1
      refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      change L.carrier.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * w) = _
      rw [wilsonPlaq_eq_matrixPlaq L]
      have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
          carrierOnto L (condStepHol U y ν b) =
            condStepHol (fun e ↦ carrierOnto L (U e)) y ν b := fun y ν b ↦ by
        cases b <;> simp [condStepHol]
      have hfwd : ∀ (y₀ : Site4D Nf) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
          carrierOnto L (fwdTransPath U y₀ η' σ') =
            fwdTransPath (fun e ↦ carrierOnto L (U e)) y₀ η' σ' := fun y₀ η' σ' ↦ by
        unfold fwdTransPath; simp only [map_mul, hcond]
      have hlong : ∀ (y : Site4D Nf) (μ : Fin 4),
          carrierOnto L (longTwoStep U y μ) =
            longTwoStep (fun e ↦ carrierOnto L (U e)) y μ := fun y μ ↦ by
        unfold longTwoStep; simp only [map_mul]
      have hpath : carrierOnto L (stapledPathHolonomy U ℓ η σ) =
          stapledPathHolonomy (fun e ↦ carrierOnto L (U e)) ℓ η σ := by
        unfold stapledPathHolonomy; simp only [map_mul, map_inv, hfwd, hlong]
      rw [map_mul, map_inv, hpath]
  unfold stapledLinkKer
  rw [hact v]
  congr 1
  unfold stapledLinkNorm
  have hmp : Measure.map (carrierOnto L) (probHaar G) = probHaar (carrierRange L) :=
    probHaar_map_carrierOnto L
  have hf_c : Continuous (fun u : carrierRange L ↦
      Real.exp (stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ u)) := by
    simp_rw [stapledLinkAct_def]
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
        (continuous_matrixPlaq L).comp (continuous_const.mul continuous_id)))
  have hsm : AEStronglyMeasurable
      (fun u : carrierRange L ↦
        Real.exp (stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ u))
      (Measure.map (carrierOnto L) (probHaar G)) := by
    rw [hmp]; exact hf_c.measurable.aestronglyMeasurable
  have him := integral_map (continuous_carrierOnto L).measurable.aemeasurable hsm
  rw [hmp] at him
  exact (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ congrArg Real.exp (hact w))).trans
    him.symm

lemma exp_neg_freeHoleStapledChartNegLogDensity_on_box_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (x_f : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ)
    (hx_f : ∀ i, x_f i ∈ Set.Icc (-r_sf) r_sf) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let V_bg := nonTreeBgToGroupField L W_bg
    let U_x := blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)
    Real.exp (-freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V x_f) =
      restFactor G L.carrier.rep hNf a β H_del V (fun e ↦ liftFromCarrier L (U_x e)) *
        ∏ k : Fin (Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)),
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))) := by
  intro H hCl V_bg U_x
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let K_f := Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
  let D := blockFibreDim L Nc Nf
  let eqvF := freeHoleIndexEquiv hNf Λ H_del
  let eqvNT := nonTreeIndexEquiv Nc Nf
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, _, hemb_box, _, _⟩ := embedFreeHoleToGlobalVec_laws_orp L hNf Λ H_del
  set x := embedFreeHoleToGlobalVec L hNf Λ H_del x_f
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hr_pos.le x_f hx_f
  have hnorm_k : ∀ k : Fin K,
      frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 := fun k ↦ by
    rw [frobNorm_chartToLie]
    have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
          = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
        _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2.trans
      (hr_lt.le.trans (haarChartRadius_le_tenth H hCl))
  unfold freeHoleStapledChartNegLogDensity haarJacobianChartSum
  dsimp only
  have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
      ∑ k : Fin K, Real.log
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))]
  change Real.exp (-(-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
        matrixPlaq L (plaquetteHolonomy4D U_x p)) -
      (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        Real.log (stapledLinkKer H (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)))) -
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))))) = _
  rw [hsum_eq]
  set A_w := β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U_x p)
  set L_k := ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
    Real.log (stapledLinkKer H (matrixPlaq L) a U_x ℓ (carrierOnto L (V ℓ)))
  set S_j := ∑ k : Fin K, Real.log
    (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))
  have halg : -(-A_w - L_k - S_j) = (L_k + A_w) + S_j := by ring
  rw [halg, Real.exp_add, Real.exp_add]
  have hrest_eq : Real.exp L_k * Real.exp A_w =
      restFactor G L.carrier.rep hNf a β H_del V (fun e ↦ liftFromCarrier L (U_x e)) := by
    unfold restFactor
    have honto_lift : (fun e ↦ carrierOnto L (liftFromCarrier L (U_x e))) = U_x := by
      funext e; exact (liftFromCarrier_laws L).2 (U_x e)
    congr 1
    · dsimp only [L_k]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [Real.exp_log (stapledLinkKer_pos H hH_cont a U_x ℓ _),
        stapledLinkKer_carrierOnto_eq_orp L a (fun e ↦ liftFromCarrier L (U_x e)) ℓ (V ℓ),
        honto_lift]
    · dsimp only [A_w]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change matrixPlaq L (plaquetteHolonomy4D U_x p) =
        L.carrier.wilsonPlaq (plaquetteHolonomy4D (fun e ↦ liftFromCarrier L (U_x e)) p)
      rw [wilsonPlaq_eq_matrixPlaq L]
      congr 1
      unfold plaquetteHolonomy4D
      simp only [map_mul, map_inv, (liftFromCarrier_laws L).2]
  rw [hrest_eq]
  congr 1
  dsimp only [S_j]
  rw [Real.exp_sum,
    Finset.prod_congr rfl (fun k _ ↦ Real.exp_log (haarExpJacobian_pos (hnorm_k k))),
    ← Equiv.prod_comp eqvNT (fun k : Fin K ↦
      haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))),
    ← Equiv.prod_comp eqvF (fun k : Fin K_f ↦
      haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_f k))))]
  have hprod_split : (∏ w : NonTreeLink4D Nc Nf,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x (eqvNT w))))) =
      ∏ w : NonTreeLink4D Nc Nf,
        if hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1 then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_f (eqvF ⟨w, hw⟩))))
        else 1 := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1
    · rw [dite_eq_left hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del x_f w hw]
    · rw [dite_eq_right hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del x_f w hw]
      have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext j; rfl
      rw [h0, map_zero, haarExpJacobian_zero]
  rw [hprod_split]
  let eqvSplit := Equiv.sumCompl
    (fun w : NonTreeLink4D Nc Nf ↦
      fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)
  rw [← Equiv.prod_comp eqvSplit, Fintype.prod_sum_type]
  have hp1 : (∏ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ ∧
            ¬ linkTouchesRegion hNf H_del (eqvSplit (Sum.inl u)).1 then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_f (eqvF ⟨eqvSplit (Sum.inl u), hw⟩))))
        else 1) =
      ∏ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_f (eqvF u)))) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del u.1.1 then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_f (eqvF ⟨u.1, hw⟩))))
      else 1) = _
    rw [dite_eq_left u.2]
  have hp2 : (∏ v : {w : NonTreeLink4D Nc Nf //
          ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)},
        if hw : fineBlock4D hNf (eqvSplit (Sum.inr v)).1.1 ∈ Λ ∧
            ¬ linkTouchesRegion hNf H_del (eqvSplit (Sum.inr v)).1 then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_f (eqvF ⟨eqvSplit (Sum.inr v), hw⟩))))
        else 1) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    change (if hw : fineBlock4D hNf v.1.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del v.1.1 then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_f (eqvF ⟨v.1, hw⟩))))
      else 1) = 1
    rw [dite_eq_right v.2]
  rw [hp1, hp2, mul_one]

private lemma blockPlaqFinset_eq_cellPlaqFinset_orp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) :
    blockPlaqFinset hNf z = cellPlaqFinset (Nf := Nf) z := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, hz⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm p.1).2, p.2), Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · change blockSite4D (Nf := Nf) z ((blockSiteEquiv hNf).symm p.1).2 = p.1
      rw [← hz]; exact (blockSiteEquiv hNf).apply_symm_apply p.1
    · rfl
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D_of_mem_cellPlaqFinset hNf hp⟩

private lemma ite_true_orp2 {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_false_orp2 {α : Type*} (P : Prop) [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma frobNorm_smul_real_orp2 {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_smul_left, frobInner_smul_right,
      frobInner_self_eq_frobNorm_sq, mul_pow, sq_abs]; ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))).mp hsq

private lemma abs_frobInner_le_mul_orp2 {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B -
          (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) *
            frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith only [hmul, hdiv]
    nlinarith only [hsq, abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma abs_re_trace_mul_unitary_le_orp2 {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (u : unitaryGroup (Fin d) ℂ) :
    |(Matrix.trace (A * u.1)).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  have hfrob : (Matrix.trace (A * u.1)).re =
      frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1) := by
    unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hfrob]
  have hcs := abs_frobInner_le_mul_orp2 (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1)
  have h1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
    have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re d
    rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
  rw [h1, frobNorm_unitary_mul_right A u] at hcs
  exact hcs

private lemma frobNorm_exp_mul_le_two_orp2 {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 4)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp X * B) ≤ 2 * frobNorm B ∧
    frobNorm (B * NormedSpace.exp X) ≤ 2 * frobNorm B := by
  have he : frobNorm (NormedSpace.exp X - 1) ≤ 1 :=
    (frobNorm_exp_sub_one_le (by linarith only [hX])).trans (by linarith only [hX])
  refine ⟨?_, ?_⟩
  · have hid : NormedSpace.exp X * B = (NormedSpace.exp X - 1) * B + B := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le (NormedSpace.exp X - 1) B).trans
      (mul_le_mul_of_nonneg_right he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le ((NormedSpace.exp X - 1) * B) B]
  · have hid : B * NormedSpace.exp X = B * (NormedSpace.exp X - 1) + B := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le B (NormedSpace.exp X - 1)).trans
      (mul_le_mul_of_nonneg_left he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le (B * (NormedSpace.exp X - 1)) B]

private lemma adIntegral_neg_right_orp2 {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) * (-Y) * NormedSpace.exp (s • X)) =
      fun s ↦ -(NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [heq, intervalIntegral.integral_neg]

private lemma frobNorm_adIntegral_sub_self_le_orp2 {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 10) :
    frobNorm (adIntegral X Y - Y) ≤ 6 * frobNorm X * frobNorm Y := by
  have hsub_eq : adIntegral X Y - Y = ∫ s in (0 : ℝ)..1, (adKer X Y s - Y) := by
    have hY_eq : Y = ∫ _s in (0 : ℝ)..1, Y := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hint := intervalIntegral.integral_sub (μ := volume)
      ((continuous_adKer X Y).intervalIntegrable 0 1)
      ((continuous_const : Continuous fun _ : ℝ ↦ Y).intervalIntegrable 0 1)
    rw [← hY_eq] at hint
    exact hint.symm
  rw [hsub_eq, frobNorm_eq_frob]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - Y‖ ≤ 6 * frobNorm X * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
    rw [← frobNorm_eq_frob]
    unfold adKer
    have hid : NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X) - Y =
        ((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X) +
          Y * (NormedSpace.exp (s • X) - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul_real_orp2]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul_real_orp2, frobNorm_neg]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have he1 := (frobNorm_exp_sub_one_le (hsnX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsnX zero_le_two)
    have he2 := (frobNorm_exp_sub_one_le (hsX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsX zero_le_two)
    have hm1 : frobNorm (((NormedSpace.exp (s • (-X)) - 1) * Y) *
          NormedSpace.exp (s • X)) ≤ 4 * frobNorm X * frobNorm Y := by
      have hr := (frobNorm_exp_mul_le_two_orp2 (hsX.trans (by linarith only [hX]))
        ((NormedSpace.exp (s • (-X)) - 1) * Y)).2
      have hl := (frobNorm_mul_le _ Y).trans
        (mul_le_mul_of_nonneg_right he1 (frobNorm_nonneg Y))
      linarith only [hr, hl]
    have hm2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤
        2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y _).trans
        (mul_le_mul_of_nonneg_left he2 (frobNorm_nonneg Y))
      linarith only [h]
    linarith only [hm1, hm2, frobNorm_add_le
      (((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X))
      (Y * (NormedSpace.exp (s • X) - 1))]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [sub_zero, abs_one, mul_one] at hn

private lemma exp_midpoint_first_and_second_diff_le_orp2 {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have hexpM_sub1 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans
      (by linarith only [hMH, hH_nn])
  have hodd_bound : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      frobNorm A + frobNorm B ≤ r →
      frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B) ≤
        22 * r * frobNorm B := by
    intro A B hAB
    have hA_nn := frobNorm_nonneg A
    have hB_nn := frobNorm_nonneg B
    have hA10 : frobNorm A ≤ 1 / 10 := by linarith only [hr_le, hAB, hB_nn]
    have hB10 : frobNorm B ≤ 1 / 10 := by linarith only [hr_le, hAB, hA_nn]
    have hA4 : frobNorm A ≤ 1 / 4 := by linarith only [hA10]
    have hd_pos := exp_add_sub_first_order_le hA10 hB10
    have hnegB10 : frobNorm (-B) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hB10
    have hd_neg := exp_add_sub_first_order_le hA10 hnegB10
    rw [frobNorm_neg] at hd_neg
    set R_p := NormedSpace.exp (-A) * NormedSpace.exp (A + B) - 1 - adIntegral A B
    set R_m := NormedSpace.exp (-A) * NormedSpace.exp (A + (-B)) - 1 - adIntegral A (-B)
    have hdiff_id : (1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B =
        NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
          NormedSpace.exp A * (adIntegral A B - B) +
          (NormedSpace.exp A - 1) * B := by
      have hp_eq : NormedSpace.exp (A + B) =
          NormedSpace.exp A * (1 + adIntegral A B + R_p) := by
        have h1 : 1 + adIntegral A B + R_p =
            NormedSpace.exp (-A) * NormedSpace.exp (A + B) := by
          dsimp only [R_p]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      have hm_eq : NormedSpace.exp (A - B) =
          NormedSpace.exp A * (1 - adIntegral A B + R_m) := by
        have h1 : 1 - adIntegral A B + R_m =
            NormedSpace.exp (-A) * NormedSpace.exp (A - B) := by
          dsimp only [R_m]
          rw [adIntegral_neg_right_orp2, ← sub_eq_add_neg A B]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      rw [hp_eq, hm_eq]
      have hlin : (1 + adIntegral A B + R_p) - (1 - adIntegral A B + R_m) =
          (2 : ℝ) • adIntegral A B + (R_p - R_m) := by
        rw [two_smul]; abel
      rw [← Matrix.mul_sub, hlin, Matrix.mul_add, smul_add, ← Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hdiff_id]
    have hR_le : frobNorm ((1 / 2 : ℝ) • (R_p - R_m)) ≤ 4 * frobNorm B ^ 2 := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hd_pos, hd_neg, frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two_orp2 hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith only [hAB, hA_nn]
      nlinarith only [hm, hBr, hB_nn]
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB := frobNorm_adIntegral_sub_self_le_orp2 (Y := B) hA10
      have hm := (frobNorm_exp_mul_le_two_orp2 hA4 (adIntegral A B - B)).1.trans
        (mul_le_mul_of_nonneg_left hadB zero_le_two)
      have hAr : frobNorm A ≤ r := by linarith only [hAB, hB_nn]
      nlinarith only [hm, hAr, hB_nn]
    have t3 : frobNorm ((NormedSpace.exp A - 1) * B) ≤ 2 * r * frobNorm B := by
      have heA : frobNorm (NormedSpace.exp A - 1) ≤ 2 * r :=
        (frobNorm_exp_sub_one_le (by linarith only [hA4])).trans
          (by linarith only [hAB, hB_nn])
      exact (frobNorm_mul_le _ B).trans (mul_le_mul_of_nonneg_right heA hB_nn)
    have htri1 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
        NormedSpace.exp A * (adIntegral A B - B))
      ((NormedSpace.exp A - 1) * B)
    have htri2 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)))
      (NormedSpace.exp A * (adIntegral A B - B))
    linarith only [t1, t2, t3, htri1, htri2]
  refine ⟨hodd_bound hMH, ?_⟩
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right_orp2, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
    have hsum : NormedSpace.exp (-M) * (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
          (2 : ℝ) • NormedSpace.exp M) =
        (NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H) +
          (NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 + adIntegral M H) := by
      have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
        have h := exp_mul_exp_neg (-M); rwa [neg_neg] at h
      rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]; abel
    have hsmul : NormedSpace.exp (-M) *
          ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
            NormedSpace.exp M) =
        (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
          (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
            (2 : ℝ) • NormedSpace.exp M)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        smul_sub, smul_smul]; norm_num
    rw [hsmul, hsum, hp, hm]
    have hc1 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M + H)).sub (continuous_exp_smul M))
    have hc2 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * (-H) *
          (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M - H)).sub (continuous_exp_smul M))
    have hint_eq := intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)
    have hsmul_int := intervalIntegral.integral_smul (1 / 2 : ℝ)
      (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
            (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M)) +
          NormedSpace.exp (s • (-M)) * (-H) *
            (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M)))
      (a := 0) (b := 1) (μ := volume)
    rw [← hint_eq, ← hsmul_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]
    congr 1; simp only [Matrix.mul_sub]; abel
  have hH2_int : (1 / 2 : ℝ) • (H ^ 2) = ∫ s in (0 : ℝ)..1, s • (H ^ 2) := by
    have hint : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable 0 1)]; norm_num
    rw [intervalIntegral.integral_smul_const, hint]
  set Δ₂ := NormedSpace.exp (-M) *
    ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
      NormedSpace.exp M) - (1 / 2 : ℝ) • (H ^ 2)
  have hΔ₂_le : frobNorm Δ₂ ≤ 46 * r * frobNorm H ^ 2 := by
    dsimp only [Δ₂]
    rw [hid_duhamel, hH2_int]
    have hc_l : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
            NormedSpace.exp (s • (M - H))))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        (((continuous_exp_smul (M + H)).sub
          (continuous_exp_smul (M - H))).const_smul (1 / 2 : ℝ))
    have hc_r : Continuous (fun s : ℝ ↦ s • (H ^ 2)) :=
      continuous_id.smul continuous_const
    rw [← intervalIntegral.integral_sub (hc_l.intervalIntegrable (μ := volume) 0 1)
      (hc_r.intervalIntegrable (μ := volume) 0 1), frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp (s • (-M)) * H *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
              NormedSpace.exp (s • (M - H)))) - s • (H ^ 2)‖ ≤
          46 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs.2
      rw [← frobNorm_eq_frob]
      set W_s := (1 / 2 : ℝ) • (NormedSpace.exp (s • M + s • H) -
        NormedSpace.exp (s • M - s • H))
      have hWs_eq : (1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H))) = W_s := by
        dsimp only [W_s]; rw [smul_add, smul_sub s M H]
      rw [hWs_eq]
      have hsMH : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real_orp2, frobNorm_smul_real_orp2]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real_orp2]
          exact mul_le_of_le_one_left hH_nn hs_abs
        have hr_nn : 0 ≤ 22 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact hb.trans (mul_le_mul_of_nonneg_left hsH hr_nn)
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]; abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real_orp2, frobNorm_neg]
        nlinarith only [hs_abs, hM4, hM_nn]
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hsnM4])).trans ?_
        rw [frobNorm_smul_real_orp2, frobNorm_neg]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two_orp2 hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        exact hm.trans_eq (by ring)
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real_orp2, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
      linarith only [q1, q2, frobNorm_add_le
        (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)))
        ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)))]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [sub_zero, abs_one, mul_one] at hn
  have hmul_id : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2) =
      NormedSpace.exp M * Δ₂ + (NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)) := by
    dsimp only [Δ₂]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hmul_id]
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 :=
    ((frobNorm_exp_mul_le_two_orp2 hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)).trans_eq (by ring)
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := frobNorm_mul_le H H
      have hnn := frobNorm_nonneg (H * H)
      have heq : frobNorm H * frobNorm H = frobNorm H ^ 2 := (sq _).symm
      linarith only [hm, hnn, heq]
    have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
  linarith only [m1, m2, frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]

private lemma prod_pair_midpoint_and_odd_diff_orp2 {d : ℕ}
    (Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℝ) • (Ap * Bp - Am * Bm) =
      (A0 + ((1 / 2 : ℝ) • (Ap + Am) - A0)) * ((1 / 2 : ℝ) • (Bp - Bm)) +
        ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + ((1 / 2 : ℝ) • (Bp + Bm) - B0)) ∧
    (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 =
      ((1 / 2 : ℝ) • (Ap + Am) - A0) * B0 +
        A0 * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap + Am) - A0) * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap - Am)) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hAp : Ap = (A0 + dA2) + dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hAm : Am = (A0 + dA2) - dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBp : Bp = (B0 + dB2) + dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBm : Bm = (B0 + dB2) - dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  refine ⟨?_, ?_⟩ <;>
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

private lemma frobNorm_conjTranspose_orp2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (Aᴴ) = frobNorm A := by
  have hsq : frobNorm (Aᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

private lemma unitary_inv_val_eq_star_orp2 {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    ((u⁻¹ : unitaryGroup (Fin d) ℂ).1 : Matrix (Fin d) (Fin d) ℂ) = (u.1)ᴴ := rfl

private lemma frobNorm_unitary_conj_orp2 {d : ℕ}
    (u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) = frobNorm A := by
  rw [frobNorm_unitary_mul_right (u.1 * A) u⁻¹, frobNorm_unitary_mul_left u A]

private lemma frobNorm_unitary_inv_sub_one_orp2 {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    frobNorm (((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) = frobNorm (u.1 - 1) := by
  have h : ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 = (u.1 - 1)ᴴ := by
    rw [unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [h, frobNorm_conjTranspose_orp2]

private def NormMidTuple_orp2 {d : ℕ} (r c0 c1 c2 cz B : ℝ)
    (Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Kᴴ = -K ∧
  frobNorm K ≤ B ∧
  frobNorm (E0 - 1) ≤ c0 * r ∧
  frobNorm ((1 / 2 : ℝ) • (Ep - Em) - K) ≤ c1 * r * B ∧
  ∃ Z : Matrix (Fin d) (Fin d) ℂ,
    Matrix.trace Z = 0 ∧
    frobNorm Z ≤ cz * B ^ 2 ∧
    frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (K ^ 2) + Z)) ≤
      c2 * r * B ^ 2

private lemma normMidTuple_one_orp2 {d : ℕ} {r c0 c1 c2 cz : ℝ} (hc0r : 0 ≤ c0 * r) :
    NormMidTuple_orp2 (d := d) r c0 c1 c2 cz 0 1 1 1 0 := by
  refine ⟨by rw [Matrix.conjTranspose_zero, neg_zero],
    by rw [frobNorm_zero],
    by rw [sub_self, frobNorm_zero]; exact hc0r,
    by simp [frobNorm_zero],
    0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 -
      ((1 / 2 : ℝ) • ((0 : Matrix (Fin d) (Fin d) ℂ) ^ 2) + 0) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      sq, Matrix.mul_zero, Complex.real_smul]
    push_cast; ring
  rw [h0, frobNorm_zero]; simp

private lemma normMidTuple_single_fwd_orp2 {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P'.1 * A * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (V.1 * NormedSpace.exp (M + H)) = c (NormedSpace.exp (M + H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp (M - H)) = c (NormedSpace.exp (M - H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp M) = c (NormedSpace.exp M) * P'.1 ∧
    NormMidTuple_orp2 r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp (M + H))) (c (NormedSpace.exp (M - H)))
      (c (NormedSpace.exp M)) (c H) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ, P.1 * (V.1 * A) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (P * V))
    calc P.1 * (V.1 * A)
        = (P * V).1 * A * 1 := by rw [Matrix.mul_one, ← Matrix.mul_assoc]; rfl
      _ = (P * V).1 * A * (((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1) := by rw [hinv]
      _ = ((P * V).1 * A * ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1) * (P * V).1 := by
          simp only [Matrix.mul_assoc]
  obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_orp2 hr_le hMH
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have he0 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans (by linarith only [hMH, hH_nn])
  refine ⟨hmul_id _, hmul_id _, hmul_id _, ?_⟩
  have hK_sk : (c H)ᴴ = -c H := by
    dsimp only [c]
    rw [unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH_sk]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hK_norm : frobNorm (c H) ≤ frobNorm H := (frobNorm_unitary_conj_orp2 P' H).le
  have hc_sub1 : c (NormedSpace.exp M) - 1 = c (NormedSpace.exp M - 1) := by
    dsimp only [c]
    have h1 : P'.1 * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
      congrArg Subtype.val (mul_inv_cancel P')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  have hc_d1 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) - c (NormedSpace.exp (M - H))) - c H =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) := by
    dsimp only [c]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hc_K2 : (c H) ^ 2 = c (H ^ 2) := by
    dsimp only [c]
    have hinv : ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P')
    calc (P'.1 * H * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)) ^ 2
        = P'.1 * H * (((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1) * H *
            ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [sq]; simp only [Matrix.mul_assoc]
      _ = P'.1 * (H ^ 2) * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [hinv, Matrix.mul_one, sq, Matrix.mul_assoc P'.1 H H]
  have hc_d2 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) + c (NormedSpace.exp (M - H))) -
        c (NormedSpace.exp M) - ((1 / 2 : ℝ) • ((c H) ^ 2) + 0) =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) := by
    rw [add_zero, hc_K2]
    dsimp only [c]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hK_sk, hK_norm, ?_, ?_, 0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  · rw [hc_sub1, frobNorm_unitary_conj_orp2]; exact he0
  · rw [hc_d1, frobNorm_unitary_conj_orp2]; exact hd1
  · rw [hc_d2, frobNorm_unitary_conj_orp2]; exact hd2

private lemma normMidTuple_single_inv_orp2 {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V⁻¹
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (NormedSpace.exp (-(M + H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) + (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-(M - H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) - (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-M) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp (-M)) * P'.1 ∧
    NormMidTuple_orp2 r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp ((-M) + (-H)))) (c (NormedSpace.exp ((-M) - (-H))))
      (c (NormedSpace.exp (-M))) (c (-H)) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    calc P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1))
        = P.1 * A * 1 * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * A * (((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1) *
            ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by rw [hinv]
      _ = (P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)) * (P * V⁻¹).1 := by
            simp only [Matrix.mul_assoc]; rfl
  have hnH_sk : (-H)ᴴ = -(-H) := by rw [Matrix.conjTranspose_neg, hH_sk]
  have hnMH : frobNorm (-M) + frobNorm (-H) ≤ r := by
    rwa [frobNorm_neg, frobNorm_neg]
  have hfwd := normMidTuple_single_fwd_orp2 P 1 hr_le hnH_sk hnMH
  have hP1 : P * (1 : unitaryGroup (Fin d) ℂ) = P := mul_one P
  have hp1 : -(M + H) = (-M) + (-H) := by abel
  have hm1 : -(M - H) = (-M) - (-H) := by abel
  refine ⟨by rw [hp1]; exact hmul_id _, by rw [hm1]; exact hmul_id _, hmul_id _, ?_⟩
  have hnt := hfwd.2.2.2
  rw [frobNorm_neg] at hnt
  simpa only [hP1] using hnt

private lemma normMidTuple_mul_orp2 {d : ℕ}
    {r c0 c1 c2 cz BA BB : ℝ}
    {Ap Am A0 KA Bp Bm B0 KB : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBA_nn : 0 ≤ BA) (hBB_nn : 0 ≤ BB) (hB_sum : BA + BB ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hA : NormMidTuple_orp2 r c0 c1 c2 cz BA Ap Am A0 KA)
    (hB : NormMidTuple_orp2 r c0 c1 c2 cz BB Bp Bm B0 KB) :
    NormMidTuple_orp2 r (3 * c0) (c1 + 2 * c0 + 2 * cz + 4)
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) (cz + 1) (BA + BB)
      (Ap * Bp) (Am * Bm) (A0 * B0) (KA + KB) := by
  rcases hA with ⟨hKA_sk, hKA_le, hA0, hdA1, ZA, hZA_tr, hZA_le, hdA2⟩
  rcases hB with ⟨hKB_sk, hKB_le, hB0, hdB1, ZB, hZB_tr, hZB_le, hdB2⟩
  have hc0r_le1 : c0 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc1r_le1 : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc2r_le1 : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hBA_le_r : BA ≤ r := by linarith only [hBB_nn, hB_sum]
  have hBB_le_r : BB ≤ r := by linarith only [hBA_nn, hB_sum]
  have hBA_le1 : BA ≤ 1 := hBA_le_r.trans hr1
  have hBB_le1 : BB ≤ 1 := hBB_le_r.trans hr1
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hdA1_b : frobNorm dA1 ≤ 2 * BA := by
    have h := frobNorm_add_le (dA1 - KA) KA
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BA ≤ BA := mul_le_of_le_one_left hBA_nn hc1r_le1
    linarith only [h, hdA1, hKA_le, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BB := by
    have h := frobNorm_add_le (dB1 - KB) KB
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BB ≤ BB := mul_le_of_le_one_left hBB_nn hc1r_le1
    linarith only [h, hdB1, hKB_le, h1]
  have hKA2_le : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ BA ^ 2 := by
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KA KA).trans
      (mul_le_mul hKA_le hKA_le (frobNorm_nonneg _) hBA_nn)).trans_eq (sq BA).symm
    have hnn := frobNorm_nonneg (KA * KA)
    linarith only [hm, hnn]
  have hKB2_le : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ BB ^ 2 := by
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KB KB).trans
      (mul_le_mul hKB_le hKB_le (frobNorm_nonneg _) hBB_nn)).trans_eq (sq BB).symm
    have hnn := frobNorm_nonneg (KB * KB)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BA ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA))
      ((1 / 2 : ℝ) • (KA ^ 2) + ZA)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KA ^ 2)) ZA
    have h3 : c2 * r * BA ^ 2 ≤ BA ^ 2 := mul_le_of_le_one_left (sq_nonneg BA) hc2r_le1
    linarith only [h1, h2, hdA2, hKA2_le, hZA_le, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BB ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
      ((1 / 2 : ℝ) • (KB ^ 2) + ZB)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KB ^ 2)) ZB
    have h3 : c2 * r * BB ^ 2 ≤ BB ^ 2 := mul_le_of_le_one_left (sq_nonneg BB) hc2r_le1
    linarith only [h1, h2, hdB2, hKB2_le, hZB_le, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hsq : BA ^ 2 ≤ r := by
      calc BA ^ 2 = BA * BA := sq BA
        _ ≤ 1 * r := mul_le_mul hBA_le1 hBA_le_r hBA_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hdB2_r : frobNorm dB2 ≤ (cz + 2) * r := by
    have hsq : BB ^ 2 ≤ r := by
      calc BB ^ 2 = BB * BB := sq BB
        _ ≤ 1 * r := mul_le_mul hBB_le1 hBB_le_r hBB_nn zero_le_one
        _ = r := one_mul r
    exact hdB2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hA0B0 : frobNorm (A0 * B0 - 1) ≤ (3 * c0) * r := by
    have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))
    have hcr2 : (c0 * r) * (c0 * r) ≤ c0 * r :=
      mul_le_of_le_one_left (mul_nonneg hc0 hr_nn) hc0r_le1
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    linarith only [hm, hcr2, ht1, ht2, hA0, hB0]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_orp2 Ap Am A0 Bp Bm B0
  refine ⟨by rw [Matrix.conjTranspose_add, hKA_sk, hKB_sk]; abel,
    (frobNorm_add_le KA KB).trans (add_le_add hKA_le hKB_le),
    hA0B0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have t3 : frobNorm ((A0 - 1) * dB1) ≤ 2 * c0 * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB1_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have t4 : frobNorm (dA2 * dB1) ≤ (2 * cz + 4) * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB1_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)
    have t5 : frobNorm (dA1 * (B0 - 1)) ≤ 2 * c0 * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hB0 (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have t6 : frobNorm (dA1 * dB2) ≤ (2 * cz + 4) * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hdB2_r (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have u1 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 + dA1 * (B0 - 1))
      (dA1 * dB2)
    have u2 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1) (dA1 * (B0 - 1))
    have u3 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1) (dA2 * dB1)
    have u4 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB)) ((A0 - 1) * dB1)
    have u5 := frobNorm_add_le (dA1 - KA) (dB1 - KB)
    have hc_coef : 0 ≤ 2 * c0 + 2 * cz + 4 := by linarith only [hc0, hcz]
    have hrA : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BA :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBA_nn
    have hrB : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BB :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBB_nn
    have hsum_alg : (c1 + 2 * c0 + 2 * cz + 4) * r * (BA + BB) =
        c1 * r * BA + c1 * r * BB + (2 * c0 + 2 * cz + 4) * r * BA +
          (2 * c0 + 2 * cz + 4) * r * BB := by ring
    rw [hsum_alg]
    linarith only [u1, u2, u3, u4, u5, hdA1, hdB1, t3, t4, t5, t6, hrA, hrB]
  · set Z_AB := ZA + ZB + (1 / 2 : ℝ) • (KA * KB - KB * KA)
    have hZ_tr : Matrix.trace Z_AB = 0 := by
      dsimp only [Z_AB]
      rw [Matrix.trace_add, Matrix.trace_add, hZA_tr, hZB_tr, zero_add, zero_add,
        Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
    have hcomm_le : frobNorm ((1 / 2 : ℝ) • (KA * KB - KB * KA)) ≤ 2 * BA * BB := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (KA * KB) (KB * KA)
      have m1 := (frobNorm_mul_le KA KB).trans
        (mul_le_mul hKA_le hKB_le (frobNorm_nonneg _) hBA_nn)
      have m2 : frobNorm (KB * KA) ≤ BA * BB :=
        ((frobNorm_mul_le KB KA).trans
          (mul_le_mul hKB_le hKA_le (frobNorm_nonneg _) hBB_nn)).trans_eq (mul_comm BB BA)
      have hprod_nn := mul_nonneg hBA_nn hBB_nn
      linarith only [hs, m1, m2, hprod_nn]
    have hZ_le : frobNorm Z_AB ≤ (cz + 1) * (BA + BB) ^ 2 := by
      dsimp only [Z_AB]
      have h1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • (KA * KB - KB * KA))
      have h2 := frobNorm_add_le ZA ZB
      have hcross : 0 ≤ cz * (2 * BA * BB) :=
        mul_nonneg hcz (mul_nonneg (mul_nonneg zero_le_two hBA_nn) hBB_nn)
      nlinarith only [h1, h2, hZA_le, hZB_le, hcomm_le, hcross, sq_nonneg BA, sq_nonneg BB]
    refine ⟨Z_AB, hZ_tr, hZ_le, ?_⟩
    rw [hp2]
    have hq_id : (1 / 2 : ℝ) • ((KA + KB) ^ 2) + Z_AB =
        ((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB := by
      dsimp only [Z_AB]
      simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hq_id]
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 -
          (((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB) =
        (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
          (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
          dA2 * dB2 + (dA1 - KA) * dB1 + KA * (dB1 - KB) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    set B2 := (BA + BB) ^ 2
    have hB2_le : BB ^ 2 ≤ B2 := by dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have hAB_le : BA * BB ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn, sq_nonneg BA, sq_nonneg BB]
    have hsum_sq_le : BA ^ 2 + BB ^ 2 ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) +
        frobNorm (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) ≤ c2 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg _hc2 hr_nn)
      linarith only [hdA2, hdB2, hm]
    have s2 : frobNorm (dA2 * (B0 - 1)) ≤ (cz + 2) * c0 * r * BA ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hB0 (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn (sq_nonneg BA)))).trans_eq (by ring)
    have s4 : frobNorm ((A0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BB ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have s24 : frobNorm (dA2 * (B0 - 1)) + frobNorm ((A0 - 1) * dB2) ≤
        (cz + 2) * c0 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le
        (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
      linarith only [s2, s4, hm]
    have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
    have s6 : frobNorm ((dA1 - KA) * dB1) ≤ 2 * c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1 hdB1_b (frobNorm_nonneg _)
          (mul_nonneg (mul_nonneg hc1 hr_nn) hBA_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
    have s7 : frobNorm (KA * (dB1 - KB)) ≤ c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hKA_le hdB1 (frobNorm_nonneg _) hBA_nn)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
    have v1 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KA) * dB1) (KA * (dB1 - KB))
    have v2 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 + dA2 * dB2)
      ((dA1 - KA) * dB1)
    have v3 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2) (dA2 * dB2)
    have v4 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))) ((A0 - 1) * dB2)
    have v5 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1))
      (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
    have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) (dA2 * (B0 - 1))
    have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2 =
        c2 * r * B2 + (cz + 2) * c0 * r * B2 + (cz + 2) ^ 2 * r * B2 +
          2 * c1 * r * B2 + c1 * r * B2 := by ring
    rw [halg]
    linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

private lemma re_trace_of_normMidTuple_mul_near_one_orp2 {d : ℕ}
    {r r_loop c0 c1 c2 cz B : ℝ}
    {Ep Em E0 C_K : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hB_nn : 0 ≤ B) (_hr_nn : 0 ≤ r) (_hc2 : 0 ≤ c2) (hc2r_le1 : c2 * r ≤ 1)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (hnt : NormMidTuple_orp2 r c0 c1 c2 cz B Ep Em E0 C_K) :
    ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
        (Matrix.trace (E0 * P_bg.1)).re ≤
      -(1 / 2 : ℝ) * frobNorm C_K ^ 2 +
        (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by
  rcases hnt with ⟨hCK_sk, hCK_le, _, _, Z, hZ_tr, hZ_le, hd2⟩
  set dP2 := (1 / 2 : ℝ) • (Ep + Em) - E0
  have hlhs : ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
      (Matrix.trace (E0 * P_bg.1)).re =
      (Matrix.trace dP2).re + (Matrix.trace (dP2 * (P_bg.1 - 1))).re := by
    have h1 : dP2 * P_bg.1 = (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 := by
      dsimp only [dP2]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    have h2 : dP2 * P_bg.1 = dP2 + dP2 * (P_bg.1 - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have htr1 : (Matrix.trace (dP2 * P_bg.1)).re =
        ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
          (Matrix.trace (E0 * P_bg.1)).re := by
      rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [← htr1, h2, Matrix.trace_add, Complex.add_re]
  rw [hlhs]
  set Q_lead := (1 / 2 : ℝ) • (C_K ^ 2) + Z
  have htr_Q : (Matrix.trace Q_lead).re = -(1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
    dsimp only [Q_lead]
    rw [Matrix.trace_add, hZ_tr, add_zero, Matrix.trace_smul]
    have hCK2 : C_K ^ 2 = -(C_Kᴴ * C_K) := by rw [sq, hCK_sk, Matrix.neg_mul, neg_neg]
    have htr_self : (Matrix.trace (C_Kᴴ * C_K)).re = frobNorm C_K ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq]; rfl
    rw [hCK2, Matrix.trace_neg, smul_neg, Complex.neg_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr_self]
    ring
  have htr_rem1 : |(Matrix.trace (dP2 - Q_lead)).re| ≤ (d : ℝ) * (c2 * r * B ^ 2) := by
    have hrw : dP2 - Q_lead = (dP2 - Q_lead) * (1 : unitaryGroup (Fin d) ℂ).1 := by
      change _ = (dP2 - Q_lead) * 1; rw [Matrix.mul_one]
    have hle := abs_re_trace_mul_unitary_le_orp2 (dP2 - Q_lead) 1
    rw [← hrw] at hle
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (abs_le_of_sq_le_sq' hsq (Nat.cast_nonneg d)).2
    exact hle.trans ((mul_le_mul hsqrt_le hd2 (frobNorm_nonneg _) (Nat.cast_nonneg d)).trans_eq
      (by ring))
  have hdP2_norm : frobNorm dP2 ≤ (cz + 2) * B ^ 2 := by
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ B ^ 2 := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le C_K C_K).trans
        (mul_le_mul hCK_le hCK_le (frobNorm_nonneg _) hB_nn)
      linarith [frobNorm_nonneg (C_K * C_K), show B * B = B ^ 2 by ring]
    have h1 := frobNorm_add_le (dP2 - Q_lead) Q_lead
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z
    have h3 : c2 * r * B ^ 2 ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg B) hc2r_le1
    linarith
  have htr_rem2 : |(Matrix.trace (dP2 * (P_bg.1 - 1))).re| ≤
      2 * (cz + 2) * r_loop * B ^ 2 := by
    have hfrob : (Matrix.trace (dP2 * (P_bg.1 - 1))).re = frobInner (dP2ᴴ) (P_bg.1 - 1) := by
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
    rw [hfrob]
    have hcs := abs_frobInner_le_mul_orp2 (dP2ᴴ) (P_bg.1 - 1)
    rw [frobNorm_conjTranspose_orp2] at hcs
    have hcz_nn : 0 ≤ (cz + 2) * B ^ 2 :=
      (frobNorm_nonneg dP2).trans hdP2_norm
    exact hcs.trans ((mul_le_mul hdP2_norm hP_bg (frobNorm_nonneg _) hcz_nn).trans_eq (by ring))
  have hsplit : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit, htr_Q]
  have hb1 := (abs_le.mp htr_rem1).2
  have hb2 := (abs_le.mp htr_rem2).2
  have halg : (d : ℝ) * (c2 * r * B ^ 2) + 2 * (cz + 2) * r_loop * B ^ 2 =
      (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by ring
  linarith

private def MidpointBounded_orp2 {d : ℕ} (r0 B1 B2 : ℝ)
    (Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  frobNorm (M0 - 1) ≤ r0 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp - Mm)) ≤ B1 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp + Mm) - M0) ≤ B2

private lemma midpointBounded_one_orp2 {d : ℕ} :
    MidpointBounded_orp2 (d := d) 0 0 0 1 1 1 := by
  refine ⟨by rw [sub_self, frobNorm_zero], by rw [sub_self, smul_zero, frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 = 0 := by
    rw [← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]; norm_num
  rw [h0, frobNorm_zero]

private lemma midpointBounded_mul_orp2 {d : ℕ}
    {rA B1A B2A rB B1B B2B : ℝ}
    {Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ}
    (hrA1 : rA ≤ 1) (hB2A1 : B2A ≤ 1) (hrB1 : rB ≤ 1) (hB2B1 : B2B ≤ 1)
    (hA : MidpointBounded_orp2 rA B1A B2A Ap Am A0)
    (hB : MidpointBounded_orp2 rB B1B B2B Bp Bm B0) :
    MidpointBounded_orp2 (2 * (rA + rB)) (3 * (B1A + B1B))
      (3 * (B2A + B2B) + B1A * B1B) (Ap * Bp) (Am * Bm) (A0 * B0) := by
  rcases hA with ⟨hA0, hdA1, hdA2⟩
  rcases hB with ⟨hB0, hdB1, hdB2⟩
  have hrA_nn : 0 ≤ rA := (frobNorm_nonneg _).trans hA0
  have hrB_nn : 0 ≤ rB := (frobNorm_nonneg _).trans hB0
  have hB1A_nn : 0 ≤ B1A := (frobNorm_nonneg _).trans hdA1
  have hB2A_nn : 0 ≤ B2A := (frobNorm_nonneg _).trans hdA2
  have hB2B_nn : 0 ≤ B2B := (frobNorm_nonneg _).trans hdB2
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_orp2 Ap Am A0 Bp Bm B0
  refine ⟨?_, ?_, ?_⟩
  · have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) hrA_nn)
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    nlinarith
  · rw [hp1]
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have h1 : (A0 + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) =
        (1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    have h2 : ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + dB2) =
        (1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2]
    have hnA : frobNorm ((A0 - 1) + dA2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have hnB : frobNorm ((B0 - 1) + dB2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have m1 := (frobNorm_mul_le ((A0 - 1) + dA2) ((1 / 2 : ℝ) • (Bp - Bm))).trans
      (mul_le_mul hnA hdB1 (frobNorm_nonneg _) zero_le_two)
    have m2 := (frobNorm_mul_le ((1 / 2 : ℝ) • (Ap - Am)) ((B0 - 1) + dB2)).trans
      (mul_le_mul hdA1 hnB (frobNorm_nonneg _) hB1A_nn)
    have t1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
      ((1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    have t2 := frobNorm_add_le ((1 / 2 : ℝ) • (Bp - Bm))
      (((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
    have t3 := frobNorm_add_le ((1 / 2 : ℝ) • (Ap - Am))
      (((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    linarith
  · rw [hp2]
    set dA1 := (1 / 2 : ℝ) • (Ap - Am)
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 =
        dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2 + dA1 * dB1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hid]
    have m1 := (frobNorm_mul_le dA2 (B0 - 1)).trans
      (mul_le_mul hdA2 (hB0.trans hrB1) (frobNorm_nonneg _) hB2A_nn)
    have m2 := (frobNorm_mul_le (A0 - 1) dB2).trans
      (mul_le_mul (hA0.trans hrA1) hdB2 (frobNorm_nonneg _) zero_le_one)
    have m3 := (frobNorm_mul_le dA2 dB2).trans
      (mul_le_mul hdA2 (hdB2.trans hB2B1) (frobNorm_nonneg _) hB2A_nn)
    have m4 := (frobNorm_mul_le dA1 dB1).trans
      (mul_le_mul hdA1 hdB1 (frobNorm_nonneg _) hB1A_nn)
    have u1 := frobNorm_add_le
      (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2) (dA1 * dB1)
    have u2 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2) (dA2 * dB2)
    have u3 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2) ((A0 - 1) * dB2)
    have u4 := frobNorm_add_le (dA2 + dA2 * (B0 - 1)) dB2
    have u5 := frobNorm_add_le dA2 (dA2 * (B0 - 1))
    linarith

private lemma midpointBounded_unitary_conj_orp2 {d : ℕ}
    {rP B1P B2P B1G B2G : ℝ}
    (Pp Pm P0 Gp Gm G0 : unitaryGroup (Fin d) ℂ)
    (hB2G1 : B2G ≤ 1)
    (hP : MidpointBounded_orp2 rP B1P B2P Pp.1 Pm.1 P0.1)
    (hG1 : frobNorm ((1 / 2 : ℝ) • (Gp.1 - Gm.1)) ≤ B1G)
    (hG2 : frobNorm ((1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1) ≤ B2G) :
    MidpointBounded_orp2 rP (B1P + 2 * (rP + B1P + B2P) * B1G)
      (2 * B2P + 4 * B1G * B1P + (5 * B2G + 2 * B1G ^ 2) * (rP + B1P + B2P))
      ((Gp⁻¹ * Pp * Gp).1) ((Gm⁻¹ * Pm * Gm).1) ((G0⁻¹ * P0 * G0).1) := by
  rcases hP with ⟨hP0, hdP1, hdP2⟩
  have hrP_nn : 0 ≤ rP := (frobNorm_nonneg _).trans hP0
  have hB1P_nn : 0 ≤ B1P := (frobNorm_nonneg _).trans hdP1
  have hB2P_nn : 0 ≤ B2P := (frobNorm_nonneg _).trans hdP2
  have hB1G_nn : 0 ≤ B1G := (frobNorm_nonneg _).trans hG1
  have hB2G_nn : 0 ≤ B2G := (frobNorm_nonneg _).trans hG2
  set Ap := Pp.1 - 1
  set Am := Pm.1 - 1
  set A0 := P0.1 - 1
  have hconj_sub1 : ∀ (g p : unitaryGroup (Fin d) ℂ),
      (g⁻¹ * p * g).1 - 1 = ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1) * g.1 :=
    fun g p ↦ by
      have hg : ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel g)
      change ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * p.1 * g.1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg]
  have h0 : frobNorm ((G0⁻¹ * P0 * G0).1 - 1) ≤ rP := by
    rw [hconj_sub1 G0 P0, frobNorm_unitary_mul_right _ G0,
      frobNorm_unitary_mul_left G0⁻¹ (P0.1 - 1)]
    exact hP0
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  have hdA1_eq : dA1 = (1 / 2 : ℝ) • (Pp.1 - Pm.1) := by
    dsimp only [dA1, Ap, Am]; congr 1; abel
  have hdA2_eq : dA2 = (1 / 2 : ℝ) • (Pp.1 + Pm.1) - P0.1 := by
    dsimp only [dA2, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hdA1_le : frobNorm dA1 ≤ B1P := by rwa [hdA1_eq]
  have hdA2_le : frobNorm dA2 ≤ B2P := by rwa [hdA2_eq]
  have hAp_le : frobNorm Ap ≤ rP + B1P + B2P := by
    have hid : Ap = A0 + dA2 + dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_add_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  have hAm_le : frobNorm Am ≤ rP + B1P + B2P := by
    have hid : Am = A0 + dA2 - dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_sub_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  set Gp_i := ((Gp⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set Gm_i := ((Gm⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set G0_i := ((G0⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set dG1 := (1 / 2 : ℝ) • (Gp.1 - Gm.1)
  set dG2 := (1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1
  set dGi1 := (1 / 2 : ℝ) • (Gp_i - Gm_i)
  set dGi2 := (1 / 2 : ℝ) • (Gp_i + Gm_i) - G0_i
  have hdGi1_le : frobNorm dGi1 ≤ B1G := by
    have hid : dGi1 = dG1ᴴ := by
      dsimp only [dGi1, dG1, Gp_i, Gm_i]
      simp only [unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sub]
    rw [hid, frobNorm_conjTranspose_orp2]; exact hG1
  have hdGi2_le : frobNorm dGi2 ≤ B2G := by
    have hid : dGi2 = dG2ᴴ := by
      dsimp only [dGi2, dG2, Gp_i, Gm_i, G0_i]
      simp only [unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add]
    rw [hid, frobNorm_conjTranspose_orp2]; exact hG2
  have hdiff_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1) =
      dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1 + Gm_i * Am * dG1 := by
    have h1 : (Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1 =
        ((Gp⁻¹ * Pp * Gp).1 - 1) - ((Gm⁻¹ * Pm * Gm).1 - 1) := by abel
    rw [h1, hconj_sub1 Gp Pp, hconj_sub1 Gm Pm]
    dsimp only [Gp_i, Gm_i, Ap, Am, dGi1, dA1, dG1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have h1_bd : frobNorm ((1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1)) ≤
      B1P + 2 * (rP + B1P + B2P) * B1G := by
    rw [hdiff_id]
    have n1 : frobNorm (dGi1 * Ap * Gp.1) ≤ (rP + B1P + B2P) * B1G := by
      rw [frobNorm_unitary_mul_right _ Gp]
      exact (frobNorm_mul_le dGi1 Ap).trans
        ((mul_le_mul hdGi1_le hAp_le (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    have n2 : frobNorm (Gm_i * dA1 * Gp.1) ≤ B1P := by
      rw [frobNorm_unitary_mul_right _ Gp, frobNorm_unitary_mul_left Gm⁻¹ dA1]
      exact hdA1_le
    have n3 : frobNorm (Gm_i * Am * dG1) ≤ (rP + B1P + B2P) * B1G := by
      rw [Matrix.mul_assoc, frobNorm_unitary_mul_left Gm⁻¹ (Am * dG1)]
      exact (frobNorm_mul_le Am dG1).trans
        (mul_le_mul hAm_le hG1 (frobNorm_nonneg _) (by linarith))
    have t1 := frobNorm_add_le (dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1) (Gm_i * Am * dG1)
    have t2 := frobNorm_add_le (dGi1 * Ap * Gp.1) (Gm_i * dA1 * Gp.1)
    linarith
  refine ⟨h0, h1_bd, ?_⟩
  have hmid_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 + (Gm⁻¹ * Pm * Gm).1) -
        (G0⁻¹ * P0 * G0).1 =
      (1 / 2 : ℝ) • ((Gp_i * Ap) * Gp.1 + (Gm_i * Am) * Gm.1) - (G0_i * A0) * G0.1 := by
    have heq : ∀ (g p : unitaryGroup (Fin d) ℂ),
        (g⁻¹ * p * g).1 = 1 + (((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1)) * g.1 :=
      fun g p ↦ by rw [← hconj_sub1 g p, add_sub_cancel]
    rw [heq Gp Pp, heq Gm Pm, heq G0 P0]
    dsimp only [Gp_i, Gm_i, G0_i, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hmid_id]
  obtain ⟨hL1, hL2⟩ := prod_pair_midpoint_and_odd_diff_orp2 Gp_i Gm_i G0_i Ap Am A0
  obtain ⟨_, hR2⟩ := prod_pair_midpoint_and_odd_diff_orp2
    (Gp_i * Ap) (Gm_i * Am) (G0_i * A0) Gp.1 Gm.1 G0.1
  rw [hR2]
  set dL1 := (1 / 2 : ℝ) • (Gp_i * Ap - Gm_i * Am)
  set dL2 := (1 / 2 : ℝ) • (Gp_i * Ap + Gm_i * Am) - G0_i * A0
  set S_P := rP + B1P + B2P
  have hSP_nn : 0 ≤ S_P := by dsimp only [S_P]; linarith
  have hdL1_le : frobNorm dL1 ≤ 2 * B1P + 2 * B1G * S_P := by
    rw [hL1]
    have p1 : frobNorm ((G0_i + dGi2) * dA1) ≤ 2 * B1P := by
      rw [Matrix.add_mul]
      have h1 := frobNorm_add_le (G0_i * dA1) (dGi2 * dA1)
      rw [frobNorm_unitary_mul_left G0⁻¹ dA1] at h1
      have h2 := (frobNorm_mul_le dGi2 dA1).trans
        (mul_le_mul (hdGi2_le.trans hB2G1) hdA1_le (frobNorm_nonneg _) zero_le_one)
      linarith only [h1, h2, hdA1_le]
    have p2 : frobNorm (dGi1 * (A0 + dA2)) ≤ 2 * B1G * S_P := by
      have hn : frobNorm (A0 + dA2) ≤ 2 * S_P := by
        have h := frobNorm_add_le A0 dA2; dsimp only [S_P]
        linarith only [h, hP0, hdA2_le, hrP_nn, hB1P_nn, hB2P_nn]
      exact (frobNorm_mul_le dGi1 (A0 + dA2)).trans
        ((mul_le_mul hdGi1_le hn (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    exact (frobNorm_add_le _ _).trans (add_le_add p1 p2)
  have hdL2_le : frobNorm dL2 ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [hL2]
    have q1 : frobNorm (dGi2 * A0) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 A0).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q2 : frobNorm (G0_i * dA2) ≤ B2P := by
      rw [frobNorm_unitary_mul_left G0⁻¹ dA2]; exact hdA2_le
    have q3 : frobNorm (dGi2 * dA2) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 dA2).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hdA2_le, hrP_nn, hB1P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q4 : frobNorm (dGi1 * dA1) ≤ B1G * B1P :=
      (frobNorm_mul_le dGi1 dA1).trans
        (mul_le_mul hdGi1_le hdA1_le (frobNorm_nonneg _) hB1G_nn)
    have u1 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2 + dGi2 * dA2) (dGi1 * dA1)
    have u2 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2) (dGi2 * dA2)
    have u3 := frobNorm_add_le (dGi2 * A0) (G0_i * dA2)
    linarith only [u1, u2, u3, q1, q2, q3, q4]
  have r1 : frobNorm (dL2 * G0.1) ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [frobNorm_unitary_mul_right dL2 G0]; exact hdL2_le
  have r2 : frobNorm ((G0_i * A0) * dG2) ≤ B2G * S_P := by
    rw [Matrix.mul_assoc, frobNorm_unitary_mul_left G0⁻¹ (A0 * dG2)]
    exact (frobNorm_mul_le A0 dG2).trans
      ((mul_le_mul (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn]) hG2
        (frobNorm_nonneg _) hSP_nn).trans_eq (by ring))
  have r3 : frobNorm (dL2 * dG2) ≤ B2P + B1G * B1P + 2 * B2G * S_P :=
    (frobNorm_mul_le dL2 dG2).trans
      ((mul_le_mul hdL2_le (hG2.trans hB2G1) (frobNorm_nonneg _)
        (add_nonneg (add_nonneg hB2P_nn (mul_nonneg hB1G_nn hB1P_nn))
          (mul_nonneg (mul_nonneg zero_le_two hB2G_nn) hSP_nn))).trans_eq (mul_one _))
  have r4 : frobNorm (dL1 * dG1) ≤ 2 * B1G * B1P + 2 * B1G ^ 2 * S_P :=
    (frobNorm_mul_le dL1 dG1).trans
      ((mul_le_mul hdL1_le hG1 (frobNorm_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two hB1P_nn)
          (mul_nonneg (mul_nonneg zero_le_two hB1G_nn) hSP_nn))).trans_eq (by ring))
  have v1 := frobNorm_add_le
    (dL2 * G0.1 + (G0_i * A0) * dG2 + dL2 * dG2) (dL1 * dG1)
  have v2 := frobNorm_add_le (dL2 * G0.1 + (G0_i * A0) * dG2) (dL2 * dG2)
  have v3 := frobNorm_add_le (dL2 * G0.1) ((G0_i * A0) * dG2)
  dsimp only [S_P] at r1 r2 r3 r4
  linarith only [v1, v2, v3, r1, r2, r3, r4]

private lemma normMidTuple_weaken_orp2 {d : ℕ}
    {r c0 c1 c2 cz B c0' c1' c2' cz' B' : ℝ}
    {Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ}
    (hr : 0 ≤ r) (hc0 : c0 ≤ c0') (hc1 : c1 ≤ c1') (hc2 : c2 ≤ c2')
    (hcz : cz ≤ cz') (hc1'_nn : 0 ≤ c1') (hc2'_nn : 0 ≤ c2') (hcz'_nn : 0 ≤ cz')
    (hB : B ≤ B') (h : NormMidTuple_orp2 r c0 c1 c2 cz B Ep Em E0 K) :
    NormMidTuple_orp2 r c0' c1' c2' cz' B' Ep Em E0 K := by
  rcases h with ⟨hK_sk, hK_le, h0, hd1, Z, hZ_tr, hZ_le, hd2⟩
  have hB_nn : 0 ≤ B := (frobNorm_nonneg K).trans hK_le
  have hB2 : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hB_nn hB 2
  refine ⟨hK_sk, hK_le.trans hB,
    h0.trans (mul_le_mul_of_nonneg_right hc0 hr),
    hd1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hr) hB_nn).trans
      (mul_le_mul_of_nonneg_left hB (mul_nonneg hc1'_nn hr))),
    Z, hZ_tr,
    hZ_le.trans ((mul_le_mul_of_nonneg_right hcz (sq_nonneg B)).trans
      (mul_le_mul_of_nonneg_left hB2 hcz'_nn)),
    hd2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hr)
      (sq_nonneg B)).trans (mul_le_mul_of_nonneg_left hB2 (mul_nonneg hc2'_nn hr)))⟩

private lemma midpointBounded_weaken_orp2 {d : ℕ}
    {r0 B1 B2 r0' B1' B2' : ℝ} {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ}
    (hr : r0 ≤ r0') (h1 : B1 ≤ B1') (h2 : B2 ≤ B2')
    (h : MidpointBounded_orp2 r0 B1 B2 Mp Mm M0) :
    MidpointBounded_orp2 r0' B1' B2' Mp Mm M0 :=
  ⟨h.1.trans hr, h.2.1.trans h1, h.2.2.trans h2⟩

private lemma prod_pair_d2_norm_le_orp2 {d : ℕ}
    {r c0 c1 c2 cz BP BQ : ℝ}
    {Pp Pm P0 KP ZP Qp Qm Q0 KQ ZQ : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBP_nn : 0 ≤ BP) (hBQ_nn : 0 ≤ BQ) (hBPQ : BP + BQ ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hKP : frobNorm KP ≤ BP) (hP0 : frobNorm (P0 - 1) ≤ c0 * r)
    (hdP1 : frobNorm ((1 / 2 : ℝ) • (Pp - Pm) - KP) ≤ c1 * r * BP)
    (hZP : frobNorm ZP ≤ cz * BP ^ 2)
    (hdP2 : frobNorm ((1 / 2 : ℝ) • (Pp + Pm) - P0 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) ≤
      c2 * r * BP ^ 2)
    (hKQ : frobNorm KQ ≤ BQ) (hQ0 : frobNorm (Q0 - 1) ≤ c0 * r)
    (hdQ1 : frobNorm ((1 / 2 : ℝ) • (Qp - Qm) - KQ) ≤ c1 * r * BQ)
    (hZQ : frobNorm ZQ ≤ cz * BQ ^ 2)
    (hdQ2 : frobNorm ((1 / 2 : ℝ) • (Qp + Qm) - Q0 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤
      c2 * r * BQ ^ 2) :
    frobNorm ((1 / 2 : ℝ) • (Pp * Qp + Pm * Qm) - P0 * Q0 -
        ((1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
          (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)))) ≤
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * (BP + BQ) ^ 2 := by
  obtain ⟨_, hp2⟩ := prod_pair_midpoint_and_odd_diff_orp2 Pp Pm P0 Qp Qm Q0
  rw [hp2]
  set dA1 := (1 / 2 : ℝ) • (Pp - Pm)
  set dA2 := (1 / 2 : ℝ) • (Pp + Pm) - P0
  set dB1 := (1 / 2 : ℝ) • (Qp - Qm)
  set dB2 := (1 / 2 : ℝ) • (Qp + Qm) - Q0
  have hc1r : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hc2r : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hdA1_b : frobNorm dA1 ≤ 2 * BP := by
    have h := frobNorm_add_le (dA1 - KP) KP; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBP_nn hc1r
    linarith only [h, hdP1, hKP, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BQ := by
    have h := frobNorm_add_le (dB1 - KQ) KQ; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBQ_nn hc1r
    linarith only [h, hdQ1, hKQ, h1]
  have hKP2 : frobNorm ((1 / 2 : ℝ) • (KP ^ 2)) ≤ BP ^ 2 := by
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KP KP).trans
      (mul_le_mul hKP hKP (frobNorm_nonneg _) hBP_nn)).trans_eq (sq BP).symm
    have hnn := frobNorm_nonneg (KP * KP)
    linarith only [hm, hnn]
  have hKQ2 : frobNorm ((1 / 2 : ℝ) • (KQ ^ 2)) ≤ BQ ^ 2 := by
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KQ KQ).trans
      (mul_le_mul hKQ hKQ (frobNorm_nonneg _) hBQ_nn)).trans_eq (sq BQ).symm
    have hnn := frobNorm_nonneg (KQ * KQ)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BP ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP))
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KP ^ 2)) ZP
    have h3 := mul_le_of_le_one_left (sq_nonneg BP) hc2r
    linarith only [h1, h2, hdP2, hKP2, hZP, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BQ ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
      ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KQ ^ 2)) ZQ
    have h3 := mul_le_of_le_one_left (sq_nonneg BQ) hc2r
    linarith only [h1, h2, hdQ2, hKQ2, hZQ, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hBPr : BP ≤ r := by linarith only [hBQ_nn, hBPQ]
    have hBP1 : BP ≤ 1 := hBPr.trans hr1
    have hsq : BP ^ 2 ≤ r := by
      calc BP ^ 2 = BP * BP := sq BP
        _ ≤ 1 * r := mul_le_mul hBP1 hBPr hBP_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hq_id : (1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
        (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)) =
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hq_id]
  have hid : dA2 * Q0 + P0 * dB2 + dA2 * dB2 + dA1 * dB1 -
        (((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ) =
      (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KP) * dB1 + KP * (dB1 - KQ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [hid]
  set B2s := (BP + BQ) ^ 2
  have hB2_le : BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have hAB_le : BP * BQ ≤ B2s := by
    dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn, sq_nonneg BP, sq_nonneg BQ]
  have hsum_sq : BP ^ 2 + BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) +
      frobNorm (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤ c2 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg hc2 hr_nn)
    linarith only [hdP2, hdQ2, hm]
  have s2 : frobNorm (dA2 * (Q0 - 1)) ≤ (cz + 2) * c0 * r * BP ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_b hQ0 (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn (sq_nonneg BP)))).trans_eq (by ring)
  have s4 : frobNorm ((P0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BQ ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hP0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
  have s24 : frobNorm (dA2 * (Q0 - 1)) + frobNorm ((P0 - 1) * dB2) ≤
      (cz + 2) * c0 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
    linarith only [s2, s4, hm]
  have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
  have s6 : frobNorm ((dA1 - KP) * dB1) ≤ 2 * c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdP1 hdB1_b (frobNorm_nonneg _)
        (mul_nonneg (mul_nonneg hc1 hr_nn) hBP_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
  have s7 : frobNorm (KP * (dB1 - KQ)) ≤ c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hKP hdQ1 (frobNorm_nonneg _) hBP_nn)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
  have v1 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
      dA2 * dB2 + (dA1 - KP) * dB1) (KP * (dB1 - KQ))
  have v2 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 + dA2 * dB2)
    ((dA1 - KP) * dB1)
  have v3 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2) (dA2 * dB2)
  have v4 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))) ((P0 - 1) * dB2)
  have v5 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1))
    (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
  have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) (dA2 * (Q0 - 1))
  have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2s =
      c2 * r * B2s + (cz + 2) * c0 * r * B2s + (cz + 2) ^ 2 * r * B2s +
        2 * c1 * r * B2s + c1 * r * B2s := by ring
  rw [halg]
  linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

private lemma four_factor_rails_midpointBounded_orp2 {d : ℕ}
    {r r_loop B1 B2 B3 B4 : ℝ}
    {Ep1 Em1 E01 K1 Ep2 Em2 E02 K2 Ep3 Em3 E03 K3 Ep4 Em4 E04 K4 : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hr_nn : 0 ≤ r) (hr_small : 400 * r ≤ 1)
    (hB_sum : B1 + B2 + B3 + B4 ≤ r)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (h1 : NormMidTuple_orp2 r 2 22 94 0 B1 Ep1 Em1 E01 K1)
    (h2 : NormMidTuple_orp2 r 2 22 94 0 B2 Ep2 Em2 E02 K2)
    (h3 : NormMidTuple_orp2 r 2 22 94 0 B3 Ep3 Em3 E03 K3)
    (h4 : NormMidTuple_orp2 r 2 22 94 0 B4 Ep4 Em4 E04 K4) :
    let B := B1 + B2 + B3 + B4
    let C_K := (K1 + K2) + (K3 + K4)
    NormMidTuple_orp2 r 18 48 285 2 B
      (((Ep1 * Ep2) * (Ep3 * Ep4))) (((Em1 * Em2) * (Em3 * Em4)))
      (((E01 * E02) * (E03 * E04))) C_K ∧
    MidpointBounded_orp2 (18 * r + 2 * r_loop) (frobNorm C_K + 48 * r * B)
      ((1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2)
      ((((Ep1 * Ep2) * (Ep3 * Ep4)) * P_bg.1))
      ((((Em1 * Em2) * (Em3 * Em4)) * P_bg.1))
      ((((E01 * E02) * (E03 * E04)) * P_bg.1)) := by
  have hB1_nn : 0 ≤ B1 := (frobNorm_nonneg K1).trans h1.2.1
  have hB2_nn : 0 ≤ B2 := (frobNorm_nonneg K2).trans h2.2.1
  have hB3_nn : 0 ≤ B3 := (frobNorm_nonneg K3).trans h3.2.1
  have hB4_nn : 0 ≤ B4 := (frobNorm_nonneg K4).trans h4.2.1
  have hr1 : r ≤ 1 := by linarith only [hr_nn, hr_small]
  have h12 : NormMidTuple_orp2 r 6 30 168 1 (B1 + B2)
      (Ep1 * Ep2) (Em1 * Em2) (E01 * E02) (K1 + K2) := by
    have h := normMidTuple_mul_orp2 hr_nn hr1 hB1_nn hB2_nn
      (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h1 h2
    norm_num at h; exact h
  have h34 : NormMidTuple_orp2 r 6 30 168 1 (B3 + B4)
      (Ep3 * Ep4) (Em3 * Em4) (E03 * E04) (K3 + K4) := by
    have h := normMidTuple_mul_orp2 hr_nn hr1 hB3_nn hB4_nn
      (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h3 h4
    norm_num at h; exact h
  have h1234 : NormMidTuple_orp2 r 18 48 285 2 ((B1 + B2) + (B3 + B4))
      ((Ep1 * Ep2) * (Ep3 * Ep4)) ((Em1 * Em2) * (Em3 * Em4))
      ((E01 * E02) * (E03 * E04)) ((K1 + K2) + (K3 + K4)) := by
    have h := normMidTuple_mul_orp2 hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn)
      (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h12 h34
    norm_num at h; exact h
  have hB_eq : (B1 + B2) + (B3 + B4) = B1 + B2 + B3 + B4 := by ring
  rw [hB_eq] at h1234
  refine ⟨h1234, ?_⟩
  set B := B1 + B2 + B3 + B4
  set C_K := (K1 + K2) + (K3 + K4)
  set Ep := (Ep1 * Ep2) * (Ep3 * Ep4)
  set Em := (Em1 * Em2) * (Em3 * Em4)
  set E0 := (E01 * E02) * (E03 * E04)
  have hm0 : frobNorm (E0 * P_bg.1 - 1) ≤ 18 * r + 2 * r_loop := by
    have hid : E0 * P_bg.1 - 1 = (E0 - 1) * P_bg.1 + (P_bg.1 - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have ht := frobNorm_add_le ((E0 - 1) * P_bg.1) (P_bg.1 - 1)
    rw [frobNorm_unitary_mul_right (E0 - 1) P_bg] at ht
    have he0 := h1234.2.2.1
    linarith only [ht, he0, hP_bg]
  have hm1 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1)) ≤
      frobNorm C_K + 48 * r * B := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1) =
        ((1 / 2 : ℝ) • (Ep - Em)) * P_bg.1 := by
      rw [← Matrix.sub_mul, Matrix.smul_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - C_K) C_K
    rw [sub_add_cancel] at ht
    have hd1 := h1234.2.2.2.1
    linarith only [ht, hd1]
  rcases h1 with ⟨_, hK1_le, hE01, hd11, Z1, _, hZ1_le, hd21⟩
  rcases h2 with ⟨_, hK2_le, hE02, hd12, Z2, _, hZ2_le, hd22⟩
  rcases h3 with ⟨_, hK3_le, hE03, hd13, Z3, _, hZ3_le, hd23⟩
  rcases h4 with ⟨_, hK4_le, hE04, hd14, Z4, _, hZ4_le, hd24⟩
  have hZ0 : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} {Bv : ℝ},
      frobNorm Z ≤ 0 * Bv ^ 2 → Z = 0 := fun {Z Bv} h ↦ by
    rw [zero_mul, frobNorm_eq_frob] at h
    exact norm_le_zero_iff.mp h
  rw [hZ0 hZ1_le, add_zero] at hd21
  rw [hZ0 hZ2_le, add_zero] at hd22
  rw [hZ0 hZ3_le, add_zero] at hd23
  rw [hZ0 hZ4_le, add_zero] at hd24
  set ZA := (1 / 2 : ℝ) • (K1 * K2 - K2 * K1)
  have hZA_norm : frobNorm ZA ≤ 2 * B1 * B2 := by
    dsimp only [ZA]
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
    have m1 := (frobNorm_mul_le K1 K2).trans
      (mul_le_mul hK1_le hK2_le (frobNorm_nonneg _) hB1_nn)
    have m2 : frobNorm (K2 * K1) ≤ B1 * B2 :=
      ((frobNorm_mul_le K2 K1).trans
        (mul_le_mul hK2_le hK1_le (frobNorm_nonneg _) hB2_nn)).trans_eq (mul_comm B2 B1)
    have hprod_nn := mul_nonneg hB1_nn hB2_nn
    linarith only [hs, m1, m2, hprod_nn]
  set ZB := (1 / 2 : ℝ) • (K3 * K4 - K4 * K3)
  have hZB_norm : frobNorm ZB ≤ 2 * B3 * B4 := by
    dsimp only [ZB]
    rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
    have m1 := (frobNorm_mul_le K3 K4).trans
      (mul_le_mul hK3_le hK4_le (frobNorm_nonneg _) hB3_nn)
    have m2 : frobNorm (K4 * K3) ≤ B3 * B4 :=
      ((frobNorm_mul_le K4 K3).trans
        (mul_le_mul hK4_le hK3_le (frobNorm_nonneg _) hB4_nn)).trans_eq (mul_comm B4 B3)
    have hprod_nn := mul_nonneg hB3_nn hB4_nn
    linarith only [hs, m1, m2, hprod_nn]
  have hd2_A : frobNorm ((1 / 2 : ℝ) • (Ep1 * Ep2 + Em1 * Em2) - E01 * E02 -
      ((1 / 2 : ℝ) • ((K1 + K2) ^ 2) + ZA)) ≤ 168 * r * (B1 + B2) ^ 2 := by
    have h := prod_pair_d2_norm_le_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
      (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB1_nn hB2_nn (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK1_le hE01 hd11 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd21)
      hK2_le hE02 hd12 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd22)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZA = ZA := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  have hd2_B : frobNorm ((1 / 2 : ℝ) • (Ep3 * Ep4 + Em3 * Em4) - E03 * E04 -
      ((1 / 2 : ℝ) • ((K3 + K4) ^ 2) + ZB)) ≤ 168 * r * (B3 + B4) ^ 2 := by
    have h := prod_pair_d2_norm_le_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
      (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB3_nn hB4_nn (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK3_le hE03 hd13 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd23)
      hK4_le hE04 hd14 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd24)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZB = ZB := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  set Z_tot := ZA + ZB + (1 / 2 : ℝ) • ((K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2))
  have hZA_le_sq : frobNorm ZA ≤ 1 * (B1 + B2) ^ 2 := by
    nlinarith only [hZA_norm, sq_nonneg (B1 - B2)]
  have hZB_le_sq : frobNorm ZB ≤ 1 * (B3 + B4) ^ 2 := by
    nlinarith only [hZB_norm, sq_nonneg (B3 - B4)]
  have hd2_tot : frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 -
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)) ≤ 285 * r * B ^ 2 := by
    have h := prod_pair_d2_norm_le_orp2 (c0 := 6) (c1 := 30) (c2 := 168) (cz := 1)
      (ZP := ZA) (ZQ := ZB)
      hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn) (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      h12.2.1 h12.2.2.1 h12.2.2.2.1 hZA_le_sq hd2_A
      h34.2.1 h34.2.2.1 h34.2.2.2.1 hZB_le_sq hd2_B
    simpa only [hB_eq,
      show (168 + (1 + 2) * 6 + 3 * 30 + (1 + 2) ^ 2 : ℝ) = 285 by norm_num] using h
  have hcomm_CK : (K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2) =
      (K1 + K2) * C_K - C_K * (K1 + K2) := by
    dsimp only [C_K]
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hZ_tot_norm : frobNorm Z_tot ≤ B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) := by
    dsimp only [Z_tot]
    rw [hcomm_CK]
    have hc_le : frobNorm ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2))) ≤
        2 * (B1 + B2) * frobNorm C_K := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le ((K1 + K2) * C_K) (C_K * (K1 + K2))
      have h12_k := h12.2.1
      have m1 := (frobNorm_mul_le (K1 + K2) C_K).trans
        (mul_le_mul_of_nonneg_right h12_k (frobNorm_nonneg C_K))
      have m2 : frobNorm (C_K * (K1 + K2)) ≤ (B1 + B2) * frobNorm C_K :=
        ((frobNorm_mul_le C_K (K1 + K2)).trans
          (mul_le_mul_of_nonneg_left h12_k (frobNorm_nonneg C_K))).trans_eq (mul_comm _ _)
      have hprod_nn := mul_nonneg (add_nonneg hB1_nn hB2_nn) (frobNorm_nonneg C_K)
      linarith only [hs, m1, m2, hprod_nn]
    have t1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2)))
    have t2 := frobNorm_add_le ZA ZB
    have hCK_nn := frobNorm_nonneg C_K
    dsimp only [B]
    nlinarith only [t1, t2, hZA_norm, hZB_norm, hc_le, hB1_nn, hB2_nn, hB3_nn, hB4_nn, hCK_nn]
  have hm2 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1) ≤
      (1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2 := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 =
        ((1 / 2 : ℝ) • (Ep + Em) - E0) * P_bg.1 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ (1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        sq C_K, sq (frobNorm C_K)]
      exact mul_le_mul_of_nonneg_left (frobNorm_mul_le C_K C_K) (by norm_num)
    have u1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot))
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)
    rw [sub_add_cancel] at u1
    have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z_tot
    linarith only [u1, u2, hd2_tot, hCK2_le, hZ_tot_norm]
  exact ⟨hm0, hm1, hm2⟩

private lemma log_prob_integral_midpoint_ge_neg_sup_orp2
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ap Am A0 : Ω → ℝ} {M : ℝ}
    (hAp_c : Continuous Ap) (hAm_c : Continuous Am) (hA0_c : Continuous A0)
    (hpt : ∀ w : Ω, A0 w - (Ap w + Am w) / 2 ≤ M) :
    (Real.log (∫ w : Ω, Real.exp (Ap w) ∂μ) +
        Real.log (∫ w : Ω, Real.exp (Am w) ∂μ)) / 2 -
      Real.log (∫ w : Ω, Real.exp (A0 w) ∂μ) ≥ -M := by
  have hint : ∀ {g : Ω → ℝ}, Continuous g → Integrable (fun w ↦ Real.exp (g w)) μ :=
    fun {g} hg ↦ (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set Ip := ∫ w : Ω, Real.exp (Ap w) ∂μ
  set Im := ∫ w : Ω, Real.exp (Am w) ∂μ
  set I0 := ∫ w : Ω, Real.exp (A0 w) ∂μ
  have hIp : 0 < Ip := integral_exp_pos (hint hAp_c)
  have hIm : 0 < Im := integral_exp_pos (hint hAm_c)
  have hI0 : 0 < I0 := integral_exp_pos (hint hA0_c)
  set c : ℝ := Real.sqrt (Im / Ip)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIm hIp)
  have hc_sq : c ^ 2 = Im / Ip := Real.sq_sqrt (div_nonneg hIm.le hIp.le)
  have hgm_int : Integrable (fun w : Ω ↦ Real.exp ((Ap w + Am w) / 2)) μ :=
    hint ((hAp_c.add hAm_c).div_const 2)
  have hcs_pt : ∀ w : Ω,
      Real.exp ((Ap w + Am w) / 2) ≤
        (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w) := fun w ↦ by
    set fp := Real.exp (Ap w / 2)
    set fm := Real.exp (Am w / 2)
    have hprod : Real.exp ((Ap w + Am w) / 2) = fp * fm := by
      dsimp only [fp, fm]; rw [← Real.exp_add]; congr 1; ring
    have hfp2 : Real.exp (Ap w) = fp ^ 2 := by
      dsimp only [fp]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hfm2 : Real.exp (Am w) = fm ^ 2 := by
      dsimp only [fm]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hprod, hfp2, hfm2]
    have hsq_nn : 0 ≤ (c * fp - fm) ^ 2 := sq_nonneg _
    have hdiv := div_nonneg hsq_nn (mul_pos zero_lt_two hc_pos).le
    have halg : ((c * fp - fm) ^ 2) / (2 * c) =
        (c / 2) * fp ^ 2 + (1 / (2 * c)) * fm ^ 2 - fp * fm := by
      field_simp [hc_pos.ne']; ring
    linarith
  have hrhs_int : Integrable
      (fun w : Ω ↦ (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w)) μ :=
    ((hint hAp_c).const_mul (c / 2)).add ((hint hAm_c).const_mul (1 / (2 * c)))
  have hcs_int := integral_mono hgm_int hrhs_int hcs_pt
  rw [integral_add ((hint hAp_c).const_mul _) ((hint hAm_c).const_mul _),
    integral_const_mul, integral_const_mul] at hcs_int
  have hgm_eval : (c / 2) * Ip + (1 / (2 * c)) * Im = Real.sqrt (Ip * Im) := by
    have h1 : (c / 2) * Ip + (1 / (2 * c)) * Im = ((c ^ 2 * Ip + Im) / (2 * c)) := by
      field_simp [hc_pos.ne']
    rw [h1, hc_sq]
    have h2 : (Im / Ip * Ip + Im) / (2 * c) = Im / c := by
      field_simp [hIp.ne', hc_pos.ne']; ring
    rw [h2]
    have hsq_eq : (Im / c) ^ 2 = Ip * Im := by
      rw [div_pow, hc_sq]; field_simp [hIp.ne', hIm.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_pos hIm hc_pos).le]
  rw [hgm_eval] at hcs_int
  have hI0_le : I0 ≤ Real.exp M * Real.sqrt (Ip * Im) := by
    have hpt0 : ∀ w : Ω, Real.exp (A0 w) ≤ Real.exp M * Real.exp ((Ap w + Am w) / 2) :=
      fun w ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hpt w])
    exact (integral_mono (hint hA0_c) (hgm_int.const_mul (Real.exp M)) hpt0).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs_int (Real.exp_pos M).le)
  have hlog_le := Real.log_le_log hI0 hI0_le
  rw [Real.log_mul (Real.exp_pos M).ne' (Real.sqrt_pos.mpr (mul_pos hIp hIm)).ne',
    Real.log_exp, Real.log_sqrt (mul_pos hIp hIm).le,
    Real.log_mul hIp.ne' hIm.ne'] at hlog_le
  linarith



private lemma extendTreeOne_mem_tree_orp2 {G_grp : Type*} [One G_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G_grp) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    extendTreeOne W e = 1 := by
  unfold extendTreeOne
  rw [dite_eq_right (not_not.mpr he)]

private def pqPairOfNe_orp2 {μ ν : Fin 4} (hne : μ ≠ ν) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩


private lemma condStepSite_blockSite4D_false_orp2 {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    congr 1; funext ρ
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_orp x (hb rfl)

private lemma mem_blockPlaqFinset_orp2 {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ((blockSite4D (Nf := Nf) x ξ, pq) : Plaquette4D Nf) ∈ blockPlaqFinset hNf x := by
  unfold blockPlaqFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

private lemma mem_blockLinkFinset_orp2 {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSite4D (Nf := Nf) x ξ, μ) : Link4D Nf) ∈ blockLinkFinset hNf x := by
  unfold blockLinkFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

private def covOrientedCurl_orp2 {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  let e1 : Link4D Nf := (y, μ)
  let e2 : Link4D Nf := (shiftSite4D y μ, ν)
  let e3 : Link4D Nf := (shiftSite4D y ν, μ)
  let e4 : Link4D Nf := (y, ν)
  let P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
  let P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
  let P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
  (P1.1 * Hf e1 * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P2.1 * Hf e2 * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
    (P2.1 * (-Hf e3) * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P3.1 * (-Hf e4) * ((P3⁻¹ : unitaryGroup (Fin d) ℂ).1))

private def covPlaqCurl_orp2 {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D Nf) : Matrix (Fin d) (Fin d) ℂ :=
  covOrientedCurl_orp2 V_u Hf p.1 p.2.1.1 p.2.1.2

private lemma frobNorm_covOrientedCurl_eq_orp2 {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    frobNorm (covOrientedCurl_orp2 V_u Hf y μ ν) =
      frobNorm (covPlaqCurl_orp2 V_u Hf (y, pqPairOfNe_orp2 hne)) := by
  unfold pqPairOfNe_orp2
  by_cases h : μ < ν
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    unfold covPlaqCurl_orp2 covOrientedCurl_orp2
    dsimp only
    set V1 := V_u (y, μ)
    set V2 := V_u (shiftSite4D y μ, ν)
    set V3 := V_u (shiftSite4D y ν, μ)
    set V4 := V_u (y, ν)
    set Q : unitaryGroup (Fin d) ℂ := V4 * V3 * V2⁻¹ * V1⁻¹
    have hconj_mul : ∀ (g u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ),
        g.1 * (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) *
          ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        (g * u).1 * A * (((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1) := fun g u A ↦ by
      have hi : ((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1 =
          ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) * ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) :=
        congrArg Subtype.val (_root_.mul_inv_rev g u)
      rw [hi]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    have g1 : Q * (1 * V1) = ((1 * V4) * V3) * V2⁻¹ := by dsimp only [Q]; group
    have g2 : Q * ((1 * V1) * V2) = (1 * V4) * V3 := by dsimp only [Q]; group
    have g3 : Q * (((1 * V1) * V2) * V3⁻¹) = 1 * V4 := by dsimp only [Q]; group
    set L_mat := ((1 * V1).1 * Hf (y, μ) * (((1 * V1)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V1) * V2).1 * Hf (shiftSite4D y μ, ν) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V1) * V2).1 * (-Hf (shiftSite4D y ν, μ)) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V1) * V2) * V3⁻¹).1 * (-Hf (y, ν)) *
          (((((1 * V1) * V2) * V3⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    set R_mat := ((1 * V4).1 * Hf (y, ν) * (((1 * V4)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V4) * V3).1 * Hf (shiftSite4D y ν, μ) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V4) * V3).1 * (-Hf (shiftSite4D y μ, ν)) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V4) * V3) * V2⁻¹).1 * (-Hf (y, μ)) *
          (((((1 * V4) * V3) * V2⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    have hrel : R_mat = -(Q.1 * L_mat * ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1)) := by
      dsimp only [L_mat, R_mat]
      simp only [Matrix.mul_add, Matrix.add_mul, hconj_mul, g1, g2, g3,
        Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [hrel, frobNorm_neg, frobNorm_unitary_conj_orp2]

private lemma intraNonTree_sum_sq_le_survCovPlaq_orp2 {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {H_del : Finset (Site4D Nc)}
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    {x : Site4D Nc} (hx : x ∉ H_del) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
      224 * (∑ q ∈ survCellPlaqs hNf H_del x, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) := by
  set S_blk : ℝ := ∑ q ∈ survCellPlaqs hNf H_del x, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2
  have hS_nn : 0 ≤ S_blk := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set sS : ℝ := Real.sqrt S_blk
  have hsS_sq : sS ^ 2 = S_blk := Real.sq_sqrt hS_nn
  have hstep : ∀ {ξ : Fin 4 → Bool} {μ ν : Fin 4},
      ξ μ = false → μ < ν → (∀ ρ : Fin 4, ν < ρ → ξ ρ = false) →
      let ξ' := Function.update ξ ν false
      (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
      frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
          Hf (blockSite4D (Nf := Nf) x ξ', μ)) ≤ sS := by
    intro ξ μ ν hξμ hμν habove ξ'
    have hne : μ ≠ ν := ne_of_lt hμν
    have hξ'μ : ξ' μ = false := by simp [ξ', hne, hξμ]
    have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := fun ρ hνρ ↦ by
      rcases eq_or_lt_of_le hνρ with rfl | hlt
      · simp [ξ']
      · simp [ξ', ne_of_gt hlt, habove ρ hlt]
    refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
    by_cases hξν : ξ ν = true
    · set q : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩)
      have hq_mem : q ∈ survCellPlaqs hNf H_del x :=
        intra_plaq_mem_survCellPlaqs_orp hNf hx hμν hξ'μ (htail' ν le_rfl)
      have he4_tr : (blockSite4D (Nf := Nf) x ξ', ν) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
        mem_treeLinkFinset_of_tail_false x htail'
      have hsh_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
          blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
        shiftSite4D_blockSite4D_false_orp x hξ'μ
      have he2_tr : (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) ∈
          treeLinkFinset (Nc := Nc) (Nf := Nf) := by
        rw [hsh_μ]
        refine mem_treeLinkFinset_of_tail_false x fun ρ hνρ ↦ ?_
        have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
        simp [hρμ, htail' ρ hνρ]
      have hsh_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
          blockSite4D (Nf := Nf) x ξ := by
        rw [shiftSite4D_blockSite4D_false_orp x (by simp [ξ'])]
        congr 1; funext ρ
        by_cases h : ρ = ν
        · subst h; simp [ξ', hξν]
        · simp [ξ', h]
      have hcurl_eq : frobNorm (covPlaqCurl_orp2 V_u Hf q) =
          frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
            Hf (blockSite4D (Nf := Nf) x ξ', μ)) := by
        unfold covPlaqCurl_orp2 covOrientedCurl_orp2
        dsimp only [q]
        rw [hV_tr _ he2_tr, hH_tr _ he2_tr, hH_tr _ he4_tr, hsh_ν, mul_one, one_mul]
        set V1 := V_u (blockSite4D (Nf := Nf) x ξ', μ)
        have h0a : V1.1 * (0 : Matrix (Fin d) (Fin d) ℂ) *
            ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [Matrix.mul_zero, Matrix.zero_mul]
        have h0b : (V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹).1 *
            (-0 : Matrix (Fin d) (Fin d) ℂ) *
            (((V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹)⁻¹ :
              unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [neg_zero, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0a, h0b, add_zero, add_zero]
        have hsub : V1.1 * Hf (blockSite4D (Nf := Nf) x ξ', μ) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            V1.1 * (-Hf (blockSite4D (Nf := Nf) x ξ, μ)) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            V1.1 * (-(Hf (blockSite4D (Nf := Nf) x ξ, μ) -
              Hf (blockSite4D (Nf := Nf) x ξ', μ))) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hsub, frobNorm_unitary_conj_orp2, frobNorm_neg]
      rw [← hcurl_eq]
      dsimp only [sS, S_blk]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum
          (f := fun p : Plaquette4D Nf ↦ frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hq_mem)
    · have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
      have hξ'_eq : ξ' = ξ := by
        funext ρ
        by_cases h : ρ = ν
        · subst h; simp only [ξ', Function.update_self, hξν_f]
        · simp only [ξ', Function.update_of_ne h]
      rw [hξ'_eq, sub_self, frobNorm_zero]
      exact Real.sqrt_nonneg S_blk
  have hpt_ξ : ∀ ξ : Fin 4 → Bool,
      (∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
        14 * S_blk := fun ξ ↦ by
    have h3 : (if ξ 3 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 3)) ^ 2 else 0) =
        0 := by
      by_cases h : ξ 3 = false
      · rw [ite_true_orp2 _ h]
        have hz : Hf (blockSite4D (Nf := Nf) x ξ, 3) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ <;> first | exact absurd hρ (by decide) | exact h)
        rw [hz, frobNorm_zero, zero_pow two_ne_zero]
      · exact ite_false_orp2 _ h _ _
    have h2 : (if ξ 2 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 2)) ^ 2 else 0) ≤
        S_blk := by
      by_cases h : ξ 2 = false
      · rw [ite_true_orp2 _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 2) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ <;>
              first | exact absurd hρ (by decide) | exact h3μ | exact h3t 3 le_rfl)
        rw [hz, sub_zero] at hb3
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hb3 2).trans_eq hsS_sq
      · rw [ite_false_orp2 _ h]; exact hS_nn
    have h1 : (if ξ 1 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ^ 2 else 0) ≤
        4 * S_blk := by
      by_cases h : ξ 1 = false
      · rw [ite_true_orp2 _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ3 2 false), 1) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact h2μ
            · exact h2t 2 le_rfl
            · exact h2t 3 (by decide))
        rw [hz, sub_zero] at hb2
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ≤ 2 * sS := by
          have ht := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 1) - Hf (blockSite4D (Nf := Nf) x ξ3, 1))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 1))
          rw [sub_add_cancel] at ht
          linarith only [ht, hb3, hb2]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_orp2 _ h]; exact mul_nonneg (by norm_num) hS_nn
    have h0 : (if ξ 0 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ^ 2 else 0) ≤
        9 * S_blk := by
      by_cases h : ξ 0 = false
      · rw [ite_true_orp2 _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        let ξ2 := Function.update ξ3 2 false
        obtain ⟨⟨h1μ, h1t⟩, hb1⟩ := hstep (ξ := ξ2) h2μ (ν := 1) (by decide)
          (fun ρ hρ ↦ h2t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ2 1 false), 0) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ _ ↦ by
            fin_cases ρ
            · exact h1μ
            · exact h1t 1 le_rfl
            · exact h1t 2 (by decide)
            · exact h1t 3 (by decide))
        rw [hz, sub_zero] at hb1
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ≤ 3 * sS := by
          have t1 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 0) - Hf (blockSite4D (Nf := Nf) x ξ3, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0))
          rw [sub_add_cancel] at t1
          have t2 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0) - Hf (blockSite4D (Nf := Nf) x ξ2, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ2, 0))
          rw [sub_add_cancel] at t2
          linarith only [t1, t2, hb3, hb2, hb1]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_orp2 _ h]; exact mul_nonneg (by norm_num) hS_nn
    rw [Fin.sum_univ_four]
    linarith only [h0, h1, h2, h3]
  have hcard16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  calc (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0)
      ≤ ∑ _ξ : Fin 4 → Bool, 14 * S_blk := Finset.sum_le_sum fun ξ _ ↦ hpt_ξ ξ
    _ = 224 * S_blk := by
        simp only [Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]; ring

private def twoCellSurvPlaqRms_orp2 {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (H_del : Finset (Site4D Nc))
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ q ∈ survCellPlaqs hNf H_del ℓ.1, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) +
    (∑ q ∈ survCellPlaqs hNf H_del (shiftSite4D ℓ.1 ℓ.2),
      frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2))

private def twoCellLinkRms_orp2 {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
    (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2))

private lemma twoCellSurvRms_sum_sq_le_orp2 {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (H_del : Finset (Site4D Nc))
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) :
    (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        (twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ) ^ 2) ≤
      8 * (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2) ∧
    (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ, (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2) ≤
      8 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  have hshift_bij : ∀ (μ : Fin 4) (f : Site4D Nc → ℝ),
      (∑ z : Site4D Nc, f (shiftSite4D z μ)) = ∑ z : Site4D Nc, f z := fun μ f ↦ by
    let eqv : Site4D Nc ≃ Site4D Nc :=
      { toFun := fun z ↦ shiftSite4D z μ
        invFun := fun z ↦ Function.update z μ (z μ - 1)
        left_inv := fun z ↦ by
          funext ρ; by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun z ↦ by
          funext ρ; by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv f
  have hc4 : Fintype.card (Fin 4) = 4 := by decide
  have hplaq_part : (∑ z : Site4D Nc,
        ∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) =
      ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2 := by
    have hpt : ∀ z : Site4D Nc,
        (∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) =
        ∑ q ∈ blockPlaqFinset hNf z,
          if q ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2
          else 0 := fun z ↦ by
      unfold survCellPlaqs
      rw [← blockPlaqFinset_eq_cellPlaqFinset_orp hNf z, Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [Finset.mem_compl]
    simp_rw [hpt]
    have hfib : (∑ z : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf z,
          if q ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2
          else 0) =
        ∑ p : Plaquette4D Nf,
          if p ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2
          else 0 := by
      unfold blockPlaqFinset
      exact Finset.sum_fiberwise_of_maps_to
        (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
        (fun _ _ ↦ Finset.mem_univ _) _
    rw [hfib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hlink_part : (∑ z : Site4D Nc,
        ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2) =
      ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 := by
    unfold blockLinkFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun e : Link4D Nf ↦ ((blockSiteEquiv hNf).symm e.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun e ↦ frobNorm (Hf e) ^ 2)
  refine ⟨?_, ?_⟩
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
    have hpt : ∀ ℓ : Link4D Nc, (twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ) ^ 2 =
        (∑ q ∈ survCellPlaqs hNf H_del ℓ.1, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) +
          (∑ q ∈ survCellPlaqs hNf H_del (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦
        ∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2),
      hplaq_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]; ring
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
    have hpt : ∀ ℓ : Link4D Nc, (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2 =
        (∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
          (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦ ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2),
      hlink_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]; ring

private lemma blockFibreFields_basic_orp2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    let m := blockFibreLieDim L
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    (∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (x + y) e =
        blockFibreLieField L Nc Nf x e + blockFibreLieField L Nc Nf y e) ∧
    (∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (c • x) e = c • blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreLieField L Nc Nf x e)ᴴ = -blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → blockFibreLieField L Nc Nf x e = 0) ∧
    (∀ (v : Fin (K * m) → ℝ),
      (∑ e : Link4D Nf, frobNorm (blockFibreLieField L Nc Nf v e) ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2) := by
  intro m K
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent H hCl); omega
  have he_add : ∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (x + y) e =
        blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf y e := fun x y e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  have he_smul : ∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (c • x) e =
        c • blockFibreEuclField L Nc Nf x e := fun c x e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  refine ⟨fun x y e ↦ by unfold blockFibreLieField; rw [he_add, map_add]; rfl,
    fun c x e ↦ by unfold blockFibreLieField; rw [he_smul, map_smul]; rfl,
    fun x e ↦ lieTangent_skew (chartToLie H hCl _).2,
    fun x e he ↦ by
      unfold blockFibreLieField blockFibreEuclField
      rw [extendTreeZero_mem_tree _ he, map_zero]; rfl,
    fun v ↦ ?_⟩
  have hpt : ∀ e : Link4D Nf,
      frobNorm (blockFibreLieField L Nc Nf v e) = ‖blockFibreEuclField L Nc Nf v e‖ :=
    fun e ↦ frobNorm_chartToLie H hCl _
  simp_rw [hpt]
  unfold blockFibreEuclField
  rw [sum_norm_sq_extendTreeZero]
  unfold nonTreeVecToEucl
  rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
    (fun k ↦ ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2)]
  have hpt_k : ∀ k : Fin K,
      ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 = ∑ j : Fin m, (coordBlockSlice v k j) ^ 2 :=
    fun k ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (coordBlockSlice v k))
  simp_rw [hpt_k, ← Fintype.sum_prod_type']
  let pairEqv : Fin K × Fin m ≃ Fin (K * m) :=
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
        have hk : p.1.1 + 1 ≤ K := p.1.2
        have hj : p.2.1 < m := p.2.2
        have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
  exact Equiv.sum_comp pairEqv (fun idx ↦ (v idx) ^ 2)

private lemma link_normMidTuple_fwd_inv_orp2 {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ)) {Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (Up e).1.1 = Ep * (P * V_u e).1 ∧
        P.1 * (Um e).1.1 = Em * (P * V_u e).1 ∧
        P.1 * (U0 e).1.1 = E0 * (P * V_u e).1 ∧
        NormMidTuple_orp2 r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          ((P * V_u e).1 * Hf e * (((P * V_u e)⁻¹ : unitaryGroup (Fin d) ℂ).1))) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * ((Up e)⁻¹).1.1 = Ep * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((Um e)⁻¹).1.1 = Em * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((U0 e)⁻¹).1.1 = E0 * (P * (V_u e)⁻¹).1 ∧
        NormMidTuple_orp2 r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          (P.1 * (-Hf e) * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1))) := by
  intro V_u r
  have hr10 : r ≤ 1 / 10 := by dsimp only [r]; linarith only [hr_le]
  refine ⟨fun P e ↦ ?_, fun P e ↦ ?_⟩
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_fwd_orp2 P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).1]; exact hp
    · rw [(hUm_val e).1]; exact hm
    · rw [(hU0_val e).1]; exact h0
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_inv_orp2 P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).2]; exact hp
    · rw [(hUm_val e).2]; exact hm
    · rw [(hU0_val e).2]; exact h0

private lemma lassoPlaq_midpointBounded_orp2 {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    {H_del : Finset (Site4D Nc)}
    {ℓ : Link4D Nc} (hz0 : ℓ.1 ∉ H_del) (hz1 : shiftSite4D ℓ.1 ℓ.2 ∉ H_del)
    (hplaq_cell : ∀ p ∈ survCellPlaqs hNf H_del ℓ.1,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    let K_ℓ := twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_orp2 hNf Hf ℓ
    10 * H_ℓ ≤ r ∧
    K_ℓ ≤ r ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ) ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple_orp2 r 2 22 94 0 H_ℓ Ep Em E0 K_s) ∧
    (∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple_orp2 r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2) ∧
    (∀ (ξ' : Fin 4 → Bool) {ν : Fin 4}, ℓ.2 ≠ ν → ξ' ν = false →
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded_orp2 (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1)) := by
  intro V_u r K_ℓ H_ℓ
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_orp2 H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  have hH_link_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms_orp2]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_orp2 hNf ℓ.1 ξ ν))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_link_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
    fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms_orp2]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (mem_blockLinkFinset_orp2 hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
  have hH_intra_z : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ 15 * K_ℓ := fun ξ {ν} hξν ↦ by
    have h1 := intraNonTree_sum_sq_le_survCovPlaq_orp2 hNf hV_tree hH_tree hz0
    have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
        ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0 := by
      have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
          ∑ ρ : Fin 4,
            if ξ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2
            else 0 := by
        have h := Finset.single_le_sum
          (f := fun ρ : Fin 4 ↦
            if ξ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2 else 0)
          (fun ρ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ν)
        rwa [ite_true_orp2 _ hξν] at h
      exact ha1.trans (Finset.single_le_sum
        (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0)
        (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
          split_ifs <;> positivity)
        (Finset.mem_univ ξ))
    have hK_sq : (∑ q ∈ survCellPlaqs hNf H_del ℓ.1, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) ≤
        K_ℓ ^ 2 := by
      dsimp only [K_ℓ, twoCellSurvPlaqRms_orp2]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤ (15 * K_ℓ) ^ 2 := by
      nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
    exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have hH_intra_z1 : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ 15 * K_ℓ :=
    fun ξ {ν} hξν ↦ by
      have h1 := intraNonTree_sum_sq_le_survCovPlaq_orp2 hNf hV_tree hH_tree hz1
      have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0 := by
        have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
            ∑ ρ : Fin 4,
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0 := by
          have h := Finset.single_le_sum
            (f := fun ρ : Fin 4 ↦
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0)
            (fun ρ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ν)
          rwa [ite_true_orp2 _ hξν] at h
        exact ha1.trans (Finset.single_le_sum
          (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0)
          (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
            split_ifs <;> positivity)
          (Finset.mem_univ ξ))
      have hK_sq : (∑ q ∈ survCellPlaqs hNf H_del (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) ≤ K_ℓ ^ 2 := by
        dsimp only [K_ℓ, twoCellSurvPlaqRms_orp2]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl
      have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          (15 * K_ℓ) ^ 2 := by nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
      exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have h10H_le_r : 10 * H_ℓ ≤ r := by
    have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
      let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
        have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 := fun w ↦ by
      calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
          ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
        _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 64 * r_sf_m ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
    have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      dsimp only [H_ℓ, twoCellLinkRms_orp2]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hK_ℓ_le_r : K_ℓ ≤ r := by
    have hcov_le : ∀ q : Plaquette4D Nf, frobNorm (covPlaqCurl_orp2 V_u Hf q) ≤ 4 * r_sf_m :=
      fun q ↦ by
        unfold covPlaqCurl_orp2 covOrientedCurl_orp2
        dsimp only
        have t1 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
              (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            ((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1) +
            (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
              (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        have t2 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
            (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
        have t3 := frobNorm_add_le
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
          ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
            (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        simp only [frobNorm_unitary_conj_orp2, frobNorm_neg] at t2 t3
        have b1 := hHf_le_r (q.1, q.2.1.1)
        have b2 := hHf_le_r (shiftSite4D q.1 q.2.1.1, q.2.1.2)
        have b3 := hHf_le_r (shiftSite4D q.1 q.2.1.2, q.2.1.1)
        have b4 := hHf_le_r (q.1, q.2.1.2)
        linarith only [t1, t2, t3, b1, b2, b3, b4]
    have hcard_pl : ∀ w : Site4D Nc, (blockPlaqFinset hNf w).card ≤ 96 := fun w ↦ by
      let f : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → Plaquette4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockPlaqFinset hNf w ⊆ Finset.univ.image f := fun q hq ↦ by
        have hw : ((blockSiteEquiv hNf).symm q.1).1 = w := (Finset.mem_filter.mp hq).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm q.1).2 = q.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply q.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 :=
        by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ q ∈ survCellPlaqs hNf H_del w, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) ≤
          96 * (4 * r_sf_m) ^ 2 := fun w ↦ by
      have hsub_surv : survCellPlaqs hNf H_del w ⊆ blockPlaqFinset hNf w := by
        unfold survCellPlaqs; rw [← blockPlaqFinset_eq_cellPlaqFinset_orp hNf w]
        exact Finset.filter_subset _ _
      calc (∑ q ∈ survCellPlaqs hNf H_del w, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2)
          ≤ ∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_surv (fun _ _ _ ↦ sq_nonneg _)
        _
          ≤ ∑ _q ∈ blockPlaqFinset hNf w, (4 * r_sf_m) ^ 2 :=
            Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hcov_le q) 2
        _ = ((blockPlaqFinset hNf w).card : ℝ) * (4 * r_sf_m) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (4 * r_sf_m) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pl w) (sq_nonneg _)
    have hsq : K_ℓ ^ 2 ≤ r ^ 2 := by
      dsimp only [K_ℓ, twoCellSurvPlaqRms_orp2]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hcond_inv : ∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple_orp2 r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
    fun P y_s ν b hb_le ↦ by
      cases b
      · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
          normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hH_nn
            (normMidTuple_one_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
              (mul_nonneg zero_le_two hr_nn))⟩ <;>
        · simp [condStepHol]
      · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
        exact ⟨Ep, Em, E0, _, hp, hm, h0,
          normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
  have hG5_bounds : ∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple_orp2 r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 :=
    fun Gp Gm G0 G_bg ⟨Ep, Em, E0, KG, hgp, hgm, hg0, hnt⟩ ↦ by
      rcases hnt with ⟨_, hKG, _, hd1, ZG, _, hZG, hd2⟩
      have h1 : (1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1) = ((1 / 2 : ℝ) • (Ep - Em)) * G_bg.1 := by
        rw [hgp, hgm, ← Matrix.sub_mul, Matrix.smul_mul]
      have h2 : (1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1 =
          ((1 / 2 : ℝ) • (Ep + Em) - E0) * G_bg.1 := by
        rw [hgp, hgm, hg0, ← Matrix.add_mul, ← Matrix.smul_mul, ← Matrix.sub_mul]
      rw [h1, h2, frobNorm_unitary_mul_right _ G_bg, frobNorm_unitary_mul_right _ G_bg]
      have h5H_nn : 0 ≤ 5 * H_ℓ := mul_nonneg (by norm_num) hH_nn
      refine ⟨?_, ?_⟩
      · have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - KG) KG
        rw [sub_add_cancel] at ht
        have h92 : 92 * r * (5 * H_ℓ) ≤ 5 * H_ℓ :=
          mul_le_of_le_one_left h5H_nn (by dsimp only [r] at *; linarith only [hr_le])
        linarith only [ht, hd1, hKG, h92]
      · have hKG2 : frobNorm ((1 / 2 : ℝ) • (KG ^ 2)) ≤ (5 * H_ℓ) ^ 2 := by
          rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
          have hm := ((frobNorm_mul_le KG KG).trans
            (mul_le_mul hKG hKG (frobNorm_nonneg _) h5H_nn)).trans_eq
              (by ring : (5 * H_ℓ) * (5 * H_ℓ) = (5 * H_ℓ) ^ 2)
          have hnn := frobNorm_nonneg (KG * KG)
          linarith only [hm, hnn]
        have u1 := frobNorm_add_le
          ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (KG ^ 2) + ZG))
          ((1 / 2 : ℝ) • (KG ^ 2) + ZG)
        rw [sub_add_cancel] at u1
        have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (KG ^ 2)) ZG
        have h517 : 517 * r * (5 * H_ℓ) ^ 2 ≤ (5 * H_ℓ) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (by dsimp only [r] at *; linarith only [hr_le])
        nlinarith only [u1, u2, hd2, hKG2, hZG, h517, sq_nonneg H_ℓ]
  have hlasso_plaq_mb :
      ∀ (ξ' : Fin 4 → Bool) {ν : Fin 4} (hne : ℓ.2 ≠ ν) (hξ'ν : ξ' ν = false),
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded_orp2 (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1) :=
    fun ξ' {ν} hne hξ'ν ↦ by
      set μ := ℓ.2
      set y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      set e1 : Link4D Nf := (y', μ)
      set e2 : Link4D Nf := (shiftSite4D y' μ, ν)
      set e3 : Link4D Nf := (shiftSite4D y' ν, μ)
      set e4 : Link4D Nf := (y', ν)
      obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
      set P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
      set P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
      obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
      set P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
      obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
      set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
      have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
          P1.1 * (Uv e2).1.1 = E2v * P2.1 →
          P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
          P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
          (orientedPlaqHol4D Uv y' μ ν).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
        fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
          rw [Matrix.one_mul] at g1
          change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
          calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
              = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                  rw [g1, Matrix.mul_assoc E1v P1.1]
            _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                  rw [g2]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                  rw [g3]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                  rw [g4]; simp only [Matrix.mul_assoc]
      have hP_bg_eq : P_bg = (orientedPlaqHol4D V_bg y' μ ν).1 := by
        dsimp only [P_bg, P3, P2, P1, orientedPlaqHol4D, V_u, e1, e2, e3, e4]
        rw [one_mul]; rfl
      have hmem_pq : (y', pqPairOfNe_orp2 hne) ∈ survCellPlaqs hNf H_del ℓ.1 := by
          unfold pqPairOfNe_orp2
          cases hξμ : ξ' μ
          · by_cases hlt : μ < ν
            · rw [dite_eq_left hlt]; exact intra_plaq_mem_survCellPlaqs_orp hNf hz0 hlt hξμ hξ'ν
            · rw [dite_eq_right hlt]
              exact intra_plaq_mem_survCellPlaqs_orp hNf hz0
                (lt_of_le_of_ne (not_lt.mp hlt) hne.symm) hξ'ν hξμ
          · have hm := domino_plaq_mem_survCellPlaqs_orp hNf hz0 hz1 hξμ hξ'ν hne
            by_cases hlt : μ < ν <;> [ (rw [dite_eq_left hlt]; rwa [orp_dite_pos hlt] at hm) ;
              (rw [dite_eq_right hlt]; rwa [orp_dite_neg hlt] at hm) ]
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_plaq := by
        rw [hP_bg_eq]
        by_cases hlt : μ < ν
        · have hpq_eq : pqPairOfNe_orp2 hne = ⟨(μ, ν), hlt⟩ := by
            unfold pqPairOfNe_orp2; exact dite_eq_left hlt
          rw [hpq_eq] at hmem_pq
          exact hplaq_cell (y', ⟨(μ, ν), hlt⟩) hmem_pq
        · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have hpq_eq : pqPairOfNe_orp2 hne = ⟨(ν, μ), hgt⟩ := by
            unfold pqPairOfNe_orp2; exact dite_eq_right hlt
          rw [hpq_eq] at hmem_pq
          have hinv : orientedPlaqHol4D V_bg y' μ ν =
              (plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩))⁻¹ := by
            unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only; group
          rw [hinv]
          change frobNorm ((((plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩)).1)⁻¹ :
            unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * r_plaq
          rw [frobNorm_unitary_inv_sub_one_orp2]
          exact hplaq_cell (y', ⟨(ν, μ), hgt⟩) hmem_pq
      have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
          frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
        dsimp only [r]
        have b1 := hHf_le_r e1
        have b2 := hHf_le_r e2
        have b3 := hHf_le_r e3
        have b4 := hHf_le_r e4
        linarith only [b1, b2, b3, b4, hr_sf_m_nn]
      obtain ⟨_, hmb⟩ := four_factor_rails_midpointBounded_orp2 P_bg hr_nn
        (by dsimp only [r]; linarith only [hr_le]) hB_sum hP_bg_norm hnt1 hnt2 hnt3 hnt4
      rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
        ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
        ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at hmb
      have hCK_le : frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) ≤ K_ℓ := by
        rw [frobNorm_covOrientedCurl_eq_orp2 V_u Hf y' hne]
        dsimp only [K_ℓ, twoCellSurvPlaqRms_orp2]
        apply Real.le_sqrt_of_sq_le
        refine le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun q : Plaquette4D Nf ↦ frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            hmem_pq)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hb1 : frobNorm (Hf e1) ≤ H_ℓ := hH_link_z ξ' μ
      have hb4 : frobNorm (Hf e4) ≤ H_ℓ := hH_link_z ξ' ν
      have hb4_K : frobNorm (Hf e4) ≤ 15 * K_ℓ := hH_intra_z ξ' hξ'ν
      have hb3 : frobNorm (Hf e3) ≤ H_ℓ := by
        dsimp only [e3, y']
        rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hξ'ν]
        exact hH_link_z _ μ
      have hb2_both : frobNorm (Hf e2) ≤ H_ℓ ∧ frobNorm (Hf e2) ≤ 15 * K_ℓ := by
        dsimp only [e2, y']
        cases hξμ : ξ' μ
        · rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hξμ]
          exact ⟨hH_link_z _ ν, hH_intra_z _ (by simp [hne.symm, hξ'ν])⟩
        · rw [shiftSite4D_blockSite4D_true_orp hNf ℓ.1 hξμ]
          exact ⟨hH_link_z1 _ ν, hH_intra_z1 _ (by simp [hne.symm, hξ'ν])⟩
      set B_p := frobNorm (Hf e1) + frobNorm (Hf e2) + frobNorm (Hf e3) + frobNorm (Hf e4)
      have hBp_nn : 0 ≤ B_p := by
        dsimp only [B_p]
        linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
          frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)]
      have hb2_H := hb2_both.1
      have hb2_K := hb2_both.2
      have hBp_le : B_p ≤ 4 * H_ℓ := by dsimp only [B_p]; linarith only [hb1, hb2_H, hb3, hb4]
      have hBp_sq : B_p ^ 2 ≤ 16 * H_ℓ ^ 2 :=
        (pow_le_pow_left₀ hBp_nn hBp_le 2).trans_eq (by ring)
      refine midpointBounded_weaken_orp2 le_rfl ?_ ?_ hmb
      · change frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) + 48 * r * B_p ≤
          K_ℓ + 192 * r * H_ℓ
        nlinarith only [hCK_le, hBp_le, hr_nn]
      · change (1 / 2 : ℝ) * frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) ^ 2 +
            B_p * (2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
              2 * frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν)) +
            285 * r * B_p ^ 2 ≤
          (1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2
        have hCK2 : frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) ^ 2 ≤ K_ℓ ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hCK_le 2
        have hrail : 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) ≤ 62 * K_ℓ := by
          linarith only [hb2_K, hb4_K, hCK_le]
        have hrail_nn : 0 ≤ 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl_orp2 V_u Hf y' μ ν) := by
          linarith only [frobNorm_nonneg (Hf e2), frobNorm_nonneg (Hf e4),
            frobNorm_nonneg (covOrientedCurl_orp2 V_u Hf y' μ ν)]
        have hm_rail := mul_le_mul hBp_le hrail hrail_nn (mul_nonneg (by norm_num) hH_nn)
        nlinarith only [hCK2, hm_rail, hBp_sq, hr_nn]
  exact ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1, hcond_inv, hG5_bounds, hlasso_plaq_mb⟩

set_option maxHeartbeats 800000 in
-- Stapled 14-link ribbon midpoint-difference matrix expansion
private lemma stapledRibbon_midpointBounded_orp2 {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hρ_le : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 1000)
    {H_del : Finset (Site4D Nc)}
    {ℓ : Link4D Nc} (hz0 : ℓ.1 ∉ H_del) (hz1 : shiftSite4D ℓ.1 ℓ.2 ∉ H_del)
    (hplaq_cell : ∀ p ∈ survCellPlaqs hNf H_del ℓ.1,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let K_ℓ := twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_orp2 hNf Hf ℓ
    let ρ := 120000 * r_sf_m + 10 * r_plaq
    MidpointBounded_orp2 (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
      (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
        longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
        longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
        longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) := by
  intro V_u K_ℓ H_ℓ ρ
  set r : ℝ := 120 * r_sf_m
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r]; ring
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_le, hrplaq]
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  obtain ⟨hsingle_fwd, _⟩ :=
    link_normMidTuple_fwd_inv_orp2 H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  obtain ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1,
      hcond_inv, hG5_bounds, hlasso_plaq_mb⟩ :=
    lassoPlaq_midpointBounded_orp2 H hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hz0 hz1 hplaq_cell hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hb_ne : ∀ k : Fin 4, η (σ k) = true → σ k ≠ ℓ.2 := fun k hk h_eq ↦ by
    rw [h_eq, hημ] at hk; exact Bool.false_ne_true hk
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 0
    · cases h : η (σ 0)
      · simp [ζ1, ζ0, heq, h]
      · exact absurd heq.symm (hb_ne 0 h)
    · simp [ζ1, ζ0, Function.update_of_ne heq]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 1
    · cases h : η (σ 1)
      · rw [heq]; simp only [ζ2, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 1 h)
    · simp only [ζ2, Function.update_of_ne heq, hζ1_μ]
  have hζ3_μ : ζ3 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 2
    · cases h : η (σ 2)
      · rw [heq]; simp only [ζ3, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 2 h)
    · simp only [ζ3, Function.update_of_ne heq, hζ2_μ]
  have h0_ν : η (σ 0) = true → ζ0 (σ 0) = false := fun _ ↦ rfl
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  set y0 := dblSite4D (Nf := Nf) ℓ.1
  set y1 := condStepSite y0 (σ 0) (η (σ 0))
  set y2 := condStepSite y1 (σ 1) (η (σ 1))
  set y3 := condStepSite y2 (σ 2) (η (σ 2))
  set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  set z1 := condStepSite z0 (σ 0) (η (σ 0))
  set z2 := condStepSite z1 (σ 1) (η (σ 1))
  set z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ h0_ν
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ h2_ν
  have hz0_b : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
    (blockSite4D_zeroParity _).symm
  have hz1_b : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
    dsimp only [z1]; rw [hz0_b]; exact condStepSite_blockSite4D_false_orp2 _ _ h0_ν
  have hz2_b : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
    dsimp only [z2]; rw [hz1_b]; exact condStepSite_blockSite4D_false_orp2 _ _ h1_ν
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_orp hNf ℓ.1 ℓ.2).symm
  have hz_sh : ∀ {ya za : Site4D Nf} (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) → za = shiftSite4D (shiftSite4D ya ℓ.2) ℓ.2 →
      condStepSite za ν b = shiftSite4D (shiftSite4D (condStepSite ya ν b) ℓ.2) ℓ.2 :=
    fun {ya za} ν b hb hza ↦ by
      cases b
      · simp [condStepSite, hza]
      · simp only [condStepSite, Bool.cond_true, hza]
        have hne_μν : ℓ.2 ≠ ν := (hb rfl).symm
        rw [shiftSite4D_comm (shiftSite4D ya ℓ.2) hne_μν, shiftSite4D_comm ya hne_μν]
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 :=
    hz_sh (σ 0) (η (σ 0)) (hb_ne 0) hz0
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 :=
    hz_sh (σ 1) (η (σ 1)) (hb_ne 1) hz1
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 :=
    hz_sh (σ 2) (η (σ 2)) (hb_ne 2) hz2
  let Ft : (Link4D Nf → H) → Fin 4 → H := fun Uv k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol Uv z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1))
    else condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1)) *
      condStepHol Uv z2 (σ 2) (η (σ 2))
  let Ft_u : Fin 4 → unitaryGroup (Fin d) ℂ := fun k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol V_u z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1))
    else condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1)) *
      condStepHol V_u z2 (σ 2) (η (σ 2))
  have hFt_inv_nt : ∀ (k : Fin 4) (P : unitaryGroup (Fin d) ℂ),
      ∃ Ep Em E0 K_ft : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((Ft Up k)⁻¹ : H).1.1) = Ep * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft Um k)⁻¹ : H).1.1) = Em * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft U0 k)⁻¹ : H).1.1) = E0 * (P * (Ft_u k)⁻¹).1 ∧
        NormMidTuple_orp2 r 18 48 285 2 (3 * H_ℓ) Ep Em E0 K_ft := fun k P ↦ by
    have hz0_le : η (σ 0) = true → frobNorm (Hf (z0, σ 0)) ≤ H_ℓ := fun _ ↦ by
      rw [hz0_b]; exact hH_link_z1 ζ0 (σ 0)
    have hz1_le : η (σ 1) = true → frobNorm (Hf (z1, σ 1)) ≤ H_ℓ := fun _ ↦ by
      rw [hz1_b]; exact hH_link_z1 ζ1 (σ 1)
    have hz2_le : η (σ 2) = true → frobNorm (Hf (z2, σ 2)) ≤ H_ℓ := fun _ ↦ by
      rw [hz2_b]; exact hH_link_z1 ζ2 (σ 2)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> decide) with
      rfl | rfl | rfl | rfl
    · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
        normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) hH_nn)
          (normMidTuple_one_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
            (mul_nonneg zero_le_two hr_nn))⟩ <;>
      · simp [Ft, Ft_u]
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep, Em, E0, Ks, hp, hm, h0, hnt⟩ := hcond_inv P z0 (σ 0) (η (σ 0)) hz0_le
      exact ⟨Ep, Em, E0, Ks, hp, hm, h0,
        normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hnt⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨EpA, EmA, E0A, KA, hpA, hmA, h0A, hntA⟩ :=
        hcond_inv P z1 (σ 1) (η (σ 1)) hz1_le
      set PA := P * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ :=
        hcond_inv PA z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hntA hntB
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (EA EB : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = EA * PA.1 →
          PA.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            EB * (PA * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) =
            (EA * EB) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹).1 :=
        fun Uv EA EB gA gB ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
            (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) = _
          rw [← Matrix.mul_assoc, gA, Matrix.mul_assoc EA PA.1, gB]
          simp only [PA, Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨EpA * EpB, EmA * EmB, E0A * E0B, KA + KB,
        hmul_eq Up _ _ hpA hpB, hmul_eq Um _ _ hmA hmB, hmul_eq U0 _ _ h0A h0B,
        normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
        hcond_inv P z2 (σ 2) (η (σ 2)) hz2_le
      set P1 := P * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
      obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
        hcond_inv P1 z1 (σ 1) (η (σ 1)) hz1_le
      set P2 := P1 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
        hcond_inv P2 z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hnt1 hnt2
      have h12w := normMidTuple_weaken_orp2 hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl h12
      have h3w := normMidTuple_weaken_orp2 hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hnt3
      have h123 := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le])
        (add_nonneg hH_nn hH_nn) hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) h12w h3w
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E1 * P1.1 →
          P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E2 * P2.1 →
          P2.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            E3 * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) =
            ((E1 * E2) * E3) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹).1 :=
        fun Uv E1 E2 E3 g1 g2 g3 ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by group
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹) := by group
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
            ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
              (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
          calc P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
                  ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                    (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
              = E1 * ((P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1)) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                  simp only [← Matrix.mul_assoc]; rw [g1]
            _ = ((E1 * E2) * E3) * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 := by
                  rw [g2, Matrix.mul_assoc E2 P2.1, g3]; simp only [Matrix.mul_assoc]
            _ = _ := by
                  dsimp only [P2, P1]
                  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨(Ep1 * Ep2) * Ep3, (Em1 * Em2) * Em3, (E01 * E02) * E03, (K1 + K2) + K3,
        hmul_eq Up _ _ _ hp1 hp2 hp3, hmul_eq Um _ _ _ hm1 hm2 hm3,
        hmul_eq U0 _ _ _ h01 h02 h03,
        normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h123⟩
  have hstep_mb : ∀ (k : Fin 4) (ζk : Fin 4 → Bool) (yk zk : Site4D Nf),
      ζk ℓ.2 = false →
      (η (σ k) = true → ζk (σ k) = false) →
      yk = blockSite4D (Nf := Nf) ℓ.1 ζk →
      zk = shiftSite4D (shiftSite4D yk ℓ.2) ℓ.2 →
      let Lk := fun Uv : Link4D Nf → H ↦
        Ft Uv k *
          ((condStepHol Uv yk (σ k) (η (σ k)) *
              longTwoStep Uv (condStepSite yk (σ k) (η (σ k))) ℓ.2 *
              (condStepHol Uv zk (σ k) (η (σ k)))⁻¹)⁻¹ *
            longTwoStep Uv yk ℓ.2) *
          (Ft Uv k)⁻¹
      MidpointBounded_orp2 (4 * ρ) (6 * K_ℓ + 126 * ρ * H_ℓ)
        (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)
        ((Lk Up).1.1) ((Lk Um).1.1) ((Lk U0).1.1) :=
    fun k ζk yk zk hζk_μ hζk_ν hyk hzk ↦ by
      intro Lk
      have h4ρ : 0 ≤ 4 * ρ := mul_nonneg (by norm_num) hρ_nn
      have hB1_1 : 0 ≤ 6 * K_ℓ + 126 * ρ * H_ℓ :=
        add_nonneg (mul_nonneg (by norm_num) hK_nn)
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) hH_nn)
      have hB2_1 : 0 ≤ 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 :=
        add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_ℓ))
            (mul_nonneg (mul_nonneg (by norm_num) hK_nn) hH_nn))
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) (sq_nonneg H_ℓ))
      cases hflag : η (σ k)
      · have hLk1 : ∀ Uv : Link4D Nf → H, Lk Uv = 1 := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) false
            (fun h ↦ Bool.noConfusion h)
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk1 Up, hLk1 Um, hLk1 U0]
        exact midpointBounded_weaken_orp2 h4ρ hB1_1 hB2_1 midpointBounded_one_orp2
      · have hne_μ : ℓ.2 ≠ σ k := (hb_ne k hflag).symm
        have hLk_eq : ∀ Uv : Link4D Nf → H,
            Lk Uv =
              ((Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv (shiftSite4D yk ℓ.2) ℓ.2 (σ k) *
                (Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)) *
              ((longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv yk ℓ.2 (σ k) *
                (longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)) := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) true
            (fun _ ↦ hne_μ.symm)
          simp only [↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk_eq Up, hLk_eq Um, hLk_eq U0]
        have hyk_sh : shiftSite4D yk ℓ.2 =
            blockSite4D (Nf := Nf) ℓ.1 (Function.update ζk ℓ.2 true) := by
          rw [hyk]; exact shiftSite4D_blockSite4D_false_orp ℓ.1 hζk_μ
        have hmb_P1 : MidpointBounded_orp2 (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 yk ℓ.2 (σ k)).1.1) := by
          rw [hyk]; exact hlasso_plaq_mb ζk hne_μ (hζk_ν hflag)
        have hmb_P2 : MidpointBounded_orp2 (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1) := by
          rw [hyk_sh]
          exact hlasso_plaq_mb _ hne_μ (by simp [hne_μ.symm, hζk_ν hflag])
        have he_sh_le : frobNorm (Hf (shiftSite4D yk ℓ.2, ℓ.2)) ≤ H_ℓ := by
          rw [hyk_sh]; exact hH_link_z _ ℓ.2
        have he_yk_le : frobNorm (Hf (yk, ℓ.2)) ≤ H_ℓ := by
          rw [hyk]; exact hH_link_z _ ℓ.2
        obtain ⟨hG2_1, hG2_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 -
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 +
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1) -
              (U0 (shiftSite4D yk ℓ.2, ℓ.2) * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨EpA, EmA, E0A, hpA, hmA, h0A, hntA⟩ :=
            hsingle_fwd 1 (shiftSite4D yk ℓ.2, ℓ.2)
          set PA := (1 : unitaryGroup (Fin d) ℂ) * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k PA
          have hAw := normMidTuple_weaken_orp2 hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) he_sh_le hntA
          have hAB := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le]) hH_nn
            (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) hAw hntB
          refine hG5_bounds _ _ _ (PA * (Ft_u k)⁻¹)
            ⟨EpA * EpB, EmA * EmB, E0A * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hAB⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hpA
            rw [Matrix.one_mul] at hpA
            change (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hpA, Matrix.mul_assoc EpA PA.1, hpB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hmA
            rw [Matrix.one_mul] at hmA
            change (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hmA, Matrix.mul_assoc EmA PA.1, hmB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h0A
            rw [Matrix.one_mul] at h0A
            change (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h0A, Matrix.mul_assoc E0A PA.1, h0B]; simp only [Matrix.mul_assoc]
        obtain ⟨hG1_1, hG1_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 -
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 +
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1) -
              (longTwoStep U0 yk ℓ.2 * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 (yk, ℓ.2)
          set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u (yk, ℓ.2)
          obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ :=
            hsingle_fwd P1 (shiftSite4D yk ℓ.2, ℓ.2)
          set P2 := P1 * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k P2
          have h1w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_yk_le hnt1
          have h2w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_sh_le hnt2
          have h12 := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le]) hH_nn hH_nn
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h1w h2w
          have h12w := normMidTuple_weaken_orp2 hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn])
            (B' := 2 * H_ℓ) h12
          have h12B := normMidTuple_mul_orp2 hr_nn (by linarith only [hr_le])
            (mul_nonneg zero_le_two hH_nn) (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h12w hntB
          refine hG5_bounds _ _ _ (P2 * (Ft_u k)⁻¹)
            ⟨(Ep1 * Ep2) * EpB, (Em1 * Em2) * EmB, (E01 * E02) * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12B⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hp1
            rw [Matrix.one_mul] at hp1
            change ((Up (yk, ℓ.2)).1.1 * (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hp1, Matrix.mul_assoc Ep1 P1.1, hp2]
            simp only [Matrix.mul_assoc]; rw [hpB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hm1
            rw [Matrix.one_mul] at hm1
            change ((Um (yk, ℓ.2)).1.1 * (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hm1, Matrix.mul_assoc Em1 P1.1, hm2]
            simp only [Matrix.mul_assoc]; rw [hmB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h01
            rw [Matrix.one_mul] at h01
            change ((U0 (yk, ℓ.2)).1.1 * (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h01, Matrix.mul_assoc E01 P1.1, h02]
            simp only [Matrix.mul_assoc]; rw [h0B]
        have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
        have h150_le1 : 150 * H_ℓ ^ 2 ≤ 1 := by
          nlinarith only [hH_le_r, hr_le, hH_nn]
        have hrH_le_r : r * H_ℓ ≤ r := mul_le_of_le_one_right hr_nn (hH_le_r.trans
          (by linarith only [hr_le]))
        have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
        have hK2_le_r : K_ℓ ^ 2 ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
        have h4560_rH2 : 4560 * r * H_ℓ ^ 2 ≤ r := by
          have hH2 : 4560 * H_ℓ ^ 2 ≤ 1 := by nlinarith only [hH_le_r, hr_le, hH_nn]
          nlinarith only [hH2, hr_nn]
        have hSP_le_ρ : (18 * r + 2 * r_plaq) + (K_ℓ + 192 * r * H_ℓ) +
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ +
              4560 * r * H_ℓ ^ 2) ≤ ρ := by
          rw [hρ_eq]
          linarith only [hK_ℓ_le_r, hrH_le_r, hKH_le_r, hK2_le_r, h4560_rH2, hr_nn, hrplaq]
        have hconj_weaken : ∀ {Pp Pm P0 Gp Gm G0 : H},
            MidpointBounded_orp2 (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
              ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
              Pp.1.1 Pm.1.1 P0.1.1 →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 →
            MidpointBounded_orp2 ρ (K_ℓ + 21 * ρ * H_ℓ)
              (K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2)
              ((Gp⁻¹ * Pp * Gp).1.1) ((Gm⁻¹ * Pm * Gm).1.1) ((G0⁻¹ * P0 * G0).1.1) :=
          fun {Pp Pm P0 Gp Gm G0} hP hG1 hG2 ↦ by
            have hc := midpointBounded_unitary_conj_orp2 Pp.1 Pm.1 P0.1 Gp.1 Gm.1 G0.1
              h150_le1 hP hG1 hG2
            refine midpointBounded_weaken_orp2
              (by rw [hρ_eq]; linarith only [hr_nn, hrplaq]) ?_ ?_ hc
            · have h192 : 192 * r ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
              nlinarith only [hSP_le_ρ, h192, hH_nn]
            · have h5_nn : 0 ≤ 5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2 := by
                nlinarith only [sq_nonneg H_ℓ]
              have hm_sp := mul_le_mul_of_nonneg_left hSP_le_ρ h5_nn
              have hr_ρH : 16800 * (r * H_ℓ ^ 2) ≤ 17 * (ρ * H_ℓ ^ 2) := by
                have hr_ρ : 16800 * r ≤ 17 * ρ := by
                  rw [hρ_eq]; linarith only [hr_nn, hrplaq]
                have hm := mul_le_mul_of_nonneg_right hr_ρ (sq_nonneg H_ℓ)
                have e1 : (16800 * r) * H_ℓ ^ 2 = 16800 * (r * H_ℓ ^ 2) := by ring
                have e2 : (17 * ρ) * H_ℓ ^ 2 = 17 * (ρ * H_ℓ ^ 2) := by ring
                rw [e1, e2] at hm
                exact hm
              have halg1 :
                  2 * ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2) +
                    4 * (10 * H_ℓ) * (K_ℓ + 192 * r * H_ℓ) =
                    K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 16800 * (r * H_ℓ ^ 2) := by ring
              have halg2 : (5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2) * ρ =
                  950 * (ρ * H_ℓ ^ 2) := by ring
              have halg3 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 =
                  K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 1000 * (ρ * H_ℓ ^ 2) := by ring
              have hρH2_nn : 0 ≤ ρ * H_ℓ ^ 2 := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
              linarith only [hm_sp, hr_ρH, halg1, halg2, halg3, hρH2_nn]
        have hc2 := hconj_weaken hmb_P2 hG2_1 hG2_2
        have hc1 := hconj_weaken hmb_P1 hG1_1 hG1_2
        have hB2_0_le1 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 ≤ 1 := by
          have hρH2 : ρ * H_ℓ ^ 2 ≤ r := by
            have hH2 : H_ℓ ^ 2 ≤ r := by
              have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
              nlinarith only [hH1, hH_le_r, hH_nn]
            nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
          linarith only [hK2_le_r, hKH_le_r, hρH2, hr_le]
        have hm12 := midpointBounded_mul_orp2 (by linarith only [hρ_le]) hB2_0_le1
          (by linarith only [hρ_le]) hB2_0_le1 hc2 hc1
        refine midpointBounded_weaken_orp2 (by linarith only [hρ_nn])
          (by linarith only [hK_nn, hρ_nn, hH_nn]) ?_ hm12
        nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
          mul_nonneg hK_nn hH_nn]
  have hL0 := hstep_mb 0 ζ0 y0 z0 hζ0_μ h0_ν hy0 hz0
  have hL1 := hstep_mb 1 ζ1 y1 z1 hζ1_μ h1_ν hy1 hz1
  have hL2 := hstep_mb 2 ζ2 y2 z2 hζ2_μ h2_ν hy2 hz2
  have hL3 := hstep_mb 3 ζ3 y3 z3 hζ3_μ h3_ν hy3 hz3
  have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
  have hK2_le_r : K_ℓ ^ 2 ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
  have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
  have hρH2_le_r : ρ * H_ℓ ^ 2 ≤ r := by
    have hH2 : H_ℓ ^ 2 ≤ r := by
      have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
      nlinarith only [hH1, hH_le_r, hH_nn]
    nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
  have hB2_1_le1 : 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h32_raw := midpointBounded_mul_orp2 (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL3 hL2
  have h10_raw := midpointBounded_mul_orp2 (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL1 hL0
  have hw2 : ∀ {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ},
      MidpointBounded_orp2 (2 * (4 * ρ + 4 * ρ))
        (3 * ((6 * K_ℓ + 126 * ρ * H_ℓ) + (6 * K_ℓ + 126 * ρ * H_ℓ)))
        (3 * ((8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2) +
            (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)) +
          (6 * K_ℓ + 126 * ρ * H_ℓ) * (6 * K_ℓ + 126 * ρ * H_ℓ)) Mp Mm M0 →
      MidpointBounded_orp2 (16 * ρ) (36 * K_ℓ + 756 * ρ * H_ℓ)
        (85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2) Mp Mm M0 :=
    fun h ↦ midpointBounded_weaken_orp2 (by linarith only [hρ_nn])
      (by linarith only [hK_nn, hρ_nn, hH_nn])
      (by nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
        mul_nonneg hK_nn hH_nn]) h
  have h32 := hw2 h32_raw
  have h10 := hw2 h10_raw
  have hB2_2_le1 : 85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h3210_raw := midpointBounded_mul_orp2 (by linarith only [hρ_le]) hB2_2_le1
    (by linarith only [hρ_le]) hB2_2_le1 h32 h10
  have hρKH : ρ * (K_ℓ * H_ℓ) ≤ (1 / 1000 : ℝ) * (K_ℓ * H_ℓ) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hK_nn hH_nn)
  have hρ2H2 : ρ * (ρ * H_ℓ ^ 2) ≤ (1 / 1000 : ℝ) * (ρ * H_ℓ ^ 2) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hρ_nn (sq_nonneg H_ℓ))
  have h3210 := midpointBounded_weaken_orp2 (r0' := 64 * ρ)
    (B1' := 216 * K_ℓ + 4536 * ρ * H_ℓ)
    (B2' := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
    (by linarith only [hρ_nn]) (by linarith only [hK_nn, hρ_nn, hH_nn])
    (by
      have hKH_nn := mul_nonneg hK_nn hH_nn
      have hρH2_nn := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
      nlinarith only [hρKH, hρ2H2, sq_nonneg K_ℓ, hKH_nn, hρH2_nn])
    h3210_raw
  have htel_grp : ∀ Uv : Link4D Nf → H,
      (stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2 =
        ((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹) *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹)) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹) *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹)) := fun Uv ↦ by
    have hy4 : condStepSite y3 (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) ℓ.1 η :=
      condStepSite_four_from_dbl_orp ℓ.1 η σ
    unfold stapledPathHolonomy fwdTransPath
    simp only [Ft, Fin.reduceEq, ↓reduceIte]
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3] at hy4 ⊢
    rw [hy4]
    group
  have hmat_eq : ∀ Uv : Link4D Nf → H,
      (((stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2).1.1) =
        (((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹).1.1 *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹).1.1) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹).1.1 *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹).1.1)) := fun Uv ↦
    congrArg (fun g : H ↦ g.1.1) (htel_grp Uv)
  rwa [← hmat_eq Up, ← hmat_eq Um, ← hmat_eq U0] at h3210

private lemma log_stapledLinkNorm_localCell_midpoint_diff_le_orp2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G)
    {a r_sf r_plaq : ℝ} (ha : 0 ≤ a) (hrsf : 0 ≤ r_sf) (hrplaq : 0 ≤ r_plaq)
    (hr_small : 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq ≤ 1 / 1000)
    (x y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    {H_del : Finset (Site4D Nc)}
    {ℓ : Link4D Nc} (hz0 : ℓ.1 ∉ H_del) (hz1 : shiftSite4D ℓ.1 ℓ.2 ∉ H_del)
    (hplaq_cell : ∀ p ∈ survCellPlaqs hNf H_del ℓ.1,
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
        2 * r_plaq) :
    let H := carrierRange L
    let d := L.repDim
    let V_bg := nonTreeBgToGroupField L W_bg
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let mid : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ (x i + y i) / 2
    let Up := blockFibreGroupField L Nc Nf V_bg x
    let Um := blockFibreGroupField L Nc Nf V_bg y
    let U0 := blockFibreGroupField L Nc Nf V_bg mid
    let Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
    let K_ℓ := twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_orp2 hNf Hf ℓ
    let ρ := 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq
    (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
        Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 -
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≥
      -(a * Real.sqrt (d : ℝ) *
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)) := by
  intro H d V_bg V_u mid Up Um U0 Hf K_ℓ H_ℓ ρ
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, _⟩ := blockFibreFields_basic_orp2 L Nc Nf
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1 := fun e he ↦ by
    dsimp only [V_bg]; unfold nonTreeBgToGroupField
    rw [extendTreeOne_mem_tree_orp2 _ he]; rfl
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hρ_eq : 120000 * r_sf_m + 10 * r_plaq = ρ := by dsimp only [ρ, r_sf_m]; ring
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  set Mf := blockFibreLieField L Nc Nf mid
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_eq]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
        (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
      (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
        NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
    fun v e ↦ by
      refine ⟨rfl, ?_⟩
      have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
        unfold blockFibreGroupField; exact mul_inv_rev _ _
      rw [hinv_g, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
        ((V_bg e)⁻¹).1.1 = _
      rw [map_neg]; rfl
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hR_mb :
      ∀ {η : Fin 4 → Bool} (_hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)),
      MidpointBounded_orp2 (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
          longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
          longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) :=
    fun {η} hη σ ↦ by
      have hmb := stapledRibbon_midpointBounded_orp2 H hNf V_bg Up Um U0 Mf Hf
        hr_sf_m_nn hrplaq (by rwa [hρ_eq]) hz0 hz1 hplaq_cell hV_tree hH_tree hMH_norm hHf_skew
        hUp_val hUm_val hU0_val hη σ
      dsimp only at hmb
      rwa [hρ_eq] at hmb
  have hnorm_shift : ∀ Uv : Link4D Nf → H,
      stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
        ∫ w : H, Real.exp ((a / 192) *
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
              longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) ∂(probHaar H) :=
    fun Uv ↦ by
      unfold stapledLinkNorm
      set g0 : H := longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
      have hmp := probHaar_mul_left H g0
      have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
      have hf_c :
          Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v)) := by
        simp_rw [stapledLinkAct_def]
        exact Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
            hH_c.comp (continuous_const.mul continuous_id)))
      have hsm : AEStronglyMeasurable
          (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v))
          (Measure.map (fun w : H ↦ g0 * w) (probHaar H)) := by
        rw [hmp]; exact hf_c.measurable.aestronglyMeasurable
      have him := integral_map (measurable_const_mul g0).aemeasurable hsm
      rw [hmp] at him
      rw [him]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only [stapledLinkAct_def, mul_assoc]
  rw [hnorm_shift Up, hnorm_shift Um, hnorm_shift U0]
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hA_cont : ∀ Uv : Link4D Nf → H, Continuous (fun w : H ↦ (a / 192) *
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
          longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) :=
    fun Uv ↦ continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  refine log_prob_integral_midpoint_ge_neg_sup_orp2 (probHaar H)
    (hA_cont Up) (hA_cont Um) (hA_cont U0) (fun w ↦ ?_)
  set B2_max : ℝ := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2
  have hpt_path : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 ≤
        Real.sqrt (d : ℝ) * B2_max := fun η hη σ ↦ by
    set Rp := ((stapledPathHolonomy Up ℓ η σ)⁻¹ *
      longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set Rm := ((stapledPathHolonomy Um ℓ η σ)⁻¹ *
      longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set R0 := ((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
      longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    have hdiff : matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 =
        -(Matrix.trace (((1 / 2 : ℝ) • (Rp + Rm) - R0) * w.1.1)).re := by
      change (Matrix.trace (R0 * w.1.1)).re -
          ((Matrix.trace (Rp * w.1.1)).re + (Matrix.trace (Rm * w.1.1)).re) / 2 = _
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [hdiff]
    have htr := abs_re_trace_mul_unitary_le_orp2 ((1 / 2 : ℝ) • (Rp + Rm) - R0) w.1
    have hb2 := (hR_mb hη σ).2.2
    exact (neg_le_abs _).trans
      (htr.trans (mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg _)))
  have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
  have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum_diff : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 ≤
      192 * (Real.sqrt (d : ℝ) * B2_max) := by
    have hlhs : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
              longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
            (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
                longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
              matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
                longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2) := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    rw [hlhs]
    exact (Finset.sum_le_sum fun η hη ↦
      Finset.sum_le_sum fun σ _ ↦ hpt_path η hη σ).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, hcard_p, hcard_f, nsmul_eq_mul]; ring)
  have hrew : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
      (a / 192) * ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hsum_diff (div_nonneg ha (by norm_num))).trans_eq (by ring)

private lemma stapledPathHolonomy_congr_twoCells_orp2
    {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → H_grp} (ℓ : Link4D Nc)
    (heq_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      U₁ (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = U₂ (blockSite4D (Nf := Nf) ℓ.1 ξ, ν))
    (heq_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      U₁ (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
        U₂ (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν))
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hfwd_eq : ∀ (w : Site4D Nc),
      (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        U₁ (blockSite4D (Nf := Nf) w ξ, ν) = U₂ (blockSite4D (Nf := Nf) w ξ, ν)) →
      fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
        fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ := fun w hw ↦ by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_orp2 (Nf := Nf) w
      (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_orp2 (Nf := Nf) w
      (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
    have hs2 := condStepSite_blockSite4D_false_orp2 (Nf := Nf) w
      (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
    have hcs : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b =
          condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b := fun ζ ν b ↦ by
      cases b
      · rfl
      · exact hw ζ ν
    unfold fwdTransPath; dsimp only
    rw [hy0, hs0, hs1, hs2, hcs, hcs, hcs, hcs]
  unfold stapledPathHolonomy longTwoStep
  rw [hfwd_eq ℓ.1 heq_z, hfwd_eq (shiftSite4D ℓ.1 ℓ.2) heq_z1,
    shiftSite4D_blockSite4D_false_orp ℓ.1 hημ, heq_z η ℓ.2,
    heq_z (Function.update η ℓ.2 true) ℓ.2]

private lemma sum_plaq_four_links_le_twentyFour_orp2 {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (f : Link4D Nf → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ p : Plaquette4D Nf,
        (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, f e := by
  have hshift_sum : ∀ (μ ν : Fin 4),
      (∑ y : Site4D Nf, f (shiftSite4D y μ, ν)) = ∑ y : Site4D Nf, f (y, ν) :=
    fun μ ν ↦ by
    let eqv : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun y ↦ shiftSite4D y μ
        invFun := fun y ↦ Function.update y μ (y μ - 1)
        left_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv (fun y ↦ f (y, ν))
  have hsingle_ax : ∀ (μ : Fin 4),
      (∑ y : Site4D Nf, f (y, μ)) ≤ ∑ e : Link4D Nf, f e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun y _ ↦ hf (y, ν))
      (Finset.mem_univ μ)
  rw [Fintype.sum_prod_type_right]
  have hplane : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2))) ≤
        4 * ∑ e : Link4D Nf, f e := fun pq ↦ by
    simp only [Finset.sum_add_distrib, hshift_sum]
    linarith [hsingle_ax pq.1.1, hsingle_ax pq.1.2]
  have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2)))
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, 4 * ∑ e : Link4D Nf, f e :=
        Finset.sum_le_sum fun pq _ ↦ hplane pq
    _ = 24 * ∑ e : Link4D Nf, f e := by
        simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma re_trace_inv_mul_eq_mul_inv_orp2 {d : ℕ} (g v : unitaryGroup (Fin d) ℂ) :
    (Matrix.trace ((g⁻¹ * v).1)).re =
      (Matrix.trace (g.1 * ((v⁻¹ : unitaryGroup (Fin d) ℂ).1))).re := by
  have h1 : ((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ) = v⁻¹ * g := by group
  have h2 : (Matrix.trace (((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ).1)).re =
      (Matrix.trace ((g⁻¹ * v).1)).re := by
    rw [unitary_inv_val_eq_star_orp2, Matrix.trace_conjTranspose,
      Complex.star_def, Complex.conj_re]
  rw [← h2, h1]
  change (Matrix.trace (((v⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1)).re = _
  rw [Matrix.trace_mul_comm]

private def wire1Curl_orp2 {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  let e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
  let e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
  let P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  let P2 := P1 * V_u e_ex
  P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
    P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)

private lemma fwdTransPath_one_of_tree_one_orp2 {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Uv : Link4D Nf → H_grp}
    (htr_one : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Uv e = 1)
    (w : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath Uv (dblSite4D (Nf := Nf) w) η 1 = 1 := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 0 (η 0 || ζ0 0)
  let ζ2 : Fin 4 → Bool := Function.update ζ1 1 (η 1 || ζ1 1)
  let ζ3 : Fin 4 → Bool := Function.update ζ2 2 (η 2 || ζ2 2)
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) =
      blockSite4D (Nf := Nf) w ζ1 :=
    condStepSite_blockSite4D_false_orp2 w (η 0) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) =
      blockSite4D (Nf := Nf) w ζ2 :=
    condStepSite_blockSite4D_false_orp2 w (η 1)
      (fun _ ↦ Function.update_of_ne (by decide) _ _)
  have hs2 : condStepSite (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) =
      blockSite4D (Nf := Nf) w ζ3 :=
    condStepSite_blockSite4D_false_orp2 w (η 2) (fun _ ↦ by
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hy0, hs0, hs1, hs2]
  have c0 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) = 1 := by
    cases η 0
    · rfl
    · exact htr_one _ (mem_treeLinkFinset_of_tail_false w fun _ _ ↦ rfl)
  have c1 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) = 1 := by
    cases η 1
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      exact Function.update_of_ne
        (ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 1) hρ)) _ _
  have c2 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) = 1 := by
    cases η 2
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 2) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 2) hρ)
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr1, Function.update_of_ne hr0]
  have c3 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ3) 3 (η 3) = 1 := by
    cases η 3
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr2 : ρ ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide : (2 : Fin 4) < 3) hρ)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 3) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 3) hρ)
      dsimp [ζ3, ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, Function.update_of_ne hr0]
  rw [c0, c1, c2, c3]; group

private lemma fineBlock4D_shift_notMem_of_notMem_collar1_orp2
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {y : Site4D Nf} (hy : fineBlock4D hNf y ∉ regCollarBlocks Nc 1 Λ) (ρ : Fin 4) :
    fineBlock4D hNf (shiftSite4D y ρ) ∉ Λ := by
  let q := (blockSiteEquiv hNf).symm y
  have hy_eq : y = blockSite4D (Nf := Nf) q.1 q.2 :=
    ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hq1 : fineBlock4D hNf y = q.1 := rfl
  rw [hy_eq]
  cases hξ : q.2 ρ
  · rw [shiftSite4D_blockSite4D_false_orp q.1 hξ, fineBlock4D_blockSite4D]
    intro hmem
    exact hy (subset_regCollarBlocks 1 Λ hmem)
  · rw [shiftSite4D_blockSite4D_true_orp hNf q.1 hξ, fineBlock4D_blockSite4D]
    intro hmem
    refine hy (Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, shiftSite4D q.1 ρ, hmem, ?_⟩)
    exact siteInfDist_shiftSite4D_le_one q.1 ρ

private lemma stapledLinkAct_active_midpoint_orp2 {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H) (VH : Link4D Nc → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {a r_sf_m r_align : ℝ} (ha_nn : 0 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m) (hralign : 0 ≤ r_align)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (halign_active : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ \ regActiveCoarseLinks Nc H_del,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    {ℓ : Link4D Nc} (hℓ_surv : ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-stapledLinkAct pl a U0 ℓ (VH ℓ)) ≤
      ((-stapledLinkAct pl a Up ℓ (VH ℓ)) +
        (-stapledLinkAct pl a Um ℓ (VH ℓ))) / 2 -
      (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
      100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2 := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
  · have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
      have hm := hMH_norm e
      have hnn := frobNorm_nonneg (Mf e)
      linarith only [hm, hnn]
    obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
      link_normMidTuple_fwd_inv_orp2 H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
        hMH_norm hHf_skew hUp_val hUm_val hU0_val
    set H_ℓ := twoCellLinkRms_orp2 hNf Hf ℓ
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    have hcond_fwd_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * ((condStepHol Up y_s ν b).1.1) = Ep * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol Um y_s ν b).1.1) = Em * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol U0 y_s ν b).1.1) = E0 * (P * condStepHol V_u y_s ν b).1 ∧
          NormMidTuple_orp2 r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn))⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_fwd P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
    have hcond_inv_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
            Ep * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
            Em * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
            E0 * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          NormMidTuple_orp2 r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_orp2 (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn))⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
    have hH_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
      dsimp only [H_ℓ, twoCellLinkRms_orp2]
      apply Real.le_sqrt_of_sq_le
      exact le_add_of_le_of_nonneg
        (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_orp2 hNf ℓ.1 ξ ν))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hH_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
      fun ξ ν ↦ by
        dsimp only [H_ℓ, twoCellLinkRms_orp2]
        apply Real.le_sqrt_of_sq_le
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (mem_blockLinkFinset_orp2 hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
    have h10H_le_r : 10 * H_ℓ ≤ r := by
      have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
        let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
          fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
        have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
          have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
            rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
          · rfl
        have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
      have hsum_w : ∀ w : Site4D Nc,
          (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 :=
        fun w ↦ by
        calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
            ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
              Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
          _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 64 * r_sf_m ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
      have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow]
        dsimp only [H_ℓ, twoCellLinkRms_orp2]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        dsimp only [r]
        nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
      exact (abs_le_of_sq_le_sq' hsq hr_nn).2
    have hpt_ησ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ) ≤
        (if σ = 1 then -(1 / 2 : ℝ) * frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2 else 0) +
          100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := fun η hη σ ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      have htr_eq : ∀ Uv : Link4D Nf → H,
          pl ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ) =
            (Matrix.trace ((stapledPathHolonomy Uv ℓ η σ).1.1 *
              (((VH ℓ)⁻¹ : H).1.1))).re :=
        fun Uv ↦ re_trace_inv_mul_eq_mul_inv_orp2 (stapledPathHolonomy Uv ℓ η σ).1 (VH ℓ).1
      rw [htr_eq Up, htr_eq Um, htr_eq U0]
      set P_bg : unitaryGroup (Fin d) ℂ :=
        (stapledPathHolonomy V_bg ℓ η σ).1 * ((VH ℓ)⁻¹).1
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_align := by
        set W_u : unitaryGroup (Fin d) ℂ := (VH ℓ).1
        have hgrp : W_u⁻¹ * P_bg⁻¹ * (W_u⁻¹)⁻¹ =
            ((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1 := by
          dsimp only [P_bg, W_u]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        have hconj_id : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1 := by
          have hw1 : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
            congrArg Subtype.val (mul_inv_cancel (W_u⁻¹))
          have hwm : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
              (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) := by
            rw [← hgrp]; rfl
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hwm, hw1]
        rw [← frobNorm_unitary_inv_sub_one_orp2 P_bg,
          ← frobNorm_unitary_conj_orp2 (W_u⁻¹)
            (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1),
          hconj_id]
        exact halign_active ℓ (Finset.mem_sdiff.mpr ⟨hℓ_act, Finset.mem_compl.mp hℓ_surv⟩) η hη σ
      by_cases hσ1 : σ = 1
      · subst hσ1
        rw [ite_true_orp2 _ rfl]
        have hpath_up : stapledPathHolonomy Up ℓ η 1 =
            longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_orp2 hUp_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_orp2 hUp_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_um : stapledPathHolonomy Um ℓ η 1 =
            longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_orp2 hUm_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_orp2 hUm_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_u0 : stapledPathHolonomy U0 ℓ η 1 =
            longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_orp2 hU0_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_orp2 hU0_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_bg : stapledPathHolonomy V_bg ℓ η 1 =
            longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_orp2 hV_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_orp2 hV_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        rw [hpath_up, hpath_um, hpath_u0]
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e_in
        set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have h12 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have h12w := normMidTuple_weaken_orp2 hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) h12
        have htr := re_trace_of_normMidTuple_mul_near_one_orp2 P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm h12w
        have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * (P1 * V_u e_ex).1 →
            (longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 *
                (((VH ℓ)⁻¹ : H).1.1) = (E1 * E2) * P_bg.1 :=
          fun Uv E1 E2 g1 g2 ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at g1
            rw [Matrix.one_mul] at g1
            change ((Uv e_in).1.1 * (Uv e_ex).1.1) * (((VH ℓ)⁻¹ : H).1.1) = _
            rw [g1, Matrix.mul_assoc E1 P1.1, g2]
            dsimp only [P_bg]; rw [hpath_bg]
            dsimp only [P1, V_u, longTwoStep, e_in, e_ex]
            rw [one_mul]; simp only [Matrix.mul_assoc]; rfl
        rw [← hmul_eq Up _ _ hp1 hp2, ← hmul_eq Um _ _ hm1 hm2,
          ← hmul_eq U0 _ _ h01 h02] at htr
        exact htr.trans_eq (by dsimp only [wire1Curl_orp2, P1, e_in, e_ex]; ring)
      · rw [ite_false_orp2 _ hσ1, zero_add]
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
        let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
        let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
        have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
          have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ1, ζ0, hne]
        have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
          have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ2, ζ1, ζ0, hne21, hne20]
        have hf4_fwd : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (fwdTransPath Up (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Ep * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath Um (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Em * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath U0 (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                E0 * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              NormMidTuple_orp2 r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
          set y0 := dblSite4D (Nf := Nf) ℓ.1
          set y1 := condStepSite y0 (σ 0) (η (σ 0))
          set y2 := condStepSite y1 (σ 1) (η (σ 1))
          set y3 := condStepSite y2 (σ 2) (η (σ 2))
          have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
          have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
            dsimp only [y1]; rw [hy0]
            exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ (fun _ ↦ rfl)
          have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
            dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ h1_ν
          have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
            dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_orp2 ℓ.1 _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
            hcond_fwd_ℓ P y0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hy0]; exact hH_z ζ0 _)
          set P1 := P * condStepHol V_u y0 (σ 0) (η (σ 0))
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
            hcond_fwd_ℓ P1 y1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hy1]; exact hH_z ζ1 _)
          set P2 := P1 * condStepHol V_u y1 (σ 1) (η (σ 1))
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
            hcond_fwd_ℓ P2 y2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hy2]; exact hH_z ζ2 _)
          set P3 := P2 * condStepHol V_u y2 (σ 2) (η (σ 2))
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
            hcond_fwd_ℓ P3 y3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hy3]; exact hH_z ζ3 _)
          have h12 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 = E1 * P1.1 →
              P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1 = E2 * P2.1 →
              P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1 = E3 * P3.1 →
              P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 =
                E4 * (P3 * condStepHol V_u y3 (σ 3) (η (σ 3))).1 →
              P.1 * (fwdTransPath Uv y0 η σ).1.1 =
                ((E1 * E2) * (E3 * E4)) * (P * (fwdTransPath V_bg y0 η σ).1).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hbg_u : (fwdTransPath V_bg y0 η σ).1 =
                  condStepHol V_u y0 (σ 0) (η (σ 0)) *
                    condStepHol V_u y1 (σ 1) (η (σ 1)) *
                    condStepHol V_u y2 (σ 2) (η (σ 2)) *
                    condStepHol V_u y3 (σ 3) (η (σ 3)) := by
                unfold fwdTransPath
                have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                    (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                  cases b <;> rfl
                change (condStepHol V_bg y0 (σ 0) (η (σ 0))).1 *
                  (condStepHol V_bg y1 (σ 1) (η (σ 1))).1 *
                  (condStepHol V_bg y2 (σ 2) (η (σ 2))).1 *
                  (condStepHol V_bg y3 (σ 3) (η (σ 3))).1 = _
                rw [hc, hc, hc, hc]
              rw [hbg_u]
              change P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) = _
              calc P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                      (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1)
                  = ((E1 * (P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1)) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) * (P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1)) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = ((E1 * E2) * E3) * (P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234⟩
        have hf4_inv : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (((fwdTransPath Up (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Ep * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath Um (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Em * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath U0 (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                E0 * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              NormMidTuple_orp2 r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
          set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
          set z1 := condStepSite z0 (σ 0) (η (σ 0))
          set z2 := condStepSite z1 (σ 1) (η (σ 1))
          set z3 := condStepSite z2 (σ 2) (η (σ 2))
          have hz0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
            (blockSite4D_zeroParity _).symm
          have hz1 : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
            dsimp only [z1]; rw [hz0]
            exact condStepSite_blockSite4D_false_orp2 _ _ (fun _ ↦ rfl)
          have hz2 : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
            dsimp only [z2]; rw [hz1]; exact condStepSite_blockSite4D_false_orp2 _ _ h1_ν
          have hz3 : z3 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ3 := by
            dsimp only [z3]; rw [hz2]; exact condStepSite_blockSite4D_false_orp2 _ _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
            hcond_inv_ℓ P z3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hz3]; exact hH_z1 ζ3 _)
          set P1 := P * (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
            hcond_inv_ℓ P1 z2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hz2]; exact hH_z1 ζ2 _)
          set P2 := P1 * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
            hcond_inv_ℓ P2 z1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hz1]; exact hH_z1 ζ1 _)
          set P3 := P2 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
            hcond_inv_ℓ P3 z0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hz0]; exact hH_z1 ζ0 _)
          have h12 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) = E1 * P1.1 →
              P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E2 * P2.1 →
              P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E3 * P3.1 →
              P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
                E4 * (P3 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
              P.1 * (((fwdTransPath Uv z0 η σ)⁻¹ : H).1.1) =
                ((E1 * E2) * (E3 * E4)) * (P * ((fwdTransPath V_bg z0 η σ).1)⁻¹).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hinv_uv : (fwdTransPath Uv z0 η σ)⁻¹ =
                  ((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹) *
                  ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by
                unfold fwdTransPath; dsimp only [z0, z1, z2, z3]; group
              have hinv_u : ((fwdTransPath V_bg z0 η σ).1)⁻¹ =
                  (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                    (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := by
                have hbg_u : (fwdTransPath V_bg z0 η σ).1 =
                    condStepHol V_u z0 (σ 0) (η (σ 0)) *
                      condStepHol V_u z1 (σ 1) (η (σ 1)) *
                      condStepHol V_u z2 (σ 2) (η (σ 2)) *
                      condStepHol V_u z3 (σ 3) (η (σ 3)) := by
                  unfold fwdTransPath
                  have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                      (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                    cases b <;> rfl
                  change (condStepHol V_bg z0 (σ 0) (η (σ 0))).1 *
                    (condStepHol V_bg z1 (σ 1) (η (σ 1))).1 *
                    (condStepHol V_bg z2 (σ 2) (η (σ 2))).1 *
                    (condStepHol V_bg z3 (σ 3) (η (σ 3))).1 = _
                  rw [hc, hc, hc, hc]
                rw [hbg_u]; group
              rw [hinv_uv, hinv_u]
              change P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
              calc P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                      (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
                  = (E1 * (P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1))) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) *
                      (P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1))) *
                      (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = (((E1 * E2) * E3) *
                      (P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_orp2 hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234⟩
        obtain ⟨EpF, EmF, E0F, KF, hpF, hmF, h0F, hntF⟩ := hf4_fwd 1
        set PF := (1 : unitaryGroup (Fin d) ℂ) *
          (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd PF e_in
        set P1 := PF * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        set PL := P1 * V_u e_ex
        obtain ⟨EpR, EmR, E0R, KR, hpR, hmR, h0R, hntR⟩ := hf4_inv PL
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_orp2 hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have hL2 := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have hLw := normMidTuple_weaken_orp2 hr_nn (c0' := 18) (c1' := 48) (c2' := 285) (cz' := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hL2
        have hFL := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
          (mul_nonneg (by norm_num) hH_nn) (add_nonneg hH_nn hH_nn)
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hntF hLw
        have hFLw := normMidTuple_weaken_orp2 hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hFL
        have hRw := normMidTuple_weaken_orp2 hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hntR
        have hFLR := normMidTuple_mul_orp2 hr_nn (by dsimp only [r]; linarith only [hr_le])
          (by linarith only [hH_nn]) (mul_nonneg (by norm_num) hH_nn)
          (by linarith only [h10H_le_r])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hFLw hRw
        have hFLRw := normMidTuple_weaken_orp2 hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) hFLR
        have htr := re_trace_of_normMidTuple_mul_near_one_orp2 P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm hFLRw
        have hmul_tot : ∀ (Uv : Link4D Nf → H)
            (EF E1 E2 ER : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 *
              (fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 = EF * PF.1 →
            PF.1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * PL.1 →
            PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              ER * (PL * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 →
            (stapledPathHolonomy Uv ℓ η σ).1.1 * (((VH ℓ)⁻¹ : H).1.1) =
              ((EF * (E1 * E2)) * ER) * P_bg.1 :=
          fun Uv EF E1 E2 ER gF g1 g2 gR ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at gF
            rw [Matrix.one_mul] at gF
            change (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
              ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
              (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) = _
            calc (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
                    ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1)
                = ((EF * ((PF.1 * (Uv e_in).1.1) * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [gF]; simp only [Matrix.mul_assoc]
              _ = ((EF * (E1 * E2)) *
                    (PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1))) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [g1, Matrix.mul_assoc E1 P1.1, g2]; simp only [Matrix.mul_assoc]
              _ = _ := by
                    rw [gR]
                    dsimp only [P_bg, PL, P1, PF, V_u, e_in, e_ex]
                    unfold stapledPathHolonomy longTwoStep
                    simp only [one_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
                      Submonoid.coe_mul, Matrix.mul_assoc]
        rw [← hmul_tot Up _ _ _ _ hpF hp1 hp2 hpR,
          ← hmul_tot Um _ _ _ _ hmF hm1 hm2 hmR,
          ← hmul_tot U0 _ _ _ _ h0F h01 h02 h0R] at htr
        have hCK_nn : 0 ≤ frobNorm ((KF + (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1)))) + KR) ^ 2 := sq_nonneg _
        have hrew_tr : (1088 * (d : ℝ) * r + 2 * (4 + 2) * r_align) * (10 * H_ℓ) ^ 2 =
            100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
        rw [hrew_tr] at htr
        linarith only [htr, hCK_nn]
    have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hsum_192 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) ≤
        -(1 / 2 : ℝ) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
                pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
                pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)))
          ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((if σ = 1 then
                  -(1 / 2 : ℝ) * frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2
                else 0) +
                100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpt_ησ η hη σ
        _ = -(1 / 2 : ℝ) *
              (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
              192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_p, hcard_f,
              nsmul_eq_mul]
            ring
    have hm_a :=
      mul_le_mul_of_nonneg_left hsum_192 (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
    simp only [stapledLinkAct_def]
    have hlhs_alg : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) =
        ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ)) +
          (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ))) / 2 -
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    have hrhs_alg : (a / 192) *
        (-(1 / 2 : ℝ) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2)) =
        -(a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
          100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
    rw [hlhs_alg, hrhs_alg] at hm_a
    dsimp only [H_ℓ] at hm_a
    linarith only [hm_a]
  · have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
      hℓ_act (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
    have hz_out : ℓ.1 ∉ Λ := fun h ↦ hnot (Or.inl h)
    have hz1_out : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦ hnot (Or.inr h)
    have hcell_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)
    have hcell_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)
    have hact_up : stapledLinkAct pl a Up ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_orp2 ℓ (fun ξ ν ↦ (hcell_z ξ ν).1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).1) hη σ]
    have hact_um : stapledLinkAct pl a Um ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_orp2 ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.1) hη σ]
    have hact_u0 : stapledLinkAct pl a U0 ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_orp2 ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.2.1) hη σ]
    have hwire0 : ∀ η ∈ faceOffsets4D ℓ.2,
        wire1Curl_orp2 V_u Hf ℓ η = 0 := fun η hη ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      unfold wire1Curl_orp2; dsimp only
      rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hημ, (hcell_z η ℓ.2).2.2.2,
        (hcell_z (Function.update η ℓ.2 true) ℓ.2).2.2.2]
      simp
    have hsum_w0 :
        (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) = 0 :=
      Finset.sum_eq_zero fun η hη ↦ by rw [hwire0 η hη, frobNorm_zero, zero_pow two_ne_zero]
    have hrem_nn : 0 ≤ 100 * a * (1088 * (d : ℝ) * r + 12 * r_align) *
        (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      positivity
    rw [hact_up, hact_um, hact_u0, hsum_w0]
    linarith

private lemma faceOffsets4D_sum_update_true_eq_orp2
    (μ : Fin 4) (f : (Fin 4 → Bool) → ℝ) :
    (∑ ξ : Fin 4 → Bool, f ξ) =
      (∑ ξ : Fin 4 → Bool, if ξ μ = false then f ξ else 0) +
        ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
  have hs_t : (∑ ξ : Fin 4 → Bool, if ξ μ = true then f ξ else 0) =
      ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij
      (fun (η : Fin 4 → Bool) _ ↦ Function.update η μ true)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ true η⟩)
      (fun η₁ h₁ η₂ h₂ heq ↦ by
        have h₁f : η₁ μ = false := (Finset.mem_filter.mp h₁).2
        have h₂f : η₂ μ = false := (Finset.mem_filter.mp h₂).2
        funext ρ
        by_cases h : ρ = μ
        · subst h; rw [h₁f, h₂f]
        · have hr := congrFun heq ρ
          simpa [h] using hr)
      (fun ξ hξ ↦ by
        have hξt : ξ μ = true := (Finset.mem_filter.mp hξ).2
        refine ⟨Function.update ξ μ false,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ false ξ⟩, ?_⟩
        funext ρ
        by_cases h : ρ = μ
        · subst h; simp [hξt]
        · simp [h])
      (fun _ _ ↦ rfl)).symm
  rw [← hs_t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  cases ξ μ <;> simp

private lemma exit_link_wire1_sq_le_orp2 {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ) :
    frobNorm (Hf (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)) ^ 2 ≤
      (3 / 2 : ℝ) * frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) ^ 2 +
        3 * frobNorm (Hf (blockSite4D (Nf := Nf) z η, μ)) ^ 2 := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  set e_in : Link4D Nf := (blockSite4D (Nf := Nf) z η, μ)
  set e_ex : Link4D Nf := (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)
  have hsh : shiftSite4D (blockSite4D (Nf := Nf) z η) μ =
      blockSite4D (Nf := Nf) z (Function.update η μ true) :=
    shiftSite4D_blockSite4D_false_orp z hημ
  set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  set P2 := P1 * V_u e_ex
  have hwire_eq : wire1Curl_orp2 V_u Hf (z, μ) η =
      P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
    dsimp only [wire1Curl_orp2, P1, P2, e_in, e_ex]; rw [hsh]
  have hn_ex : frobNorm (Hf e_ex) ≤
      frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) + frobNorm (Hf e_in) := by
    have h1 : frobNorm (Hf e_ex) =
        frobNorm (P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_orp2 P2 (Hf e_ex)).symm
    have h2 : frobNorm (Hf e_in) =
        frobNorm (P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_orp2 P1 (Hf e_in)).symm
    have h3 : P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        wire1Curl_orp2 V_u Hf (z, μ) η -
          P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
      rw [hwire_eq]; abel
    rw [h1, h2, h3]
    exact frobNorm_sub_le _ _
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hn_ex 2
  nlinarith only [hsq,
    sq_nonneg (frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) - 2 * frobNorm (Hf e_in))]

private lemma wilsonSurv_collar_midpoint_orp2 {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {β r_sf_m r_plaq : ℝ} (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hplaq_collar : ∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D U0 p))) ≤
      ((-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D Up p))) +
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D Um p)))) / 2 -
        (β / 2) * (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2) +
        96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_orp2 H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hplaq_pt : ∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
      (pl (plaquetteHolonomy4D Up p) + pl (plaquetteHolonomy4D Um p)) / 2 -
        pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2 +
        4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p hp_surv ↦ by
    set e1 : Link4D Nf := (p.1, p.2.1.1)
    set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    set e4 : Link4D Nf := (p.1, p.2.1.2)
    by_cases hp_col : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ
    · obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
      set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e1
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
      set P2 := P1 * V_u e2
      obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
      set P3 := P2 * (V_u e3)⁻¹
      obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
      set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
      have hP_bg_eq : P_bg = (plaquetteHolonomy4D V_bg p).1 := by
        dsimp only [P_bg, P3, P2, P1, plaquetteHolonomy4D, V_u, e1, e2, e3, e4]
        rw [one_mul]; rfl
      have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
          frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
        dsimp only [r]
        linarith only [hHf_le_r e1, hHf_le_r e2, hHf_le_r e3, hHf_le_r e4, hr_sf_m_nn]
      obtain ⟨h1234, _⟩ := four_factor_rails_midpointBounded_orp2 P_bg hr_nn
        (by dsimp only [r]; linarith only [hr_le]) hB_sum
        (by rw [hP_bg_eq]; exact hplaq_collar p hp_surv hp_col)
        hnt1 hnt2 hnt3 hnt4
      have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
          P1.1 * (Uv e2).1.1 = E2v * P2.1 →
          P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
          P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
          (plaquetteHolonomy4D Uv p).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
        fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
          rw [Matrix.one_mul] at g1
          change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
          calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
              = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                  rw [g1, Matrix.mul_assoc E1v P1.1]
            _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                  rw [g2]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                  rw [g3]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                  rw [g4]; simp only [Matrix.mul_assoc]
      have htr := re_trace_of_normMidTuple_mul_near_one_orp2 P_bg
        (by linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
          frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)])
        hr_nn (by norm_num) (by dsimp only [r]; linarith only [hr_le])
        (by rw [hP_bg_eq]; exact hplaq_collar p hp_surv hp_col) h1234
      rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
        ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
        ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at htr
      set a1 := frobNorm (Hf e1)
      set a2 := frobNorm (Hf e2)
      set a3 := frobNorm (Hf e3)
      set a4 := frobNorm (Hf e4)
      have hcs4 : (a1 + a2 + a3 + a4) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
        nlinarith only [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
          sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
      have hc_nn : 0 ≤ 285 * (d : ℝ) * r + 2 * (2 + 2) * r_plaq :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
          (mul_nonneg (by norm_num) hrplaq)
      have hm_cs := mul_le_mul_of_nonneg_left hcs4 hc_nn
      dsimp only [pl]
      change _ ≤ -(1 / 2 : ℝ) * frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2 + _ at htr
      linarith only [htr, hm_cs]
    · have hp_out : fineBlock4D hNf p.1 ∉ Λ := fun hm ↦ hp_col (subset_regCollarBlocks 1 Λ hm)
      obtain ⟨hp1, hm1, h01, hH1⟩ := hExt_eq e1 hp_out
      obtain ⟨hp2, hm2, h02, hH2⟩ :=
        hExt_eq e2 (fineBlock4D_shift_notMem_of_notMem_collar1_orp2 hNf Λ hp_col p.2.1.1)
      obtain ⟨hp3, hm3, h03, hH3⟩ :=
        hExt_eq e3 (fineBlock4D_shift_notMem_of_notMem_collar1_orp2 hNf Λ hp_col p.2.1.2)
      obtain ⟨hp4, hm4, h04, hH4⟩ := hExt_eq e4 hp_out
      have hpl_up : plaquetteHolonomy4D Up p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at hp1 hp2 hp3 hp4; rw [hp1, hp2, hp3, hp4]
      have hpl_um : plaquetteHolonomy4D Um p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at hm1 hm2 hm3 hm4; rw [hm1, hm2, hm3, hm4]
      have hpl_u0 : plaquetteHolonomy4D U0 p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at h01 h02 h03 h04; rw [h01, h02, h03, h04]
      have hcurl0 : covPlaqCurl_orp2 V_u Hf p = 0 := by
        unfold covPlaqCurl_orp2 covOrientedCurl_orp2
        dsimp only [e1, e2, e3, e4] at hH1 hH2 hH3 hH4; simp [hH1, hH2, hH3, hH4]
      rw [hpl_up, hpl_um, hpl_u0, hcurl0, hH1, hH2, hH3, hH4, frobNorm_zero]
      linarith
  have hsum_pl := Finset.sum_le_sum hplaq_pt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hsum_pl
  have hsub_4 : (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
      (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (Hf (p.1, p.2.1.2)) ^ 2)) ≤
      24 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun p ↦ by positivity).trans ?_
    simpa only [Finset.sum_add_distrib] using
      sum_plaq_four_links_le_twentyFour_orp2 (fun e ↦ frobNorm (Hf e) ^ 2) (fun _ ↦ sq_nonneg _)
  have hc4_nn : 0 ≤ 4 * (285 * (d : ℝ) * r + 8 * r_plaq) :=
    mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
        (mul_nonneg (by norm_num) hrplaq))
  have hm24 := mul_le_mul_of_nonneg_left hsub_4 hc4_nn
  simp only [Finset.sum_add_distrib] at hm24
  have hm24_alg : 4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
      (24 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by ring
  rw [hm24_alg] at hm24
  have hcomb : (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D Up p) +
        ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D Um p)) / 2 -
      ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2) +
        96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by linarith only [hsum_pl, hm24]
  have hmβ := mul_le_mul_of_nonneg_left hcomb hβ
  linarith only [hmβ]

private lemma nonTree_survCovPlaq_wire1_coercive_orp2 {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (H_del : Finset (Site4D Nc))
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hH_touch : ∀ e : Link4D Nf, linkTouchesRegion hNf H_del e → Hf e = 0) :
    (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      896 * (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2) +
        (3 / 2 : ℝ) * (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) := by
  let linkBlkEqv : (Site4D Nc × (Fin 4 → Bool) × Fin 4) ≃ Link4D Nf :=
    { toFun := fun q ↦ (blockSite4D (Nf := Nf) q.1 q.2.1, q.2.2)
      invFun := fun e ↦
        (((blockSiteEquiv hNf).symm e.1).1, ((blockSiteEquiv hNf).symm e.1).2, e.2)
      left_inv := fun ⟨z, ξ, μ⟩ ↦ by
        have h : (blockSiteEquiv hNf) (z, ξ) = blockSite4D (Nf := Nf) z ξ := rfl
        simp [← h]
      right_inv := fun ⟨y_s, μ⟩ ↦ Prod.ext ((blockSiteEquiv hNf).right_inv y_s) rfl }
  have hlink_blk : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2 := by
    rw [← Equiv.sum_comp linkBlkEqv (fun e ↦ frobNorm (Hf e) ^ 2)]
    simp only [Fintype.sum_prod_type]; rfl
  have hcell_pt : ∀ z : Site4D Nc,
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2) ≤
        896 * (∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) +
          (3 / 2 : ℝ) * (∑ μ : Fin 4,
            if (z, μ) ∈ (regActiveCoarseLinks Nc H_del)ᶜ then
              ∑ η ∈ faceOffsets4D μ, frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) ^ 2
            else 0) := fun z ↦ by
    by_cases hz : z ∈ H_del
    · have h0 : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
          have ht : linkTouchesRegion hNf H_del (blockSite4D (Nf := Nf) z ξ, μ) :=
            Or.inl (by rw [fineBlock4D_blockSite4D]; exact hz)
          rw [hH_touch _ ht, frobNorm_zero, zero_pow two_ne_zero]
      rw [h0]
      refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun μ _ ↦ ?_))
      split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; exact le_rfl]
    · let g : Fin 4 → (Fin 4 → Bool) → ℝ := fun μ ξ ↦
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2
      have hcomm_all : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
          ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, g μ ξ := Finset.sum_comm
      have hcomm_in : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) =
          ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, if ξ μ = false then g μ ξ else 0 := Finset.sum_comm
      have hsplit : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
          (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) +
            (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) := by
        rw [hcomm_all, hcomm_in, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ faceOffsets4D_sum_update_true_eq_orp2 μ (g μ)
      have hex_pt : ∀ μ : Fin 4,
          (∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) ≤
            (3 / 2 : ℝ) * (if (z, μ) ∈ (regActiveCoarseLinks Nc H_del)ᶜ then
                ∑ η ∈ faceOffsets4D μ, frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) ^ 2 else 0) +
              3 * (∑ η ∈ faceOffsets4D μ, g μ η) := fun μ ↦ by
        by_cases hact : (z, μ) ∈ (regActiveCoarseLinks Nc H_del)ᶜ
        · rw [ite_true_orp2 _ hact]
          have h := Finset.sum_le_sum fun η hη ↦ exit_link_wire1_sq_le_orp2 V_u Hf z μ hη
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
          exact h
        · rw [ite_false_orp2 _ hact, mul_zero, zero_add]
          have hsh_in : shiftSite4D z μ ∈ H_del := by
            rw [Finset.mem_compl, not_not] at hact
            exact (Finset.mem_filter.mp hact).2.resolve_left hz
          have h0 : (∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) = 0 :=
            Finset.sum_eq_zero fun η _ ↦ by
              have ht : linkTouchesRegion hNf H_del
                  (blockSite4D (Nf := Nf) z (Function.update η μ true), μ) := by
                refine Or.inr ?_
                dsimp only
                rw [shiftSite4D_blockSite4D_true_orp hNf z (Function.update_self μ true η),
                  fineBlock4D_blockSite4D]
                exact hsh_in
              dsimp only [g]
              rw [hH_touch _ ht, frobNorm_zero, zero_pow two_ne_zero]
          rw [h0]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hex_sum : (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) ≤
          (3 / 2 : ℝ) * (∑ μ : Fin 4,
              if (z, μ) ∈ (regActiveCoarseLinks Nc H_del)ᶜ then
                ∑ η ∈ faceOffsets4D μ, frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) ^ 2 else 0) +
            3 * (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) := by
        have hle := Finset.sum_le_sum (s := Finset.univ) fun (μ : Fin 4) _ ↦ hex_pt μ
        have hfilt : (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ η) =
            ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0 := by
          rw [hcomm_in]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          unfold faceOffsets4D; rw [Finset.sum_filter]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
        dsimp only [g] at hfilt ⊢
        rw [hfilt] at hle
        exact hle
      have hintra := intraNonTree_sum_sq_le_survCovPlaq_orp2 hNf hV_tree hH_tree hz
      dsimp only [g] at hsplit hex_sum
      linarith only [hsplit, hex_sum, hintra]
  have hplaq_blk : (∑ z : Site4D Nc,
        ∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) =
      ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2 := by
    have hpt : ∀ z : Site4D Nc,
        (∑ q ∈ survCellPlaqs hNf H_del z, frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2) =
        ∑ q ∈ blockPlaqFinset hNf z,
          if q ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2
          else 0 := fun z ↦ by
      unfold survCellPlaqs
      rw [← blockPlaqFinset_eq_cellPlaqFinset_orp hNf z, Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [Finset.mem_compl]
    simp_rw [hpt]
    have hfib : (∑ z : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf z,
          if q ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf q) ^ 2
          else 0) =
        ∑ p : Plaquette4D Nf,
          if p ∈ (plaqTouchesRegion hNf H_del)ᶜ then frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2
          else 0 := by
      unfold blockPlaqFinset
      exact Finset.sum_fiberwise_of_maps_to
        (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
        (fun _ _ ↦ Finset.mem_univ _) _
    rw [hfib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hwire_blk : (∑ z : Site4D Nc, ∑ μ : Fin 4,
        if (z, μ) ∈ (regActiveCoarseLinks Nc H_del)ᶜ then
          ∑ η ∈ faceOffsets4D μ, frobNorm (wire1Curl_orp2 V_u Hf (z, μ) η) ^ 2 else 0) =
      ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ, ∑ η ∈ faceOffsets4D ℓ.2,
        frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun ℓ : Site4D Nc × Fin 4 ↦
      if ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ then
        ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2 else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlink_blk]
  have hsum_z := Finset.sum_le_sum (s := Finset.univ) fun (z : Site4D Nc) _ ↦ hcell_pt z
  refine hsum_z.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hplaq_blk, hwire_blk]

set_option maxHeartbeats 800000 in
-- Punctured free-hole regional chart strong midpoint convexity on surviving actions
private lemma freeHoleStapledChartNegLogDensity_midpoint_strong_convex_orp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ H_del : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ \ regActiveCoarseLinks Nc H_del,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        0 < kappaStapledChart L a_ker β ∧
        Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg V) ∧
        MidConvexOn (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
          (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg V)
          (kappaStapledChart L a_ker β) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (r_jac / 2) (1 / 100)
  have hr_0_pos : 0 < r_0 := lt_min (half_pos hr_jac_pos) (by norm_num)
  have hr_0_lt_chart : r_0 < haarChartRadius H hCl :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hr_jac_pos) hr_jac_le)
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_lt_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ H_del a_ker β r_sf r_plaq r_align W_bg V
    ha_pos ha_max hβ hrsf hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set D_f := freeHoleBlockFibreDim L hNf Λ H_del
  set a := a_ker * β
  set V_bg := nonTreeBgToGroupField L W_bg
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedFreeHoleToGlobalVec_laws_orp L hNf Λ H_del
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have ha_le1 : a_ker ≤ 1 / (4 * 10 ^ 17) := by
    have h1 : (4 : ℝ) * 10 ^ 17 ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by nlinarith
    exact ha_max.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hc_a_eq : sharpNonTreeCoercivityConst a_ker = a_ker / 64 := by
    unfold sharpNonTreeCoercivityConst
    exact min_eq_right (by linarith)
  have hκ_pos : 0 < kappaStapledChart L a_ker β := by
    unfold kappaStapledChart
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hβ (by norm_num)) hc_a_pos.le)
      (div_pos (killingRatio_pos L) (by norm_num))
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hslice_c : ∀ k : Fin K,
      Continuous (fun v : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice v k)) :=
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
  have hWf_cont : Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V) := by
    unfold freeHoleStapledChartNegLogDensity haarJacobianChartSum
    have hU_c := hgrp_c.comp hemb_c
    have hw_c : Continuous (fun x_f : Fin D_f → ℝ ↦
        -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
            (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)) p))) :=
      (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).neg
    have hker_c : Continuous (fun x_f : Fin D_f → ℝ ↦
        ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg (embedFreeHoleToGlobalVec L hNf Λ H_del x_f))
            ℓ (carrierOnto L (V ℓ)))) :=
      continuous_finsetSum _ fun ℓ _ ↦
        (((continuous_stapledLinkKer_left H hH_cont a ℓ (carrierOnto L (V ℓ))).comp hU_c).log
          fun _ ↦ (stapledLinkKer_pos H hH_cont a _ ℓ _).ne')
    have hjac_c : Continuous (fun x_f : Fin D_f → ℝ ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2
            (coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max ((continuous_jacEucl H hCl).comp ((hslice_c k).comp hemb_c))).log
          fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)
            (le_max_left _ _)).ne'
    exact (hw_c.sub hker_c).sub hjac_c
  refine ⟨hκ_pos, hWf_cont, fun x_f y_f hx_f hy_f ↦ ?_⟩
  set x : Fin D → ℝ := embedFreeHoleToGlobalVec L hNf Λ H_del x_f
  set y : Fin D → ℝ := embedFreeHoleToGlobalVec L hNf Λ H_del y_f
  let mid_f : Fin D_f → ℝ := fun i ↦ (x_f i + y_f i) / 2
  let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_eq : embedFreeHoleToGlobalVec L hNf Λ H_del mid_f = mid := by
    have h1 : mid_f = (1 / 2 : ℝ) • (x_f + y_f) := by funext i; dsimp [mid_f]; ring
    rw [h1, hemb_smul, hemb_add]
    funext i; dsimp [mid, x, y]; ring
  have hsub_eq_emb : x - y = embedFreeHoleToGlobalVec L hNf Λ H_del (x_f - y_f) := by
    have h1 : x_f - y_f = x_f + (-1 : ℝ) • y_f := by funext i; simp [sub_eq_add_neg]
    rw [h1, hemb_add, hemb_smul]
    funext i; dsimp [x, y]; ring
  have hdiff_norm_eq : (∑ i : Fin D, (x i - y i) ^ 2) =
      ∑ i : Fin D_f, (x_f i - y_f i) ^ 2 := by
    change (∑ i : Fin D, ((x - y) i) ^ 2) = ∑ i : Fin D_f, ((x_f - y_f) i) ^ 2
    rw [hsub_eq_emb, hemb_norm]
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf x_f hx_f
  have hy : ∀ i : Fin D, y i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf y_f hy_f
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  set VH : Link4D Nc → H := fun ℓ ↦ carrierOnto L (V ℓ)
  have hWf_expand : ∀ {v_f : Fin D_f → ℝ}, (∀ i, v_f i ∈ Set.Icc (-r_sf) r_sf) →
      let v := embedFreeHoleToGlobalVec L hNf Λ H_del v_f
      let Uv := blockFibreGroupField L Nc Nf V_bg v
      freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V v_f =
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D Uv p))) +
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            (-stapledLinkAct (matrixPlaq L) a Uv ℓ (VH ℓ) +
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    fun {v_f} hv_f ↦ by
      set v := embedFreeHoleToGlobalVec L hNf Λ H_del v_f
      have hv : ∀ i, v i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf v_f hv_f
      unfold freeHoleStapledChartNegLogDensity haarJacobianChartSum
      dsimp only
      have hlog_ker : (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ))) =
          ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            (stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ)) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_cont a _ ℓ).ne',
          Real.log_exp]
      have hjac_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
          ∑ k : Fin K, Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
            1 / 10 := by
          rw [frobNorm_chartToLie]
          exact (hslice_norm hv k).trans (hrm_le.trans (by linarith only [hr_0_100]))
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
      change -(β * _) - (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ))) -
        (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) = _
      rw [hlog_ker, hjac_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
  have hmid_f_in : ∀ i, mid_f i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid_f]; linarith [(hx_f i).1, (hy_f i).1],
     by dsimp only [mid_f]; linarith [(hx_f i).2, (hy_f i).2]⟩
  change freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V mid_f ≤
    (freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V x_f +
      freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg V y_f) / 2 -
      (kappaStapledChart L a_ker β / 8) * ∑ i : Fin D_f, (x_f i - y_f i) ^ 2
  rw [hWf_expand hmid_f_in, hWf_expand hx_f, hWf_expand hy_f, hmid_eq, ← hdiff_norm_eq]
  dsimp only
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic_orp2 L Nc Nf
  have hjac_sum : (∑ k : Fin K,
        (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice mid k)))))) ≤
      ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x k)))))) +
        (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 -
      (killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    let pairEqv : Fin K × Fin m ≃ Fin D :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
          have hk : p.1.1 + 1 ≤ K := p.1.2
          have hj : p.2.1 < m := p.2.2
          have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          change p.1.1 * m + p.2.1 < K * m; nlinarith⟩
        invFun := fun idx ↦
          (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
           ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
              Nat.div_eq_of_lt j.2, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
    have hpar : (∑ i : Fin D, (x i - y i) ^ 2) =
        ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      have hpt : ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 =
          ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 :=
        fun k ↦ EuclideanSpace.real_norm_sq_eq _
      simp_rw [hpt, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp pairEqv (fun i : Fin D ↦ ((x - y) i) ^ 2)).symm
    have hdiff_le : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 ≤
        -(killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
      rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
        ((hslice_norm hy k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
      linarith
    linarith
  set V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
  set Up := blockFibreGroupField L Nc Nf V_bg x
  set Um := blockFibreGroupField L Nc Nf V_bg y
  set U0 := blockFibreGroupField L Nc Nf V_bg mid
  set Mf := blockFibreLieField L Nc Nf mid
  set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
    fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
  have hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0 := fun e hout ↦ by
    have hnot : ¬ (fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e) :=
      fun h ↦ hout h.1
    have hpx := (hemb_ext V_bg x_f e hnot).2
    have hpy := (hemb_ext V_bg y_f e hnot).2
    have hp0 : U0 e = V_bg e := by
      dsimp only [U0]; rw [← hmid_eq]; exact (hemb_ext V_bg mid_f e hnot).2
    have hH0 : Hf e = 0 := by
      dsimp only [Hf]; rw [hsub_eq_emb, (hemb_ext V_bg (x_f - y_f) e hnot).1, smul_zero]
    exact ⟨hpx, hpy, hp0, hH0⟩
  have hH_touch : ∀ e : Link4D Nf, linkTouchesRegion hNf H_del e → Hf e = 0 := fun e ht ↦ by
    have hnot : ¬ (fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e) :=
      fun h ↦ h.2 ht
    dsimp only [Hf]; rw [hsub_eq_emb, (hemb_ext V_bg (x_f - y_f) e hnot).1, smul_zero]
  have hHf_parseval : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      (1 / 4 : ℝ) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hpt : ∀ e : Link4D Nf, frobNorm (Hf e) ^ 2 =
        (1 / 4 : ℝ) * frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2 := fun e ↦ by
      dsimp only [Hf]
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [hf_parseval (x - y)]; rfl
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  set r : ℝ := 120 * r_sf_m
  set ρ : ℝ := 240000 * Real.sqrt (m : ℝ) * r_sf + 10 * r_plaq
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r, r_sf_m]; ring
  have hc_a_small : sharpNonTreeCoercivityConst a_ker ≤ 1 / (2 * 10 ^ 19) := by
    rw [hc_a_eq]; linarith only [ha_le1]
  have hcap_sum : r_sf_m + r_plaq + r_align ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) := hr_cap
  have hd_cap : sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) ≤
      sharpNonTreeCoercivityConst a_ker / (2 * 10 ^ 12) :=
    div_le_div_of_nonneg_left hc_a_pos.le (by norm_num) (by linarith only [hd_ge2])
  have hρ_small : ρ ≤ 1 / 1000 := by
    have h1 : ρ ≤ 120000 * (r_sf_m + r_plaq + r_align) := by
      dsimp only [ρ, r_sf_m]; linarith only [hr_sf_m_nn, hrplaq, hralign]
    have h2 := (hcap_sum.trans hd_cap).trans
      (div_le_div_of_nonneg_right hc_a_small (by norm_num))
    linarith only [h1, h2]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_small, hrplaq]
  have hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1 := fun e he ↦
    extendTreeOne_mem_tree_orp2 _ he
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1 := fun e he ↦ by
    dsimp only [V_u]; rw [hV_tr1 e he]; rfl
  have hUv_tree : ∀ (v : Fin D → ℝ), ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf),
      blockFibreGroupField L Nc Nf V_bg v e = 1 := fun v e he ↦ by
    unfold blockFibreGroupField blockFibreEuclField
    rw [hV_tr1 e he, extendTreeZero_mem_tree _ he, expEucl_zero, one_mul]
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_orp2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_k]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin D → ℝ) (e : Link4D Nf),
      (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
        (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
      (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
        NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
    fun v e ↦ by
      refine ⟨rfl, ?_⟩
      have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
        unfold blockFibreGroupField; exact mul_inv_rev _ _
      rw [hinv_g, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
        ((V_bg e)⁻¹).1.1 = _
      rw [map_neg]; rfl
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hwil_mid := wilsonSurv_collar_midpoint_orp2 H hNf Λ H_del V_bg Up Um U0 Mf Hf hβ
    hr_sf_m_nn hrplaq hr_le hplaq_col hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hact_pt : ∀ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ)) ≤
        ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ)) +
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ))) / 2 -
        (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
        100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2 :=
    fun ℓ hℓ_surv ↦ stapledLinkAct_active_midpoint_orp2 H hNf Λ H_del V_bg Up Um U0 VH Mf Hf
      ha_nn hr_sf_m_nn hralign hr_le hV_tr1 (hUv_tree x) (hUv_tree y) (hUv_tree mid)
      halign_act hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val hℓ_surv
  have hcoercive := nonTree_survCovPlaq_wire1_coercive_orp2 hNf H_del hV_tree hH_tree hH_touch
  obtain ⟨hK_rms_sum, hH_rms_sum⟩ := twoCellSurvRms_sum_sq_le_orp2 hNf H_del V_u Hf
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hd_pos.le, sq]; nlinarith only [hd_ge2]
    exact (abs_le_of_sq_le_sq' hsq hd_pos.le).2
  have hnorm_pt : ∀ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≤
        (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 +
        β * ((1810 * a_ker * (d : ℝ) + 1 / 64) *
            (twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ) ^ 2 +
          (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
            (twoCellLinkRms_orp2 hNf Hf ℓ) ^ 2) := fun ℓ hℓ_surv ↦ by
    have hz0 : ℓ.1 ∉ H_del := fun h ↦
      (Finset.mem_compl.mp hℓ_surv) (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
    have hz1 : shiftSite4D ℓ.1 ℓ.2 ∉ H_del := fun h ↦
      (Finset.mem_compl.mp hℓ_surv) (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
    set K_ℓ := twoCellSurvPlaqRms_orp2 hNf H_del V_u Hf ℓ
    set H_ℓ := twoCellLinkRms_orp2 hNf Hf ℓ
    have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
    by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
    · have hℓ1_col : ℓ.1 ∈ regCollarBlocks Nc 1 Λ := by
        rcases (Finset.mem_filter.mp hℓ_act).2 with h1 | h2
        · exact subset_regCollarBlocks 1 Λ h1
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ ℓ.1, shiftSite4D ℓ.1 ℓ.2, h2, siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩
      have hplaq_cell : ∀ p ∈ survCellPlaqs hNf H_del ℓ.1,
          frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq := fun p hp ↦ by
        unfold survCellPlaqs at hp
        obtain ⟨hp_c, hp_not⟩ := Finset.mem_filter.mp hp
        have hfb : fineBlock4D hNf p.1 = ℓ.1 := fineBlock4D_of_mem_cellPlaqFinset hNf hp_c
        exact hplaq_col p (Finset.mem_compl.mpr hp_not) (hfb ▸ hℓ1_col)
      have h1 := log_stapledLinkNorm_localCell_midpoint_diff_le_orp2 L hNf W_bg ha_nn hrsf
        hrplaq hρ_small x y hx hy hz0 hz1 hplaq_cell
      have hd_mono : a * Real.sqrt (d : ℝ) *
            (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) ≤
          β * a_ker * (d : ℝ) *
            (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) := by
        have hb_nn : 0 ≤ 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2 := by
          nlinarith only [sq_nonneg K_ℓ, sq_nonneg H_ℓ, mul_nonneg hK_nn hH_nn,
            mul_nonneg hρ_nn (sq_nonneg H_ℓ)]
        dsimp only [a]
        have hm := mul_le_mul_of_nonneg_left hsqrt_le_d ha_nn
        exact (mul_le_mul_of_nonneg_right hm hb_nn).trans_eq (by ring)
      have hyoung : a_ker * (d : ℝ) * (116100 * K_ℓ * H_ℓ) ≤
          (1 / 64 : ℝ) * K_ℓ ^ 2 + 3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 * H_ℓ ^ 2 := by
        have hsq : 0 ≤ ((1 / 8 : ℝ) * K_ℓ - 464400 * (d : ℝ) * a_ker * H_ℓ) ^ 2 := sq_nonneg _
        nlinarith only [hsq, sq_nonneg ((d : ℝ) * a_ker * H_ℓ)]
      have hβ_young := mul_le_mul_of_nonneg_left hyoung hβ
      linarith only [h1, hd_mono, hβ_young]
    · have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
        hℓ_act (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
      have hz_out : ℓ.1 ∉ Λ := fun h ↦ hnot (Or.inl h)
      have hz1_out : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦ hnot (Or.inr h)
      have hnorm_eq : ∀ Uv : Link4D Nf → H,
          (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
            Uv (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) =
              V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) →
          (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
            Uv (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
              V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) →
          stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ :=
        fun Uv hz hz1' ↦ by
          unfold stapledLinkNorm
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          simp only [stapledLinkAct_def]
          refine congrArg (fun x ↦ Real.exp ((a / 192) * x)) ?_
          refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [stapledPathHolonomy_congr_twoCells_orp2 ℓ hz hz1' hη σ]
      have hup_n := hnorm_eq Up
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).1)
      have hum_n := hnorm_eq Um
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).2.1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).2.1)
      have hu0_n := hnorm_eq U0
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).2.2.1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).2.2.1)
      have hrem_nn : 0 ≤ β * ((1810 * a_ker * (d : ℝ) + 1 / 64) * K_ℓ ^ 2 +
          (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) * H_ℓ ^ 2) := by
        have hp_pos := ha_pos.le
        have hd_nn := hd_pos.le
        positivity
      rw [hup_n, hum_n, hu0_n]
      linarith
  have hker_sum : (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ))) ≤
      ((∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          (-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ))) +
        (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)))) / 2 -
      (a / 384) *
        (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2) +
      8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) *
        (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2) +
      8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
        3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
    have hs := Finset.sum_le_sum fun ℓ hℓ ↦ add_le_add (hact_pt ℓ hℓ) (hnorm_pt ℓ hℓ)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum] at hs ⊢
    have hc1_nn : 0 ≤ β * (1810 * a_ker * (d : ℝ) + 1 / 64) := by
      have hp_pos := ha_pos.le; have hd_nn := hd_pos.le; positivity
    have hc2_nn : 0 ≤ 100 * a * (1088 * (d : ℝ) * r + 12 * r_align) +
        β * (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) := by
      have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
      have hp_pos := ha_pos.le; have hd_nn := hd_pos.le; positivity
    have hs1 := mul_le_mul_of_nonneg_left hK_rms_sum hc1_nn
    have hs2 := mul_le_mul_of_nonneg_left hH_rms_sum hc2_nn
    dsimp only [a] at hs hs2 ⊢
    linarith [hs, hs1, hs2]
  set S_P : ℝ := ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, frobNorm (covPlaqCurl_orp2 V_u Hf p) ^ 2
  set S_W : ℝ :=
    ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ, ∑ η ∈ faceOffsets4D ℓ.2,
      frobNorm (wire1Curl_orp2 V_u Hf ℓ η) ^ 2
  set S_H : ℝ := ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH_nn : 0 ≤ S_H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set c_a := sharpNonTreeCoercivityConst a_ker
  have hco_β : (3 * c_a / 32) * β * S_H ≤ (1 / 4 : ℝ) * β * S_P + (a / 384) * S_W := by
    have hc1 : c_a ≤ 1 / 364 := min_le_left _ _
    have hc2 : c_a ≤ a_ker / 64 := min_le_right _ _
    have hp_coef : (3 * c_a / 32) * 896 ≤ 1 / 4 := by linarith only [hc1]
    have hw_coef : (3 * c_a / 32) * (3 / 2 : ℝ) ≤ a_ker / 384 := by linarith only [hc2, ha_pos]
    have hca_β_nn : 0 ≤ (3 * c_a / 32) * β :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc_a_pos.le) (by norm_num)) hβ
    have hm1 := mul_le_mul_of_nonneg_left hcoercive hca_β_nn
    have hm1_eq : ((3 * c_a / 32) * β) * (896 * S_P + (3 / 2 : ℝ) * S_W) =
        ((3 * c_a / 32) * 896 * β) * S_P + ((3 * c_a / 32) * (3 / 2 : ℝ) * β) * S_W := by ring
    rw [hm1_eq] at hm1
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_coef hβ) hSP_nn
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_coef hβ) hSW_nn
    have hm3_eq : (a_ker / 384 * β) * S_W = (a / 384) * S_W := by dsimp only [a]; ring
    rw [hm3_eq] at hm3
    linarith only [hm1, hm2, hm3]
  have hpl_rem : 8 * (1810 * a_ker * (d : ℝ) + 1 / 64) ≤ 1 / 4 := by
    have had : a_ker * (d : ℝ) ≤ 1 / (2 * 10 ^ 17) := by
      have h2 := mul_le_mul_of_nonneg_right ha_max hd_pos.le
      have h3 : (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) ≤ 1 / (2 * 10 ^ 17) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hd_pos 2)) (by norm_num)]
        nlinarith only [hd_ge2]
      have heq : 1 / (10 ^ 17 * (d : ℝ) ^ 2) * (d : ℝ) = (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) :=
        one_div_mul_eq_div _ _
      rw [heq] at h2
      exact h2.trans h3
    linarith only [had]
  have hpl_β : 8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) * S_P ≤ (1 / 4 : ℝ) * β * S_P := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpl_rem hβ) hSP_nn
    linarith only [hm]
  have hlink_rem : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) ≤
      c_a / 32 := by
    have ha_ms : a_ker ≤ 1 / 1000 := by linarith only [ha_le1]
    have hd_sum : (d : ℝ) * (r_sf_m + r_plaq + r_align) ≤ c_a / 10 ^ 12 := by
      have hm := mul_le_mul_of_nonneg_left hcap_sum hd_pos.le
      have heq : (d : ℝ) * (c_a / (10 ^ 12 * (d : ℝ))) = c_a / 10 ^ 12 := by
        field_simp [hd_pos.ne']
      rwa [heq] at hm
    have hsq_term : 8 * (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2) ≤ c_a / 64 := by
      rw [hc_a_eq]
      have hm := mul_le_mul_of_nonneg_left ha_max (mul_nonneg ha_pos.le (sq_nonneg (d : ℝ)))
      have heq : a_ker * (d : ℝ) ^ 2 * (1 / (10 ^ 17 * (d : ℝ) ^ 2)) = a_ker / 10 ^ 17 := by
        field_simp [hd_pos.ne']
      rw [heq] at hm
      nlinarith only [hm, ha_pos]
    have hlin_term : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
          8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
            300000 * a_ker * (d : ℝ) * ρ) ≤
        c_a / 64 := by
      have h1 : 0 ≤ (d : ℝ) * r_sf_m := mul_nonneg hd_pos.le hr_sf_m_nn
      have h2 : 0 ≤ (d : ℝ) * r_plaq := mul_nonneg hd_pos.le hrplaq
      have h3 : 0 ≤ (d : ℝ) * r_align := mul_nonneg hd_pos.le hralign
      have ha_r : a_ker * ((d : ℝ) * r) ≤ (1 / 1000 : ℝ) * ((d : ℝ) * r) :=
        mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hr_nn)
      have ha_al : a_ker * r_align ≤ (d : ℝ) * r_align := by
        nlinarith only [ha_ms, hd_ge2, hralign]
      have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
      have ha_ρ : a_ker * (d : ℝ) * ρ ≤ (1 / 1000 : ℝ) * ((d : ℝ) * ρ) := by
        have h := mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hρ_nn)
        linarith only [h]
      have hplaq_d : r_plaq ≤ (d : ℝ) * r_plaq := by nlinarith only [hd_ge2, hrplaq]
      have hd_r : (d : ℝ) * r = 120 * ((d : ℝ) * r_sf_m) := by dsimp only [r]; ring
      have hd_ρ : (d : ℝ) * ρ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by
        calc (d : ℝ) * ρ
            = 1000 * ((d : ℝ) * r) + 10 * ((d : ℝ) * r_plaq) := by rw [hρ_eq]; ring
          _ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by rw [hd_r]; ring
      have hds_split : (d : ℝ) * r_sf_m + (d : ℝ) * r_plaq + (d : ℝ) * r_align ≤
          c_a / 10 ^ 12 := by linarith only [hd_sum]
      linarith only [ha_r, ha_al, ha_ρ, hplaq_d, hd_r, hd_ρ, hds_split, h1, h2, h3]
    linarith only [hsq_term, hlin_term]
  have hlink_β : (96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ)) * S_H ≤
      (c_a / 32) * β * S_H := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlink_rem hβ) hSH_nn
    linarith only [hm]
  have hκ_expand : (kappaStapledChart L a_ker β / 8) * (∑ i : Fin D, (x i - y i) ^ 2) =
      (c_a / 16) * β * S_H + (killingRatio L / 384) * (∑ i : Fin D, (x i - y i) ^ 2) := by
    unfold kappaStapledChart
    rw [hHf_parseval]
    dsimp only [c_a]; ring
  have hwil_mid' :
      (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D U0 p))) ≤
        ((-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p))) +
          (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p)))) / 2 -
          (β / 2) * S_P +
          96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) * S_H := hwil_mid
  rw [hκ_expand]
  linarith only [hjac_sum, hwil_mid', hker_sum, hco_β, hpl_β, hlink_β]

/-! ## Section 2b (`ORP2b`): Punctured Chart Pair-Deficit Mean & Stopping-Radius Induction -/

open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

private lemma blockFibreLieDim_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < blockFibreLieDim L := by
  have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    three_le_finrank_lieTangent L
  change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
  omega

lemma cubeIterIntegral_eq_boxIterIntegral_orp2b :
    ∀ (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ),
      cubeIterIntegral n a b f = boxIterIntegral n a b f
  | 0, _, _, _ => rfl
  | d + 1, a, b, f => by
      simp only [cubeIterIntegral, boxIterIntegral]
      congr 1; funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral_orp2b d a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma boxIterIntegral_nonneg_on_box_orp2b :
    ∀ (D : ℕ) {r : ℝ} (_hr : 0 ≤ r) {f : (Fin D → ℝ) → ℝ},
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → 0 ≤ f x) →
      0 ≤ boxIterIntegral D (-r) r f
  | 0, _, _, _, hf => hf _ (fun j ↦ Fin.elim0 j)
  | D + 1, r, hr, f, hf => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_nonneg (by linarith) fun x₀ hx₀ ↦
        boxIterIntegral_nonneg_on_box_orp2b D hr (fun xs hxs ↦ hf (Fin.cons x₀ xs) fun j ↦ ?_)
      exact Fin.cases hx₀ (fun k ↦ hxs k) j

private lemma boxIterIntegral_mono_on_box_orp2b :
    ∀ (D : ℕ) {r : ℝ} (_hr : 0 ≤ r) {f g : (Fin D → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin D → ℝ, (∀ j, x j ∈ Set.Icc (-r) r) → f x ≤ g x) →
      boxIterIntegral D (-r) r f ≤ boxIterIntegral D (-r) r g := by
  intro D r hr f g hf hg hle
  rw [boxIterIntegral_eq_setIntegral (by linarith) D hf,
    boxIterIntegral_eq_setIntegral (by linarith) D hg]
  have hK : IsCompact (boxSet D (-r) r) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact MeasureTheory.setIntegral_mono_on (hf.continuousOn.integrableOn_compact hK)
    (hg.continuousOn.integrableOn_compact hK) (hK.measurableSet) fun x hx ↦
      hle x (fun j ↦ hx j (Set.mem_univ j))

private lemma boxProbExpect_finsetSum_orp2b {D : ℕ} {r : ℝ} (hr : 0 < r)
    {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) {ι : Type*} (s : Finset ι)
    {g : ι → (Fin D → ℝ) → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    boxProbExpect D (-r) r W (fun x ↦ ∑ i ∈ s, g i x) =
      ∑ i ∈ s, boxProbExpect D (-r) r W (g i) := by
  classical
  have hlt : -r < r := by linarith
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact boxProbExpect_const hlt hW 0
  | @insert a s' ha ih =>
      have hga : Continuous (g a) := hg a (Finset.mem_insert_self a s')
      have hgs : Continuous (fun x ↦ ∑ i ∈ s', g i x) :=
        continuous_finsetSum s' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x ↦ ∑ i ∈ insert a s', g i x) =
          fun x ↦ g a x + ∑ i ∈ s', g i x := funext fun x ↦ Finset.sum_insert ha
      rw [hfn, boxProbExpect_add hW hga hgs,
        ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private def blockSlicePairEquiv_orp2b (K m : ℕ) (hm : 0 < m) : Fin K × Fin m ≃ Fin (K * m) where
  toFun p := ⟨p.1.1 * m + p.2.1, by
    have hk : p.1.1 + 1 ≤ K := p.1.2
    have hj : p.2.1 < m := p.2.2
    have hmul := Nat.mul_le_mul_right m hk
    nlinarith⟩
  invFun idx := (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩, ⟨idx.1 % m, Nat.mod_lt _ hm⟩)
  left_inv := fun ⟨k, j⟩ ↦ by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  right_inv idx := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod]

lemma card_concentricBlockBall4D_le_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R : ℕ) :
    (concentricBlockBall4D z₀ R).card ≤ (2 * R + 1) ^ 4 := by
  let emb : (Fin 4 → Fin (2 * R + 1)) → Site4D Nc :=
    fun f μ ↦ z₀ μ + ((f μ).1 : ZMod (Nc μ)) - (R : ZMod (Nc μ))
  have hsub : concentricBlockBall4D z₀ R ⊆ Finset.univ.image emb := fun w hw ↦ by
    have hdist : siteInfDist z₀ w ≤ R := (Finset.mem_filter.mp hw).2
    have hcoord : ∀ μ : Fin 4, ∃ k : Fin (2 * R + 1),
        w μ = z₀ μ + (k.1 : ZMod (Nc μ)) - (R : ZMod (Nc μ)) := fun μ ↦ by
      have hμ : torusCoordDist (Nc μ) (z₀ μ) (w μ) ≤ R :=
        (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (Nc ρ) (z₀ ρ) (w ρ))
          (Finset.mem_univ μ)).trans hdist
      unfold torusCoordDist at hμ
      rcases min_cases (z₀ μ - w μ).val (w μ - z₀ μ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hμ
        refine ⟨⟨R - (z₀ μ - w μ).val, by omega⟩, ?_⟩
        have hcast : ((R - (z₀ μ - w μ).val : ℕ) : ZMod (Nc μ)) =
            (R : ZMod (Nc μ)) - ((z₀ μ - w μ).val : ZMod (Nc μ)) := Nat.cast_sub hμ
        rw [hcast, ZMod.natCast_zmod_val]; ring
      · rw [hmin] at hμ
        refine ⟨⟨R + (w μ - z₀ μ).val, by omega⟩, ?_⟩
        push_cast
        have hv : ((w μ - z₀ μ).val : ZMod (Nc μ)) = w μ - z₀ μ := ZMod.natCast_zmod_val _
        rw [hv]; ring
    choose f hf using hcoord
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    funext μ; exact (hf μ).symm
  calc (concentricBlockBall4D z₀ R).card
      ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 → Fin (2 * R + 1))).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 4 := by simp

private lemma card_regCollarBlocks_le_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (R : ℕ) (S : Finset (Site4D Nc)) :
    (regCollarBlocks Nc R S).card ≤ (2 * R + 1) ^ 4 * S.card := by
  have hsub : regCollarBlocks Nc R S ⊆ S.biUnion (fun z ↦ concentricBlockBall4D z R) :=
    fun w hw ↦ by
      obtain ⟨_, z, hz, hzw⟩ := Finset.mem_filter.mp hw
      rw [siteInfDist_symm] at hzw
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzw⟩⟩
  calc (regCollarBlocks Nc R S).card
      ≤ (S.biUnion (fun z ↦ concentricBlockBall4D z R)).card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, (concentricBlockBall4D z R).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, (2 * R + 1) ^ 4 :=
        Finset.sum_le_sum fun z _ ↦ card_concentricBlockBall4D_le_orp2b z R
    _ = (2 * R + 1) ^ 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma regCollarBlocks_add_sub_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r₁ r₂ : ℕ) (S : Finset (Site4D Nc)) :
    regCollarBlocks Nc r₁ (regCollarBlocks Nc r₂ S) ⊆ regCollarBlocks Nc (r₂ + r₁) S :=
  fun w hw ↦ by
    obtain ⟨_, u, hu, huw⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, z, hz, hzu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z, hz,
      (siteInfDist_triangle w u z).trans (by omega)⟩

private lemma regCollarBlocks_mono_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {S₁ S₂ : Finset (Site4D Nc)} (hS : S₁ ⊆ S₂) :
    regCollarBlocks Nc r₁ S₁ ⊆ regCollarBlocks Nc r₂ S₂ :=
  fun w hw ↦ by
    obtain ⟨_, z, hz, hzw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z, hS hz, hzw.trans hr⟩

lemma two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g : carrierRange L) :
    2 * ((L.repDim : ℝ) - matrixPlaq L g) = frobNorm (g.1.1 - 1) ^ 2 := by
  have hu : g.1.1ᴴ * g.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g.1.2
  have hexp : (1 - g.1.1)ᴴ * (1 - g.1.1) = 1 + 1 - g.1.1ᴴ - g.1.1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      hu, Matrix.one_mul, Matrix.mul_one]
    abel
  have hneg : frobNorm (g.1.1 - 1) = frobNorm (1 - g.1.1) := by
    rw [← neg_sub (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) g.1.1, frobNorm_neg]
  rw [hneg, ← frobInner_self_eq_frobNorm_sq]
  unfold frobInner matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
  dsimp only
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_conjTranspose]
  have hst : (star (Matrix.trace g.1.1)).re = (Matrix.trace g.1.1).re := by
    rw [Complex.star_def, Complex.conj_re]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, hst]
  ring

private lemma unitary_mul_diff_frobNorm_le_orp2b {d : ℕ}
    (u₁ u₂ v₁ v₂ : unitaryGroup (Fin d) ℂ) :
    frobNorm ((u₁ * v₁).1 - (u₂ * v₂).1) ≤ frobNorm (u₁.1 - u₂.1) + frobNorm (v₁.1 - v₂.1) := by
  have hid : (u₁ * v₁).1 - (u₂ * v₂).1 = (u₁.1 - u₂.1) * v₁.1 + u₂.1 * (v₁.1 - v₂.1) := by
    change u₁.1 * v₁.1 - u₂.1 * v₂.1 = _
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hid]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_unitary_mul_right (u₁.1 - u₂.1) v₁, frobNorm_unitary_mul_left u₂ (v₁.1 - v₂.1)]

private lemma carrier_mul_diff_frobNorm_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (u₁ u₂ v₁ v₂ : carrierRange L) :
    frobNorm ((u₁ * v₁).1.1 - (u₂ * v₂).1.1) ≤
      frobNorm (u₁.1.1 - u₂.1.1) + frobNorm (v₁.1.1 - v₂.1.1) :=
  unitary_mul_diff_frobNorm_le_orp2b u₁.1 u₂.1 v₁.1 v₂.1

private lemma abs_log_stapledLinkNorm_diff_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {a Δ : ℝ} (ha : 0 ≤ a) (_hΔ : 0 ≤ Δ)
    (U₁ U₂ : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 - (stapledPathHolonomy U₂ ℓ η σ).1.1) ≤ Δ) :
    |Real.log (stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U₁ ℓ) -
      Real.log (stapledLinkNorm (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U₂ ℓ)| ≤
      a * Real.sqrt (L.repDim : ℝ) * Δ := by
  let H := carrierRange L
  let sd := Real.sqrt (L.repDim : ℝ)
  have hsd : 0 ≤ sd := Real.sqrt_nonneg _
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
  have hact_diff : ∀ w : H,
      |stapledLinkAct (matrixPlaq L) a U₁ ℓ w - stapledLinkAct (matrixPlaq L) a U₂ ℓ w| ≤
        a * sd * Δ := fun w ↦ by
    simp only [stapledLinkAct_def, ← mul_sub]
    rw [abs_mul, abs_of_nonneg (div_nonneg ha (by norm_num))]
    have hsum : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * w) -
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * w)| ≤
        192 * (sd * Δ) := by
      have hc24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine ((Finset.sum_le_sum (g := fun _ ↦ 24 * (sd * Δ)) fun η hη ↦ ?_)).trans_eq ?_
      · rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine ((Finset.sum_le_sum (g := fun _ ↦ sd * Δ) fun σ _ ↦ ?_)).trans_eq ?_
        · have htr : matrixPlaq L ((stapledPathHolonomy U₁ ℓ η σ)⁻¹ * w) -
              matrixPlaq L ((stapledPathHolonomy U₂ ℓ η σ)⁻¹ * w) =
              (Matrix.trace (((((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1 -
                ((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1)) * w.1.1)).re := by
            unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
            change (Matrix.trace (((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1 * w.1.1)).re -
              (Matrix.trace (((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1 * w.1.1)).re = _
            rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
          rw [htr]
          refine (abs_re_trace_mul_unitary_le_orp2 _ w.1).trans ?_
          have hinv : frobNorm (((stapledPathHolonomy U₁ ℓ η σ)⁻¹).1.1 -
              ((stapledPathHolonomy U₂ ℓ η σ)⁻¹).1.1) =
              frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
                (stapledPathHolonomy U₂ ℓ η σ).1.1) := by
            change frobNorm (((stapledPathHolonomy U₁ ℓ η σ).1.1)ᴴ -
              ((stapledPathHolonomy U₂ ℓ η σ).1.1)ᴴ) = _
            rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
          rw [hinv]
          exact mul_le_mul_of_nonneg_left (hpath η hη σ) hsd
        · simp [Finset.sum_const, Finset.card_univ, hc24, nsmul_eq_mul]
      · simp [Finset.sum_const, card_faceOffsets4D ℓ.2, nsmul_eq_mul]; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 192))]
  have hf_c : ∀ U' : Link4D Nf → H,
      Continuous (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a U' ℓ w)) := fun U' ↦ by
    simp_rw [stapledLinkAct_def]
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
        hH_c.comp (continuous_const.mul continuous_id)))
  have hle_dir : ∀ (Ua Ub : Link4D Nf → H),
      (∀ w : H, stapledLinkAct (matrixPlaq L) a Ua ℓ w ≤
        a * sd * Δ + stapledLinkAct (matrixPlaq L) a Ub ℓ w) →
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ua ℓ) ≤
        a * sd * Δ + Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ub ℓ) :=
    fun Ua Ub hpt ↦ by
      have hint_a : Integrable (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Ua ℓ w))
          (probHaar H) := (hf_c Ua).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Ub ℓ w))
          (probHaar H) := (hf_c Ub).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hm : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ua ℓ ≤
          Real.exp (a * sd * Δ) *
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ub ℓ := by
        unfold stapledLinkNorm
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono hint_a (hint_b.const_mul _) fun w ↦ ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (hpt w)
      have hpos_a := stapledLinkNorm_pos H hH_c a Ua ℓ
      have hpos_b := stapledLinkNorm_pos H hH_c a Ub ℓ
      have hlog := Real.log_le_log hpos_a hm
      rwa [Real.log_mul (Real.exp_pos _).ne' hpos_b.ne', Real.log_exp] at hlog
  have h1 := hle_dir U₁ U₂ fun w ↦ by linarith [(abs_le.mp (hact_diff w)).2]
  have h2 := hle_dir U₂ U₁ fun w ↦ by linarith [(abs_le.mp (hact_diff w)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unitary first-order skew-Hermitian expansion pair `(Up, Um)` around `U₀` at norm scale `N_u`
    with linear factor `d_c` and quadratic remainder factor `e_c`
    (requires no upper cap on `N_u`). -/
private def SkewExpPair_orp2b {d : ℕ} (N_u d_c e_c : ℝ)
    (U₀ Up Um : unitaryGroup (Fin d) ℂ) (K : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Kᴴ = -K ∧
  frobNorm K ≤ d_c * N_u ∧
  frobNorm (Up.1 - U₀.1) ≤ d_c * N_u ∧
  frobNorm (Um.1 - U₀.1) ≤ d_c * N_u ∧
  frobNorm (Up.1 - U₀.1 - U₀.1 * K) ≤ e_c * N_u ^ 2 ∧
  frobNorm (Um.1 - U₀.1 + U₀.1 * K) ≤ e_c * N_u ^ 2

private lemma skewExpPair_const_orp2b {d : ℕ} (N_u : ℝ) (U₀ : unitaryGroup (Fin d) ℂ) :
    SkewExpPair_orp2b N_u 0 0 U₀ U₀ U₀ 0 := by
  refine ⟨by rw [Matrix.conjTranspose_zero, neg_zero], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [frobNorm_zero]

private lemma skewExpPair_single_orp2b {d : ℕ} {N_u : ℝ} (V₀ Up Um : unitaryGroup (Fin d) ℂ)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX_sk : Xᴴ = -X)
    (hX_10 : frobNorm X ≤ 1 / 10) (hX_N : frobNorm X ≤ N_u)
    (hUp : Up.1 = V₀.1 * NormedSpace.exp X)
    (hUm : Um.1 = V₀.1 * NormedSpace.exp (-X)) :
    SkewExpPair_orp2b N_u 2 4 V₀ Up Um X := by
  have hN_nn : 0 ≤ N_u := (frobNorm_nonneg X).trans hX_N
  have h0_10 : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10 := by
    rw [frobNorm_zero]; norm_num
  have hnX_10 : frobNorm (-X) ≤ 1 / 10 := by rwa [frobNorm_neg]
  have had0 : ∀ B : Matrix (Fin d) (Fin d) ℂ, adIntegral 0 B = B := fun B ↦ by
    unfold adIntegral adKer
    have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-(0 : Matrix (Fin d) (Fin d) ℂ))) * B *
        NormedSpace.exp (s • (0 : Matrix (Fin d) (Fin d) ℂ))) = fun _ ↦ B := by
      funext s; simp only [neg_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_mul,
        Matrix.mul_one]
    rw [heq, intervalIntegral.integral_const, sub_zero, one_smul]
  have hp_rem : frobNorm (NormedSpace.exp X - 1 - X) ≤ 4 * N_u ^ 2 := by
    have h1 := exp_add_sub_first_order_le h0_10 hX_10
    simp only [neg_zero, NormedSpace.exp_zero, Matrix.one_mul, zero_add, had0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobNorm_nonneg X) hX_N 2) (by norm_num))
  have hm_rem : frobNorm (NormedSpace.exp (-X) - 1 + X) ≤ 4 * N_u ^ 2 := by
    have h1 := exp_add_sub_first_order_le h0_10 hnX_10
    simp only [neg_zero, NormedSpace.exp_zero, Matrix.one_mul, zero_add, had0,
      frobNorm_neg, sub_neg_eq_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobNorm_nonneg X) hX_N 2) (by norm_num))
  have hp_lin : frobNorm (Up.1 - V₀.1) ≤ 2 * N_u := by
    have hid : Up.1 - V₀.1 = V₀.1 * (NormedSpace.exp X - 1) := by
      rw [hUp, Matrix.mul_sub, Matrix.mul_one]
    rw [hid, frobNorm_unitary_mul_left]
    exact (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hm_lin : frobNorm (Um.1 - V₀.1) ≤ 2 * N_u := by
    have hid : Um.1 - V₀.1 = V₀.1 * (NormedSpace.exp (-X) - 1) := by
      rw [hUm, Matrix.mul_sub, Matrix.mul_one]
    rw [hid, frobNorm_unitary_mul_left]
    have h := frobNorm_exp_sub_one_le (A := -X) (by linarith)
    rw [frobNorm_neg] at h
    exact h.trans (by linarith)
  refine ⟨hX_sk, by linarith [frobNorm_nonneg X], hp_lin, hm_lin, ?_, ?_⟩
  · have hid : Up.1 - V₀.1 - V₀.1 * X = V₀.1 * (NormedSpace.exp X - 1 - X) := by
      rw [hUp, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
    rw [hid, frobNorm_unitary_mul_left]; exact hp_rem
  · have hid : Um.1 - V₀.1 + V₀.1 * X = V₀.1 * (NormedSpace.exp (-X) - 1 + X) := by
      rw [hUm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    rw [hid, frobNorm_unitary_mul_left]; exact hm_rem

private lemma skewExpPair_inv_orp2b {d : ℕ} {N_u d_c e_c : ℝ}
    {U₀ Up Um : unitaryGroup (Fin d) ℂ} {K : Matrix (Fin d) (Fin d) ℂ}
    (h : SkewExpPair_orp2b N_u d_c e_c U₀ Up Um K) :
    SkewExpPair_orp2b N_u d_c e_c U₀⁻¹ Up⁻¹ Um⁻¹
      (-(U₀.1 * K * ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1))) := by
  rcases h with ⟨hK_sk, hK_b, hp_b, hm_b, hp_r, hm_r⟩
  set Ki := -(U₀.1 * K * ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1))
  have hKi_sk : Kiᴴ = -Ki := by
    dsimp only [Ki]
    rw [Matrix.conjTranspose_neg, unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK_sk]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hKi_b : frobNorm Ki ≤ d_c * N_u := by
    dsimp only [Ki]; rw [frobNorm_neg, frobNorm_unitary_conj_orp2]; exact hK_b
  have hinv_diff : ∀ A B : unitaryGroup (Fin d) ℂ,
      frobNorm (((A⁻¹ : unitaryGroup (Fin d) ℂ).1) - ((B⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
        frobNorm (A.1 - B.1) := fun A B ↦ by
    rw [unitary_inv_val_eq_star_orp2, unitary_inv_val_eq_star_orp2, ← Matrix.conjTranspose_sub,
      frobNorm_conjTranspose_orp2]
  have hU0_id : ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * U₀.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel U₀)
  refine ⟨hKi_sk, hKi_b, (hinv_diff Up U₀).trans_le hp_b, (hinv_diff Um U₀).trans_le hm_b, ?_, ?_⟩
  · have hid : ((Up⁻¹ : unitaryGroup (Fin d) ℂ).1) - ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1) -
        ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * Ki = (Up.1 - U₀.1 - U₀.1 * K)ᴴ := by
      dsimp only [Ki]
      rw [Matrix.mul_neg, sub_neg_eq_add,
        ← Matrix.mul_assoc ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1),
        ← Matrix.mul_assoc ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1), hU0_id, Matrix.one_mul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hK_sk,
        Matrix.neg_mul, sub_neg_eq_add, unitary_inv_val_eq_star_orp2,
        unitary_inv_val_eq_star_orp2]
    rw [hid, frobNorm_conjTranspose_orp2]; exact hp_r
  · have hid : ((Um⁻¹ : unitaryGroup (Fin d) ℂ).1) - ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * Ki = (Um.1 - U₀.1 + U₀.1 * K)ᴴ := by
      dsimp only [Ki]
      rw [Matrix.mul_neg, ← sub_eq_add_neg,
        ← Matrix.mul_assoc ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1),
        ← Matrix.mul_assoc ((U₀⁻¹ : unitaryGroup (Fin d) ℂ).1), hU0_id, Matrix.one_mul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hK_sk,
        Matrix.neg_mul, ← sub_eq_add_neg, unitary_inv_val_eq_star_orp2,
        unitary_inv_val_eq_star_orp2]
    rw [hid, frobNorm_conjTranspose_orp2]; exact hm_r

private lemma skewExpPair_mul_orp2b {d : ℕ} {N_u dA eA dB eB : ℝ}
    (hN : 0 ≤ N_u) (hdA : 0 ≤ dA) (_hdB : 0 ≤ dB)
    {A₀ Ap Am B₀ Bp Bm : unitaryGroup (Fin d) ℂ}
    {KA KB : Matrix (Fin d) (Fin d) ℂ}
    (hA : SkewExpPair_orp2b N_u dA eA A₀ Ap Am KA)
    (hB : SkewExpPair_orp2b N_u dB eB B₀ Bp Bm KB) :
    SkewExpPair_orp2b N_u (dA + dB) (eA + eB + dA * dB) (A₀ * B₀) (Ap * Bp) (Am * Bm)
      ((((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * KA * B₀.1) + KB) := by
  rcases hA with ⟨hKA_sk, hKA_b, hAp_b, hAm_b, hAp_r, hAm_r⟩
  rcases hB with ⟨hKB_sk, hKB_b, hBp_b, hBm_b, hBp_r, hBm_r⟩
  set K_AB := (((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * KA * B₀.1) + KB
  have hB0_inv : B₀.1 * ((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
    congrArg Subtype.val (mul_inv_cancel B₀)
  have hKAB_sk : K_ABᴴ = -K_AB := by
    dsimp only [K_AB]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_conjTranspose, hKA_sk, hKB_sk]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hKAB_b : frobNorm K_AB ≤ (dA + dB) * N_u := by
    dsimp only [K_AB]
    have h1 := frobNorm_add_le (((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1) * KA * B₀.1) KB
    rw [frobNorm_unitary_mul_right, frobNorm_unitary_mul_left] at h1
    linarith
  have hlin_p : frobNorm ((Ap * Bp).1 - (A₀ * B₀).1) ≤ (dA + dB) * N_u :=
    (unitary_mul_diff_frobNorm_le_orp2b Ap A₀ Bp B₀).trans (by linarith)
  have hlin_m : frobNorm ((Am * Bm).1 - (A₀ * B₀).1) ≤ (dA + dB) * N_u :=
    (unitary_mul_diff_frobNorm_le_orp2b Am A₀ Bm B₀).trans (by linarith)
  refine ⟨hKAB_sk, hKAB_b, hlin_p, hlin_m, ?_, ?_⟩
  · have hid : (Ap * Bp).1 - (A₀ * B₀).1 - (A₀ * B₀).1 * K_AB =
        (Ap.1 - A₀.1 - A₀.1 * KA) * B₀.1 + A₀.1 * (Bp.1 - B₀.1 - B₀.1 * KB) +
          (Ap.1 - A₀.1) * (Bp.1 - B₀.1) := by
      dsimp only [K_AB]
      change Ap.1 * Bp.1 - A₀.1 * B₀.1 - (A₀.1 * B₀.1) * _ = _
      rw [Matrix.mul_add, ← Matrix.mul_assoc (A₀.1 * B₀.1), ← Matrix.mul_assoc (A₀.1 * B₀.1),
        Matrix.mul_assoc A₀.1 B₀.1 ((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1), hB0_inv, Matrix.mul_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hid]
    have t1 : frobNorm ((Ap.1 - A₀.1 - A₀.1 * KA) * B₀.1) ≤ eA * N_u ^ 2 := by
      rw [frobNorm_unitary_mul_right]; exact hAp_r
    have t2 : frobNorm (A₀.1 * (Bp.1 - B₀.1 - B₀.1 * KB)) ≤ eB * N_u ^ 2 := by
      rw [frobNorm_unitary_mul_left]; exact hBp_r
    have t3 : frobNorm ((Ap.1 - A₀.1) * (Bp.1 - B₀.1)) ≤ (dA * dB) * N_u ^ 2 :=
      ((frobNorm_mul_le _ _).trans (mul_le_mul hAp_b hBp_b (frobNorm_nonneg _)
        (mul_nonneg hdA hN))).trans_eq (by ring)
    have htri1 := frobNorm_add_le
      ((Ap.1 - A₀.1 - A₀.1 * KA) * B₀.1 + A₀.1 * (Bp.1 - B₀.1 - B₀.1 * KB))
      ((Ap.1 - A₀.1) * (Bp.1 - B₀.1))
    have htri2 := frobNorm_add_le
      ((Ap.1 - A₀.1 - A₀.1 * KA) * B₀.1) (A₀.1 * (Bp.1 - B₀.1 - B₀.1 * KB))
    linarith
  · have hid : (Am * Bm).1 - (A₀ * B₀).1 + (A₀ * B₀).1 * K_AB =
        (Am.1 - A₀.1 + A₀.1 * KA) * B₀.1 + A₀.1 * (Bm.1 - B₀.1 + B₀.1 * KB) +
          (Am.1 - A₀.1) * (Bm.1 - B₀.1) := by
      dsimp only [K_AB]
      change Am.1 * Bm.1 - A₀.1 * B₀.1 + (A₀.1 * B₀.1) * _ = _
      rw [Matrix.mul_add, ← Matrix.mul_assoc (A₀.1 * B₀.1), ← Matrix.mul_assoc (A₀.1 * B₀.1),
        Matrix.mul_assoc A₀.1 B₀.1 ((B₀⁻¹ : unitaryGroup (Fin d) ℂ).1), hB0_inv, Matrix.mul_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]; abel
    rw [hid]
    have t1 : frobNorm ((Am.1 - A₀.1 + A₀.1 * KA) * B₀.1) ≤ eA * N_u ^ 2 := by
      rw [frobNorm_unitary_mul_right]; exact hAm_r
    have t2 : frobNorm (A₀.1 * (Bm.1 - B₀.1 + B₀.1 * KB)) ≤ eB * N_u ^ 2 := by
      rw [frobNorm_unitary_mul_left]; exact hBm_r
    have t3 : frobNorm ((Am.1 - A₀.1) * (Bm.1 - B₀.1)) ≤ (dA * dB) * N_u ^ 2 :=
      ((frobNorm_mul_le _ _).trans (mul_le_mul hAm_b hBm_b (frobNorm_nonneg _)
        (mul_nonneg hdA hN))).trans_eq (by ring)
    have htri1 := frobNorm_add_le
      ((Am.1 - A₀.1 + A₀.1 * KA) * B₀.1 + A₀.1 * (Bm.1 - B₀.1 + B₀.1 * KB))
      ((Am.1 - A₀.1) * (Bm.1 - B₀.1))
    have htri2 := frobNorm_add_le
      ((Am.1 - A₀.1 + A₀.1 * KA) * B₀.1) (A₀.1 * (Bm.1 - B₀.1 + B₀.1 * KB))
    linarith

private lemma exists_skewExpPair_inv_orp2b {d : ℕ} {N_u d_c e_c : ℝ}
    {U₀ Up Um : unitaryGroup (Fin d) ℂ}
    (h : ∃ K, SkewExpPair_orp2b N_u d_c e_c U₀ Up Um K) :
    ∃ K', SkewExpPair_orp2b N_u d_c e_c U₀⁻¹ Up⁻¹ Um⁻¹ K' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, skewExpPair_inv_orp2b hK⟩

private lemma exists_skewExpPair_mul_orp2b {d : ℕ} {N_u dA eA dB eB : ℝ}
    (hN : 0 ≤ N_u) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    {A₀ Ap Am B₀ Bp Bm : unitaryGroup (Fin d) ℂ}
    (hA : ∃ KA, SkewExpPair_orp2b N_u dA eA A₀ Ap Am KA)
    (hB : ∃ KB, SkewExpPair_orp2b N_u dB eB B₀ Bp Bm KB) :
    ∃ K', SkewExpPair_orp2b N_u (dA + dB) (eA + eB + dA * dB) (A₀ * B₀) (Ap * Bp) (Am * Bm) K' := by
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨KB, hKB⟩ := hB
  exact ⟨_, skewExpPair_mul_orp2b hN hdA hdB hKA hKB⟩

private lemma re_trace_eq_zero_of_skew_orp2b {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ}
    (hK : Kᴴ = -K) : (Matrix.trace K).re = 0 := by
  have h1 : (Matrix.trace (Kᴴ)).re = (Matrix.trace K).re := by
    rw [Matrix.trace_conjTranspose]; exact Complex.conj_re _
  have h2 : (Matrix.trace (Kᴴ)).re = -(Matrix.trace K).re := by
    rw [hK, Matrix.trace_neg, Complex.neg_re]
  linarith

set_option maxHeartbeats 3200000 in
-- Fixed-volume coordinate fluctuation bound on freeHoleStapledChartNegLogDensity around W_0
private lemma freeHoleChart_canonicalBg_fixedVol_coord_sq_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_0_c : ℝ) (C_eq_vol C_bg_vol : ℕ → ℝ),
      0 < r_0_c ∧ r_0_c ≤ 1 / 400 ∧
      (∀ N_b : ℕ, 0 < C_eq_vol N_b ∧ 0 < C_bg_vol N_b) ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ H_del : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
        {r_sf T_c β : ℝ},
        0 < r_sf → r_sf ≤ 1 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0_c →
        0 ≤ T_c → 1 ≤ β →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + Real.sqrt T_c ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
        let D_f := freeHoleBlockFibreDim L hNf Λ H_del
        let H_0 := freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β
          (canonicalCoarseBg hNf Vc) Vc
        Continuous H_0 ∧
        ∀ i : Fin D_f,
          boxProbExpect D_f (-r_sf) r_sf H_0 (fun x ↦ (x i) ^ 2) ≤
            C_eq_vol Λ.card * (1 + Real.log β) / β + C_bg_vol Λ.card * T_c := by
  obtain ⟨r_0_sc, hr0sc_pos, hr0sc_chart, _, hsc_thm⟩ :=
    freeHoleStapledChartNegLogDensity_midpoint_strong_convex_orp L
  let d := L.repDim
  let m := blockFibreLieDim L
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hca_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  set c_κ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  have hcκ_pos : 0 < c_κ := by dsimp [c_κ]; positivity
  have hkr_pos : 0 < killingRatio L := killingRatio_pos L
  set r_0_c : ℝ := min r_0_sc (1 / 400)
  have hr0c_pos : 0 < r_0_c := lt_min hr0sc_pos (by norm_num)
  let N_vol_fn : ℕ → ℝ := fun N_b ↦ (((81 * N_b * 96 + 8 * N_b + 1 : ℕ) : ℝ))
  let D_max_fn : ℕ → ℝ := fun N_b ↦ (((49 * N_b * m + 1 : ℕ) : ℝ))
  let C_eq_vol : ℕ → ℝ := fun N_b ↦
    (8 / c_κ) * (D_max_fn N_b * (Real.log (4 + 128 * Real.sqrt (d : ℝ) * N_vol_fn N_b *
      (D_max_fn N_b + 1)) + 1) + 2 * D_max_fn N_b +
        (Real.log (2 + killingRatio L) + 1) + 2) + 1
  let C_bg_vol : ℕ → ℝ := fun N_b ↦
    2 * (32 * N_vol_fn N_b / c_κ) ^ 2 + 1
  have hC_pos : ∀ N_b : ℕ, 0 < C_eq_vol N_b ∧ 0 < C_bg_vol N_b := fun N_b ↦ by
    have hD1 : 1 ≤ D_max_fn N_b := by dsimp [D_max_fn]; exact_mod_cast Nat.succ_pos _
    have hN1 : 1 ≤ N_vol_fn N_b := by dsimp [N_vol_fn]; exact_mod_cast Nat.succ_pos _
    have hlog1 : 0 ≤ Real.log (4 + 128 * Real.sqrt (d : ℝ) * N_vol_fn N_b *
        (D_max_fn N_b + 1)) := by
      have hnn : 0 ≤ 128 * Real.sqrt (d : ℝ) * N_vol_fn N_b * (D_max_fn N_b + 1) := by positivity
      exact Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (2 + killingRatio L) := Real.log_nonneg (by linarith)
    exact ⟨by dsimp [C_eq_vol]; positivity, by dsimp [C_bg_vol]; positivity⟩
  refine ⟨r_0_c, C_eq_vol, C_bg_vol, hr0c_pos, min_le_right _ _, hC_pos, ?_⟩
  intro Nc Nf _ _ hNf Λ H_del Vc r_sf T_c β hrsf_pos hrsf_le1 hrm_le hTc_nn hβ1 hcap hVc D_f H_0
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  set a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
  have ha_le1 : a_ker ≤ 1 := ha_max.trans (by
    have : (1 : ℝ) ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by nlinarith
    exact (div_le_one (by positivity)).mpr this)
  have ha_le_β : a ≤ β := by dsimp [a]; nlinarith
  set W_0 := canonicalCoarseBg hNf Vc
  set V_0 := nonTreeBgToGroupField L W_0
  obtain ⟨_, hplaq_ref, _⟩ := canonicalCoarseRefField_stapledPath_and_plaq_orp L hNf Vc
  have hplaq_0 : ∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_0 p).1.1 - 1) ≤ 2 * Real.sqrt T_c := fun p _ hp_col ↦ by
    have hhol : plaquetteHolonomy4D V_0 p =
        carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p) := by
      unfold plaquetteHolonomy4D
      simp only [V_0, W_0, ← carrierOnto_canonicalCoarseRefField_eq_orp L hNf Vc, map_mul, map_inv]
    rw [hhol]
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
      (carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p))
    have hpd : (d : ℝ) - matrixPlaq L
        (carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p)) ≤ T_c := by
      rw [← wilsonPlaq_eq_matrixPlaq L]
      have h1 : pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p) ≤ T_c :=
        (hplaq_ref p).trans (hVc _ hp_col)
      unfold pairDeficit at h1; rw [inv_one, one_mul] at h1; exact h1
    have hsq : frobNorm ((carrierOnto L
        (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p)).1.1 - 1) ^ 2 ≤
        (2 * Real.sqrt T_c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hTc_nn]; linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have halign_0 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ \ regActiveCoarseLinks Nc H_del,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 → ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_0 ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (0 : ℝ) := fun ℓ _ η hη σ ↦ by
    rw [(canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1, inv_mul_cancel]
    have h1 : ((1 : H).1.1 : Matrix (Fin d) (Fin d) ℂ) - 1 = 0 := sub_self 1
    rw [h1, frobNorm_zero]; norm_num
  have hcap0 : 2 * Real.sqrt (m : ℝ) * r_sf + Real.sqrt T_c + 0 ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) := by rwa [add_zero]
  obtain ⟨hκ_pos, hH0_c, hH0_mc⟩ := hsc_thm hNf Λ H_del W_0 Vc ha_pos ha_max hβ_pos.le
    hrsf_pos.le (Real.sqrt_nonneg _) le_rfl (hrm_le.trans (min_le_left _ _))
    hplaq_0 halign_0 hcap0
  refine ⟨hH0_c, fun i_goal ↦ ?_⟩
  set κ := kappaStapledChart L a_ker β
  have hκ_ge : c_κ * β ≤ κ := by
    dsimp [κ, c_κ]; unfold kappaStapledChart; linarith
  have hrm_400 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 400 := hrm_le.trans (min_le_right _ _)
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedFreeHoleToGlobalVec_laws_orp L hNf Λ H_del
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic_orp2 L Nc Nf
  have hDf_le : (D_f : ℝ) ≤ D_max_fn Λ.card := by
    have hcard_f : Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del) ≤ 49 * Λ.card := by
      let f_in : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del → NonTreeIn4D Nc Nf hNf Λ :=
        fun u ↦ ⟨u.1, u.2.1⟩
      have hinj : Function.Injective f_in := fun u₁ u₂ h ↦
        Subtype.ext (by exact congrArg (fun v : NonTreeIn4D Nc Nf hNf Λ ↦ v.1) h)
      calc Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
          ≤ Fintype.card (NonTreeIn4D Nc Nf hNf Λ) := Fintype.card_le_of_injective f_in hinj
        _ = 49 * Λ.card := card_nonTreeIn4D_eq_fortyNine_mul hNf Λ
    have hnat : D_f ≤ 49 * Λ.card * m + 1 :=
      (Nat.mul_le_mul_right m hcard_f).trans (Nat.le_succ _)
    dsimp only [D_max_fn]
    exact_mod_cast hnat
  let P_col : Finset (Plaquette4D Nf) :=
    ((plaqTouchesRegion hNf H_del)ᶜ).filter (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ)
  let L_act_set : Finset (Link4D Nc) :=
    regActiveCoarseLinks Nc Λ \ regActiveCoarseLinks Nc H_del
  have hPcol_card : (P_col.card : ℝ) ≤ (((81 * Λ.card * 96 : ℕ) : ℝ)) := by
    have hsub_p : P_col ⊆ (regCollarBlocks Nc 1 Λ).biUnion (blockPlaqFinset hNf) := fun p hp ↦
      Finset.mem_biUnion.mpr ⟨fineBlock4D hNf p.1, (Finset.mem_filter.mp hp).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
    have h96 : ∀ z : Site4D Nc, (blockPlaqFinset hNf z).card ≤ 96 := fun z ↦ by
      rw [blockPlaqFinset_eq_cellPlaqFinset_orp hNf z]
      unfold cellPlaqFinset
      refine Finset.card_image_le.trans ?_
      have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
      have hc6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
      simp [hc16, hc6]
    have hnat : P_col.card ≤ 81 * Λ.card * 96 := by
      calc P_col.card
          ≤ ((regCollarBlocks Nc 1 Λ).biUnion (blockPlaqFinset hNf)).card :=
            Finset.card_le_card hsub_p
        _ ≤ ∑ z ∈ regCollarBlocks Nc 1 Λ, (blockPlaqFinset hNf z).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ regCollarBlocks Nc 1 Λ, 96 := Finset.sum_le_sum fun z _ ↦ h96 z
        _ = (regCollarBlocks Nc 1 Λ).card * 96 := by simp [Finset.sum_const]
        _ ≤ ((2 * 1 + 1) ^ 4 * Λ.card) * 96 :=
            Nat.mul_le_mul_right 96 (card_regCollarBlocks_le_orp2b 1 Λ)
        _ = 81 * Λ.card * 96 := by ring
    exact_mod_cast hnat
  have hLact_card : (L_act_set.card : ℝ) ≤ (((8 * Λ.card : ℕ) : ℝ)) := by
    have hnat : L_act_set.card ≤ 8 * Λ.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        (GoodRemainderPocketWeightAndConnectedBadPocketBound4D.card_regActiveCoarseLinks_le Nc Λ)
    exact_mod_cast hnat
  have hPL_vol : (P_col.card : ℝ) + (L_act_set.card : ℝ) ≤ N_vol_fn Λ.card := by
    dsimp [N_vol_fn]; push_cast at hPcol_card hLact_card ⊢; linarith
  have hlink_lip : ∀ {x_f y_f : Fin D_f → ℝ},
      (∀ j, x_f j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y_f j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ e : Link4D Nf,
        frobNorm ((blockFibreGroupField L Nc Nf V_0
            (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) e).1.1 -
          (blockFibreGroupField L Nc Nf V_0
            (embedFreeHoleToGlobalVec L hNf Λ H_del y_f) e).1.1) ≤
        (3 / 2 : ℝ) * Real.sqrt (∑ j : Fin D_f, (x_f j - y_f j) ^ 2) :=
    fun {x_f y_f} hx hy e ↦ by
      set Nxy := Real.sqrt (∑ j : Fin D_f, (x_f j - y_f j) ^ 2)
      have hN_nn : 0 ≤ Nxy := Real.sqrt_nonneg _
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        by_cases hw : fineBlock4D hNf e.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del e
        · rw [coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del x_f ⟨e, he⟩ hw,
            coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del y_f ⟨e, he⟩ hw]
          set k_f := freeHoleIndexEquiv hNf Λ H_del ⟨⟨e, he⟩, hw⟩
          have h10 : ∀ {v : Fin D_f → ℝ}, (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) →
              ‖WithLp.toLp 2 (coordBlockSlice v k_f)‖ ≤ 1 / 10 := fun {v} hv ↦ by
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k_f)‖ ^ 2 ≤
                (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
              calc ∑ r : Fin m, (coordBlockSlice v k_f r) ^ 2
                  ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦
                    sq_le_sq' (hv _).1 (hv _).2
                _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (hrm_400.trans (by norm_num))
          have hmul_u : ((V_0 e * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k_f))).1.1 -
              (V_0 e * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice y_f k_f))).1.1) =
              (V_0 e).1.1 * ((expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_f k_f))).1.1 -
                (expEucl H hCl (WithLp.toLp 2 (coordBlockSlice y_f k_f))).1.1) := by
            change (V_0 e).1.1 * _ - (V_0 e).1.1 * _ = _; rw [← Matrix.mul_sub]
          rw [hmul_u, frobNorm_unitary_mul_left]
          have hbi := (expEucl_biLipschitz_tenth H hCl (h10 hx) (h10 hy)).2
          have hslice_le : ‖WithLp.toLp 2 (coordBlockSlice x_f k_f) -
              WithLp.toLp 2 (coordBlockSlice y_f k_f)‖ ≤ Nxy := by
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice x_f k_f) -
                WithLp.toLp 2 (coordBlockSlice y_f k_f)‖ ^ 2 ≤ Nxy ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq,
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              simp only [PiLp.sub_apply]
              have hsub_eq : embedFreeHoleToGlobalVec L hNf Λ H_del (x_f - y_f) =
                  embedFreeHoleToGlobalVec L hNf Λ H_del x_f -
                    embedFreeHoleToGlobalVec L hNf Λ H_del y_f := by
                have h1 : x_f - y_f = x_f + (-1 : ℝ) • y_f := by
                  funext j; simp [sub_eq_add_neg]
                rw [h1, hemb_add, hemb_smul]; funext j; dsimp; ring
              have hpi : (∑ j : Fin D_f, (x_f j - y_f j) ^ 2) =
                  ∑ j : Fin D_f, ((x_f - y_f) j) ^ 2 := rfl
              rw [hpi, ← hemb_norm (x_f - y_f), hsub_eq]
              have hpar := hf_parseval (embedFreeHoleToGlobalVec L hNf Λ H_del x_f -
                embedFreeHoleToGlobalVec L hNf Λ H_del y_f)
              have hsingle := Finset.single_le_sum
                (f := fun e' : Link4D Nf ↦ frobNorm (blockFibreLieField L Nc Nf
                  (embedFreeHoleToGlobalVec L hNf Λ H_del x_f -
                    embedFreeHoleToGlobalVec L hNf Λ H_del y_f) e') ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
              have he_norm : frobNorm (blockFibreLieField L Nc Nf
                  (embedFreeHoleToGlobalVec L hNf Λ H_del x_f -
                    embedFreeHoleToGlobalVec L hNf Λ H_del y_f) e) ^ 2 =
                  ∑ r : Fin m, (coordBlockSlice x_f k_f r - coordBlockSlice y_f k_f r) ^ 2 := by
                unfold blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
                rw [dite_eq_left he, frobNorm_chartToLie, EuclideanSpace.real_norm_sq_eq,
                  ← hsub_eq,
                  coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del (x_f - y_f) ⟨e, he⟩ hw]
                rfl
              rw [he_norm] at hsingle
              exact hsingle.trans_eq hpar
            exact (abs_le_of_sq_le_sq' hsq hN_nn).2
          exact hbi.trans (mul_le_mul_of_nonneg_left hslice_le (by norm_num))
        · rw [coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del x_f ⟨e, he⟩ hw,
            coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del y_f ⟨e, he⟩ hw,
            sub_self, frobNorm_zero]
          positivity
      · rw [dite_eq_right he, dite_eq_right he, sub_self, frobNorm_zero]; positivity
  have hplaq_out_eq : ∀ (x_f y_f : Fin D_f → ℝ) (p : Plaquette4D Nf),
      fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ →
      plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_0
          (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)) p =
        plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_0
          (embedFreeHoleToGlobalVec L hNf Λ H_del y_f)) p := fun x_f y_f p hout ↦ by
    have hnot_Λ : ∀ (y_s : Site4D Nf),
        siteInfDist (fineBlock4D hNf p.1) (fineBlock4D hNf y_s) ≤ 1 →
        fineBlock4D hNf y_s ∉ Λ := fun y_s hd hin ↦
      hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf y_s, hin, hd⟩)
    have hstep1 : ∀ μ : Fin 4,
        siteInfDist (fineBlock4D hNf p.1) (fineBlock4D hNf (shiftSite4D p.1 μ)) ≤ 1 := fun μ ↦ by
      rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 μ with heq | hsh
      · rw [heq, siteInfDist_self]; omega
      · rw [hsh]; exact siteInfDist_shiftSite4D_le_one _ μ
    have hlink_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
        blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) e =
          blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del y_f) e :=
      fun e he ↦ by
        rw [(hemb_ext V_0 x_f e (fun h ↦ he h.1)).2, (hemb_ext V_0 y_f e (fun h ↦ he h.1)).2]
    unfold plaquetteHolonomy4D; dsimp only
    rw [hlink_eq (p.1, p.2.1.1) (hnot_Λ p.1 (by rw [siteInfDist_self]; omega)),
      hlink_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hnot_Λ _ (hstep1 p.2.1.1)),
      hlink_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hnot_Λ _ (hstep1 p.2.1.2)),
      hlink_eq (p.1, p.2.1.2) (hnot_Λ p.1 (by rw [siteInfDist_self]; omega))]
  have hker_out_eq : ∀ (x_f y_f : Fin D_f → ℝ) (ℓ : Link4D Nc),
      ℓ ∉ regActiveCoarseLinks Nc Λ →
      stapledLinkKer H (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del x_f))
          ℓ (carrierOnto L (Vc ℓ)) =
        stapledLinkKer H (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del y_f))
          ℓ (carrierOnto L (Vc ℓ)) := fun x_f y_f ℓ hout ↦ by
    have hz0 : ℓ.1 ∉ Λ := fun h ↦ hout (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
    have hz1 : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦
      hout (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
    refine (stapledLinkKer_congr_pair H hNf (matrixPlaq L) a ℓ (fun e he ↦ ?_) _).2.2
    have hnot : fineBlock4D hNf e.1 ∉ Λ := by
      rcases he with h0 | h1 <;> [rw [h0]; rw [h1]] <;> assumption
    rw [(hemb_ext V_0 x_f e (fun h ↦ hnot h.1)).2, (hemb_ext V_0 y_f e (fun h ↦ hnot h.1)).2]
  have hstap_diff_le : ∀ {Ua Ub : Link4D Nf → H} {B_l : ℝ}, 0 ≤ B_l →
      (∀ e : Link4D Nf, frobNorm ((Ua e).1.1 - (Ub e).1.1) ≤ B_l) →
      ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        frobNorm ((stapledPathHolonomy Ua ℓ η σ).1.1 - (stapledPathHolonomy Ub ℓ η σ).1.1) ≤
          10 * B_l := fun {Ua Ub B_l} hBl hlink ℓ η σ ↦ by
    have hcs : ∀ (s : Site4D Nf) (ν : Fin 4) (b : Bool),
        frobNorm ((condStepHol Ua s ν b).1.1 - (condStepHol Ub s ν b).1.1) ≤ B_l :=
      fun s ν b ↦ by
        cases b
        · simp only [condStepHol, Bool.cond_false, sub_self, frobNorm_zero]; exact hBl
        · exact hlink (s, ν)
    have hfwd : ∀ s0 : Site4D Nf,
        frobNorm ((fwdTransPath Ua s0 η σ).1.1 - (fwdTransPath Ub s0 η σ).1.1) ≤ 4 * B_l :=
      fun s0 ↦ by
        unfold fwdTransPath; dsimp only
        set y1 := condStepSite s0 (σ 0) (η (σ 0))
        set y2 := condStepSite y1 (σ 1) (η (σ 1))
        set y3 := condStepSite y2 (σ 2) (η (σ 2))
        have m1 := carrier_mul_diff_frobNorm_le_orp2b L
          (condStepHol Ua s0 (σ 0) (η (σ 0)) * condStepHol Ua y1 (σ 1) (η (σ 1)) *
            condStepHol Ua y2 (σ 2) (η (σ 2)))
          (condStepHol Ub s0 (σ 0) (η (σ 0)) * condStepHol Ub y1 (σ 1) (η (σ 1)) *
            condStepHol Ub y2 (σ 2) (η (σ 2)))
          (condStepHol Ua y3 (σ 3) (η (σ 3))) (condStepHol Ub y3 (σ 3) (η (σ 3)))
        have m2 := carrier_mul_diff_frobNorm_le_orp2b L
          (condStepHol Ua s0 (σ 0) (η (σ 0)) * condStepHol Ua y1 (σ 1) (η (σ 1)))
          (condStepHol Ub s0 (σ 0) (η (σ 0)) * condStepHol Ub y1 (σ 1) (η (σ 1)))
          (condStepHol Ua y2 (σ 2) (η (σ 2))) (condStepHol Ub y2 (σ 2) (η (σ 2)))
        have m3 := carrier_mul_diff_frobNorm_le_orp2b L
          (condStepHol Ua s0 (σ 0) (η (σ 0))) (condStepHol Ub s0 (σ 0) (η (σ 0)))
          (condStepHol Ua y1 (σ 1) (η (σ 1))) (condStepHol Ub y1 (σ 1) (η (σ 1)))
        linarith [hcs s0 (σ 0) (η (σ 0)), hcs y1 (σ 1) (η (σ 1)),
          hcs y2 (σ 2) (η (σ 2)), hcs y3 (σ 3) (η (σ 3))]
    have hlts : ∀ s : Site4D Nf,
        frobNorm ((longTwoStep Ua s ℓ.2).1.1 - (longTwoStep Ub s ℓ.2).1.1) ≤ 2 * B_l :=
      fun s ↦ by
        unfold longTwoStep
        exact (carrier_mul_diff_frobNorm_le_orp2b L
          (Ua (s, ℓ.2)) (Ub (s, ℓ.2))
          (Ua (shiftSite4D s ℓ.2, ℓ.2)) (Ub (shiftSite4D s ℓ.2, ℓ.2))).trans
          (by linarith [hlink (s, ℓ.2), hlink (shiftSite4D s ℓ.2, ℓ.2)])
    unfold stapledPathHolonomy
    have p1 := carrier_mul_diff_frobNorm_le_orp2b L
      (fwdTransPath Ua (dblSite4D ℓ.1) η σ * longTwoStep Ua (blockSite4D ℓ.1 η) ℓ.2)
      (fwdTransPath Ub (dblSite4D ℓ.1) η σ * longTwoStep Ub (blockSite4D ℓ.1 η) ℓ.2)
      ((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
      ((fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
    have p2 := carrier_mul_diff_frobNorm_le_orp2b L
      (fwdTransPath Ua (dblSite4D ℓ.1) η σ) (fwdTransPath Ub (dblSite4D ℓ.1) η σ)
      (longTwoStep Ua (blockSite4D ℓ.1 η) ℓ.2) (longTwoStep Ub (blockSite4D ℓ.1 η) ℓ.2)
    have hinv_f : frobNorm ((((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1) -
        (((fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1)) =
        frobNorm ((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1 -
          (fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1) := by
      change frobNorm (((fwdTransPath Ua _ η σ).1.1)ᴴ - ((fwdTransPath Ub _ η σ).1.1)ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
    rw [hinv_f] at p1
    linarith [hfwd (dblSite4D ℓ.1), hlts (blockSite4D ℓ.1 η),
      hfwd (dblSite4D (shiftSite4D ℓ.1 ℓ.2))]
  set L_act := 64 * Real.sqrt (d : ℝ) * N_vol_fn Λ.card * β
  set C_jac := 2 * D_max_fn Λ.card
  have hH0_osc : ∀ x_f y_f : Fin D_f → ℝ,
      (∀ j, x_f j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y_f j ∈ Set.Icc (-r_sf) r_sf) →
      |H_0 x_f - H_0 y_f| ≤
        L_act * Real.sqrt (∑ j : Fin D_f, (x_f j - y_f j) ^ 2) + C_jac := fun x_f y_f hx hy ↦ by
    set Nxy := Real.sqrt (∑ j : Fin D_f, (x_f j - y_f j) ^ 2)
    have hN_nn : 0 ≤ Nxy := Real.sqrt_nonneg _
    let Ux := blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)
    let Uy := blockFibreGroupField L Nc Nf V_0 (embedFreeHoleToGlobalVec L hNf Λ H_del y_f)
    have hll := hlink_lip hx hy
    have hpl_diff : |(-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Ux p))) -
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Uy p)))| ≤
        6 * Real.sqrt (d : ℝ) * (P_col.card : ℝ) * β * Nxy := by
      have hsub : (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Ux p)) -
          (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Uy p)) =
          ∑ p ∈ P_col, (matrixPlaq L (plaquetteHolonomy4D Ux p) -
            matrixPlaq L (plaquetteHolonomy4D Uy p)) := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
          have hout : fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ := fun hc ↦
            hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
          rw [hplaq_out_eq x_f y_f p hout, sub_self]).symm
      have hrw : (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Ux p))) -
          (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Uy p))) =
          -(β * ((∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Ux p)) -
          (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Uy p)))) := by ring
      rw [hrw, hsub, abs_neg, abs_mul, abs_of_pos hβ_pos]
      have hpt : ∀ p ∈ P_col,
          |matrixPlaq L (plaquetteHolonomy4D Ux p) - matrixPlaq L (plaquetteHolonomy4D Uy p)| ≤
            6 * Real.sqrt (d : ℝ) * Nxy := fun p _ ↦ by
        have htr : matrixPlaq L (plaquetteHolonomy4D Ux p) -
            matrixPlaq L (plaquetteHolonomy4D Uy p) =
            (Matrix.trace (((plaquetteHolonomy4D Ux p).1.1 -
              (plaquetteHolonomy4D Uy p).1.1) * (1 : unitaryGroup (Fin d) ℂ).1)).re := by
          unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
          dsimp only; rw [Submonoid.coe_one, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
        rw [htr]
        refine (abs_re_trace_mul_unitary_le_orp2 _ 1).trans ?_
        unfold plaquetteHolonomy4D; dsimp only
        have m1 := carrier_mul_diff_frobNorm_le_orp2b L
          (Ux (p.1, p.2.1.1) * Ux (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (Ux (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
          (Uy (p.1, p.2.1.1) * Uy (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (Uy (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
          ((Ux (p.1, p.2.1.2))⁻¹) ((Uy (p.1, p.2.1.2))⁻¹)
        have m2 := carrier_mul_diff_frobNorm_le_orp2b L
          (Ux (p.1, p.2.1.1) * Ux (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          (Uy (p.1, p.2.1.1) * Uy (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          ((Ux (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
          ((Uy (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        have m3 := carrier_mul_diff_frobNorm_le_orp2b L
          (Ux (p.1, p.2.1.1)) (Uy (p.1, p.2.1.1))
          (Ux (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (Uy (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        have hinv_e : ∀ e : Link4D Nf,
            frobNorm (((Ux e)⁻¹).1.1 - ((Uy e)⁻¹).1.1) = frobNorm ((Ux e).1.1 - (Uy e).1.1) :=
          fun e ↦ by
            change frobNorm (((Ux e).1.1)ᴴ - ((Uy e).1.1)ᴴ) = _
            rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
        rw [hinv_e] at m1 m2
        have h4 : frobNorm (((Ux (p.1, p.2.1.1) * Ux (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (Ux (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (Ux (p.1, p.2.1.2))⁻¹).1.1) -
          ((Uy (p.1, p.2.1.1) * Uy (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (Uy (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (Uy (p.1, p.2.1.2))⁻¹).1.1)) ≤
            6 * Nxy := by
          linarith [m1, m2, m3, hll (p.1, p.2.1.1), hll (shiftSite4D p.1 p.2.1.1, p.2.1.2),
            hll (shiftSite4D p.1 p.2.1.2, p.2.1.1), hll (p.1, p.2.1.2)]
        exact (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans_eq (by ring)
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      exact (mul_le_mul_of_nonneg_left hs hβ_pos.le).trans_eq (by ring)
    have hker_diff : |(∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)))) -
        (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ))))| ≤
        30 * Real.sqrt (d : ℝ) * (L_act_set.card : ℝ) * β * Nxy := by
      have hsub_s : L_act_set ⊆ (regActiveCoarseLinks Nc H_del)ᶜ := fun ℓ hℓ ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hℓ).2
      have hsub : (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)))) -
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)))) =
          ∑ ℓ ∈ L_act_set,
            (Real.log (stapledLinkKer H (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ))) -
              Real.log (stapledLinkKer H (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)))) := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_subset hsub_s fun ℓ hℓ hnot ↦ by
          have hout : ℓ ∉ regActiveCoarseLinks Nc Λ := fun ha_in ↦
            hnot (Finset.mem_sdiff.mpr ⟨ha_in, Finset.mem_compl.mp hℓ⟩)
          rw [hker_out_eq x_f y_f ℓ hout, sub_self]).symm
      rw [hsub]
      have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
      have hpt : ∀ ℓ ∈ L_act_set,
          |Real.log (stapledLinkKer H (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer H (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)))| ≤
            30 * Real.sqrt (d : ℝ) * β * Nxy := fun ℓ _ ↦ by
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_c a Ux ℓ).ne',
          Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_c a Uy ℓ).ne',
          Real.log_exp, Real.log_exp]
        have hsp : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((stapledPathHolonomy Ux ℓ η σ).1.1 - (stapledPathHolonomy Uy ℓ η σ).1.1) ≤
              15 * Nxy := fun η _ σ ↦
          (hstap_diff_le (by positivity) hll ℓ η σ).trans_eq (by ring)
        have hln := abs_log_stapledLinkNorm_diff_le_orp2b L ha_nn (by positivity) Ux Uy ℓ hsp
        have hact : |stapledLinkAct (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)) -
            stapledLinkAct (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ))| ≤
            a * Real.sqrt (d : ℝ) * (15 * Nxy) := by
          simp only [stapledLinkAct_def, ← mul_sub]
          rw [abs_mul, abs_of_nonneg (div_nonneg ha_nn (by norm_num))]
          have hs : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy Ux ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)) -
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy Uy ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ))| ≤
              192 * (Real.sqrt (d : ℝ) * (15 * Nxy)) := by
            have hc24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine ((Finset.sum_le_sum (g := fun _ ↦ 24 * (Real.sqrt (d : ℝ) * (15 * Nxy)))
              fun η hη ↦ ?_)).trans_eq ?_
            · rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine ((Finset.sum_le_sum (g := fun _ ↦ Real.sqrt (d : ℝ) * (15 * Nxy))
                fun σ _ ↦ ?_)).trans_eq ?_
              · have htr : matrixPlaq L ((stapledPathHolonomy Ux ℓ η σ)⁻¹ *
                      carrierOnto L (Vc ℓ)) -
                    matrixPlaq L ((stapledPathHolonomy Uy ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)) =
                    (Matrix.trace (((((stapledPathHolonomy Ux ℓ η σ)⁻¹).1.1 -
                      ((stapledPathHolonomy Uy ℓ η σ)⁻¹).1.1)) *
                        (carrierOnto L (Vc ℓ)).1.1)).re := by
                  unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
                  change (Matrix.trace (((stapledPathHolonomy Ux ℓ η σ)⁻¹).1.1 *
                      (carrierOnto L (Vc ℓ)).1.1)).re -
                    (Matrix.trace (((stapledPathHolonomy Uy ℓ η σ)⁻¹).1.1 *
                      (carrierOnto L (Vc ℓ)).1.1)).re = _
                  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
                rw [htr]
                refine (abs_re_trace_mul_unitary_le_orp2 _ (carrierOnto L (Vc ℓ)).1).trans ?_
                have hinv : frobNorm (((stapledPathHolonomy Ux ℓ η σ)⁻¹).1.1 -
                    ((stapledPathHolonomy Uy ℓ η σ)⁻¹).1.1) =
                    frobNorm ((stapledPathHolonomy Ux ℓ η σ).1.1 -
                      (stapledPathHolonomy Uy ℓ η σ).1.1) := by
                  change frobNorm (((stapledPathHolonomy Ux ℓ η σ).1.1)ᴴ -
                    ((stapledPathHolonomy Uy ℓ η σ).1.1)ᴴ) = _
                  rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
                rw [hinv]
                exact mul_le_mul_of_nonneg_left (hsp η hη σ) (Real.sqrt_nonneg _)
              · simp [Finset.sum_const, Finset.card_univ, hc24, nsmul_eq_mul]
            · simp [Finset.sum_const, card_faceOffsets4D ℓ.2, nsmul_eq_mul]; ring
          nlinarith [mul_le_mul_of_nonneg_left hs (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))]
        have htri : |(stapledLinkAct (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ)) -
            (stapledLinkAct (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ))| ≤
            |stapledLinkAct (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)) -
              stapledLinkAct (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ))| +
            |Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ)| := by
          have he : (stapledLinkAct (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)) -
                Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ)) -
              (stapledLinkAct (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)) -
                Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ)) =
              (stapledLinkAct (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)) -
                stapledLinkAct (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ))) -
              (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Ux ℓ) -
                Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uy ℓ)) := by ring
          rw [he]; exact abs_sub _ _
        have ha_b : a * Real.sqrt (d : ℝ) * (15 * Nxy) ≤ 15 * Real.sqrt (d : ℝ) * β * Nxy := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hN_nn, ha_le_β]
        linarith
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      exact hs.trans_eq (by ring)
    have hjac_diff : |haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) -
        haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del y_f)| ≤ C_jac := by
      have hjac_bd : ∀ {v_f : Fin D_f → ℝ}, (∀ j, v_f j ∈ Set.Icc (-r_sf) r_sf) →
          |haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del v_f)| ≤
            (D_f : ℝ) := fun {v_f} hv_f ↦ by
        set v := embedFreeHoleToGlobalVec L hNf Λ H_del v_f
        have hsum_split : haarJacobianChartSum L Nc Nf v =
            ∑ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
              Real.log (max ((1 / 2 : ℝ) ^ m)
                (haarExpJacobian (chartToLie H hCl
                  (WithLp.toLp 2 (coordBlockSlice v_f (freeHoleIndexEquiv hNf Λ H_del u)))))) := by
          unfold haarJacobianChartSum
          rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)]
          let eqvS := Equiv.sumCompl
            (fun w : NonTreeLink4D Nc Nf ↦
              fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)
          rw [← Equiv.sum_comp eqvS, Fintype.sum_sum_type]
          dsimp only [eqvS, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          have h2 : (∑ w' : {w : NonTreeLink4D Nc Nf //
                ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)},
              Real.log (max ((1 / 2 : ℝ) ^ m) (haarExpJacobian (chartToLie H hCl
                (WithLp.toLp 2 (coordBlockSlice v (nonTreeIndexEquiv Nc Nf w'.1))))))) = 0 :=
            Finset.sum_eq_zero fun w' _ ↦ by
              rw [coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del v_f w'.1 w'.2]
              have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext j; rfl
              rw [h0, map_zero, haarExpJacobian_zero,
                max_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), Real.log_one]
          change _ + (∑ w' : {w : NonTreeLink4D Nc Nf //
                ¬ (fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1)},
              Real.log (max ((1 / 2 : ℝ) ^ m) (haarExpJacobian (chartToLie H hCl
                (WithLp.toLp 2 (coordBlockSlice v (nonTreeIndexEquiv Nc Nf w'.1))))))) = _
          rw [h2, add_zero]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change Real.log (max ((1 / 2 : ℝ) ^ m) (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice v (nonTreeIndexEquiv Nc Nf u.1)))))) = _
          rw [coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del v_f u.1 u.2]
        rw [hsum_split]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
            |Real.log (max ((1 / 2 : ℝ) ^ m)
              (haarExpJacobian (chartToLie H hCl
                (WithLp.toLp 2 (coordBlockSlice v_f (freeHoleIndexEquiv hNf Λ H_del u))))))| ≤
              (m : ℝ) := fun u ↦ by
          set X := chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice v_f (freeHoleIndexEquiv hNf Λ H_del u)))
          have hX10 : frobNorm X.1 ≤ 1 / 10 := by
            dsimp only [X]; rw [frobNorm_chartToLie]
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v_f
                (freeHoleIndexEquiv hNf Λ H_del u))‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
              calc ∑ r : Fin m, (coordBlockSlice v_f (freeHoleIndexEquiv hNf Λ H_del u) r) ^ 2
                  ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦
                    sq_le_sq' (hv_f _).1 (hv_f _).2
                _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (hrm_400.trans (by norm_num))
          have hlb := inv_two_pow_le_haarExpJacobian hX10
          rw [max_eq_right hlb]
          have hub : haarExpJacobian X ≤ 1 := (haarExpJacobian_le_one hX10).2
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.add_one_le_exp 1
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
            exact (Real.log_le_log zero_lt_two he2).trans_eq (Real.log_exp 1)
          have hpos_j := haarExpJacobian_pos hX10
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have h1 := Real.log_le_log (by positivity) hlb
            rw [Real.log_pow, one_div, Real.log_inv] at h1
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          · exact (Real.log_nonpos hpos_j.le hub).trans (Nat.cast_nonneg m)
        refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul, D_f, freeHoleBlockFibreDim, m]
      dsimp only [C_jac]
      exact (abs_sub _ _).trans (by linarith [hjac_bd hx, hjac_bd hy, hDf_le])
    dsimp only [H_0]; unfold freeHoleStapledChartNegLogDensity
    dsimp only
    set A1 := -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D Ux p))
    set A2 := -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D Uy p))
    set B1 := ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      Real.log (stapledLinkKer H (matrixPlaq L) a Ux ℓ (carrierOnto L (Vc ℓ)))
    set B2 := ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      Real.log (stapledLinkKer H (matrixPlaq L) a Uy ℓ (carrierOnto L (Vc ℓ)))
    set J1 := haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del x_f)
    set J2 := haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del y_f)
    have hsplit : (A1 - B1 - J1) - (A2 - B2 - J2) = (A1 - A2) - (B1 - B2) - (J1 - J2) := by ring
    rw [hsplit]
    have ht1 := abs_sub ((A1 - A2) - (B1 - B2)) (J1 - J2)
    have ht2 := abs_sub (A1 - A2) (B1 - B2)
    have hvol_mul : (6 * (P_col.card : ℝ) + 30 * (L_act_set.card : ℝ)) *
        (Real.sqrt (d : ℝ) * β * Nxy) ≤ L_act * Nxy := by
      dsimp only [L_act]
      have hcoef : 6 * (P_col.card : ℝ) + 30 * (L_act_set.card : ℝ) ≤ 64 * N_vol_fn Λ.card := by
        have hp_nn : (0 : ℝ) ≤ P_col.card := Nat.cast_nonneg _
        have hl_nn : (0 : ℝ) ≤ L_act_set.card := Nat.cast_nonneg _
        linarith [hPL_vol]
      have hm := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ Real.sqrt (d : ℝ) * β * Nxy)
      linarith
    linarith
  set ℓ₀ := 16 * N_vol_fn Λ.card * β * Real.sqrt T_c
  set C_sh := 1000 * Real.sqrt (d : ℝ) * N_vol_fn Λ.card * Real.sqrt (D_max_fn Λ.card) * β
  have hH0_odd : ∀ (k : ℕ) (u_f : Fin D_f → ℝ),
      (∀ j, u_f j ∈ Set.Icc (-((2⁻¹ : ℝ) ^ k * r_sf)) ((2⁻¹ : ℝ) ^ k * r_sf)) →
      |H_0 u_f - H_0 (-u_f)| ≤
        2 * (ℓ₀ + C_sh * ((2⁻¹ : ℝ) ^ k * r_sf)) *
          Real.sqrt (∑ j : Fin D_f, (u_f j) ^ 2) := fun k u_f hu_f ↦ by
    set r_k := (2⁻¹ : ℝ) ^ k * r_sf
    have hrk_le : r_k ≤ r_sf :=
      mul_le_of_le_one_left hrsf_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    set Nu := Real.sqrt (∑ j : Fin D_f, (u_f j) ^ 2)
    have hNu_nn : 0 ≤ Nu := Real.sqrt_nonneg _
    have hNu_le : Nu ≤ Real.sqrt (D_max_fn Λ.card) * r_k := by
      have hsq : Nu ^ 2 ≤ (Real.sqrt (D_max_fn Λ.card) * r_k) ^ 2 := by
        have hD_nn : 0 ≤ D_max_fn Λ.card := by dsimp [D_max_fn]; positivity
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, Real.sq_sqrt hD_nn]
        calc ∑ j : Fin D_f, (u_f j) ^ 2
            ≤ ∑ _j : Fin D_f, r_k ^ 2 := Finset.sum_le_sum fun j _ ↦ sq_le_sq' (hu_f j).1 (hu_f j).2
          _ = (D_f : ℝ) * r_k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D_max_fn Λ.card * r_k ^ 2 := mul_le_mul_of_nonneg_right hDf_le (sq_nonneg r_k)
      exact (abs_le_of_sq_le_sq' hsq (by dsimp [D_max_fn]; positivity)).2
    have hu_box : ∀ j, u_f j ∈ Set.Icc (-r_sf) r_sf := fun j ↦
      ⟨by linarith [(hu_f j).1], (hu_f j).2.trans hrk_le⟩
    set vu := embedFreeHoleToGlobalVec L hNf Λ H_del u_f
    have hnvu : embedFreeHoleToGlobalVec L hNf Λ H_del (-u_f) = -vu := by
      have h1 : (-u_f) = (-1 : ℝ) • u_f := by funext j; simp
      rw [h1, hemb_smul, neg_one_smul]
    let Up := blockFibreGroupField L Nc Nf V_0 vu
    let Um := blockFibreGroupField L Nc Nf V_0 (-vu)
    have hjac_ev : haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del (-u_f)) =
        haarJacobianChartSum L Nc Nf vu := by
      rw [hnvu]; exact (haarJacobianChartSum_even L hNf ∅ vu 0).1
    let X_e := blockFibreLieField L Nc Nf vu
    have hlink_pair : ∀ e : Link4D Nf,
        SkewExpPair_orp2b Nu 2 4 (V_0 e).1 (Up e).1 (Um e).1 (X_e e) := fun e ↦ by
      have hX10 : frobNorm (X_e e) ≤ 1 / 10 := by
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · unfold X_e blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left he, frobNorm_chartToLie]
          have hvu_box := hemb_box hrsf_pos.le u_f hu_box
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice vu (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))‖ ^ 2 ≤
              (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            calc ∑ r : Fin m, (coordBlockSlice vu (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r) ^ 2
                ≤ ∑ _r : Fin m, r_sf ^ 2 := Finset.sum_le_sum fun r _ ↦
                  sq_le_sq' (hvu_box _).1 (hvu_box _).2
              _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (hrm_400.trans (by norm_num))
        · have h0 : X_e e = 0 := hf_tree vu e (Classical.not_not.mp he)
          rw [h0, frobNorm_zero]; norm_num
      have hXN : frobNorm (X_e e) ≤ Nu := by
        have hsq : frobNorm (X_e e) ^ 2 ≤ Nu ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hemb_norm u_f,
            ← hf_parseval vu]
          exact Finset.single_le_sum (f := fun e' ↦ frobNorm (X_e e') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
        exact (abs_le_of_sq_le_sq' hsq hNu_nn).2
      have hUp_e : (Up e).1.1 = (V_0 e).1.1 * NormedSpace.exp (X_e e) := rfl
      have hUm_e : (Um e).1.1 = (V_0 e).1.1 * NormedSpace.exp (-(X_e e)) := by
        have hneg_l : blockFibreLieField L Nc Nf (-vu) e = -(X_e e) := by
          have h1 : (-vu) = (-1 : ℝ) • vu := by funext j; simp
          rw [h1, hf_smul, neg_one_smul]
        change (V_0 e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf (-vu) e) = _
        rw [hneg_l]
      exact skewExpPair_single_orp2b (V_0 e).1 (Up e).1 (Um e).1 (hf_skew vu e)
        hX10 hXN hUp_e hUm_e
    have hplaq_odd : |(-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Up p))) -
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Um p)))| ≤
        (P_col.card : ℝ) * β * (32 * Real.sqrt T_c * Nu + 80 * Real.sqrt (d : ℝ) * Nu ^ 2) := by
      have hUm_eq : blockFibreGroupField L Nc Nf V_0
          (embedFreeHoleToGlobalVec L hNf Λ H_del (-u_f)) = Um := by
        dsimp only [Um]; rw [hnvu]
      have hsub : (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p)) -
          (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p)) =
          ∑ p ∈ P_col, (matrixPlaq L (plaquetteHolonomy4D Up p) -
            matrixPlaq L (plaquetteHolonomy4D Um p)) := by
        rw [← Finset.sum_sub_distrib, ← hUm_eq]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
          have hout : fineBlock4D hNf p.1 ∉ regCollarBlocks Nc 1 Λ := fun hc ↦
            hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
          rw [hplaq_out_eq u_f (-u_f) p hout, sub_self]).symm
      have hrw : (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p))) -
          (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p))) =
          -(β * ((∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p)) -
          (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p)))) := by ring
      rw [hrw, hsub, abs_neg, abs_mul, abs_of_pos hβ_pos]
      have hpt : ∀ p ∈ P_col,
          |matrixPlaq L (plaquetteHolonomy4D Up p) - matrixPlaq L (plaquetteHolonomy4D Um p)| ≤
            32 * Real.sqrt T_c * Nu + 80 * Real.sqrt (d : ℝ) * Nu ^ 2 := fun p hp ↦ by
        obtain ⟨hp_surv, hp_col⟩ := Finset.mem_filter.mp hp
        have s12 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
          ⟨_, hlink_pair (p.1, p.2.1.1)⟩ ⟨_, hlink_pair (shiftSite4D p.1 p.2.1.1, p.2.1.2)⟩
        have s123 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
          s12 (exists_skewExpPair_inv_orp2b ⟨_, hlink_pair (shiftSite4D p.1 p.2.1.2, p.2.1.1)⟩)
        have s1234 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
          s123 (exists_skewExpPair_inv_orp2b ⟨_, hlink_pair (p.1, p.2.1.2)⟩)
        have hd_eq : (2 : ℝ) + 2 + 2 + 2 = 8 := by norm_num
        have he_eq : ((4 : ℝ) + 4 + 2 * 2) + 4 + (2 + 2) * 2 + 4 + ((2 + 2) + 2) * 2 = 40 := by
          norm_num
        rw [hd_eq, he_eq] at s1234
        obtain ⟨Kp, s1234'⟩ : ∃ Kp, SkewExpPair_orp2b Nu 8 40
            (plaquetteHolonomy4D V_0 p).1 (plaquetteHolonomy4D Up p).1
            (plaquetteHolonomy4D Um p).1 Kp := s1234
        rcases s1234' with ⟨hKp_sk, hKp_b, _, _, hRp_b, hRm_b⟩
        set P0 := (plaquetteHolonomy4D V_0 p).1
        set Pp := (plaquetteHolonomy4D Up p).1
        set Pm := (plaquetteHolonomy4D Um p).1
        have hid : Pp.1 - Pm.1 =
            (2 : ℝ) • Kp + (2 : ℝ) • ((P0.1 - 1) * Kp) +
              ((Pp.1 - P0.1 - P0.1 * Kp) - (Pm.1 - P0.1 + P0.1 * Kp)) := by
          rw [two_smul, two_smul]
          simp only [Matrix.sub_mul, Matrix.one_mul]; abel
        have htr : matrixPlaq L (plaquetteHolonomy4D Up p) -
            matrixPlaq L (plaquetteHolonomy4D Um p) = (Matrix.trace (Pp.1 - Pm.1)).re := by
          unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
          dsimp only [Pp, Pm]; rw [Matrix.trace_sub, Complex.sub_re]
        rw [htr, hid, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          Complex.add_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, re_trace_eq_zero_of_skew_orp2b hKp_sk, mul_zero,
          zero_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hlin : |(Matrix.trace ((P0.1 - 1) * Kp)).re| ≤ 16 * Real.sqrt T_c * Nu := by
          have hf : (Matrix.trace ((P0.1 - 1) * Kp)).re = frobInner ((P0.1 - 1)ᴴ) Kp := by
            unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
          rw [hf]
          refine (abs_frobInner_le_mul_orp2 _ _).trans ?_
          rw [frobNorm_conjTranspose_orp2]
          exact (mul_le_mul (hplaq_0 p hp_surv hp_col) hKp_b
            (frobNorm_nonneg _) (by positivity)).trans_eq (by ring)
        have hquad : |(Matrix.trace ((Pp.1 - P0.1 - P0.1 * Kp) -
            (Pm.1 - P0.1 + P0.1 * Kp))).re| ≤ 80 * Real.sqrt (d : ℝ) * Nu ^ 2 := by
          have hrw1 : (Pp.1 - P0.1 - P0.1 * Kp) - (Pm.1 - P0.1 + P0.1 * Kp) =
              ((Pp.1 - P0.1 - P0.1 * Kp) - (Pm.1 - P0.1 + P0.1 * Kp)) *
                (1 : unitaryGroup (Fin d) ℂ).1 := by
            rw [Submonoid.coe_one, Matrix.mul_one]
          rw [hrw1]
          refine (abs_re_trace_mul_unitary_le_orp2 _ 1).trans ?_
          have hsub_r := (frobNorm_sub_le (Pp.1 - P0.1 - P0.1 * Kp)
            (Pm.1 - P0.1 + P0.1 * Kp)).trans (add_le_add hRp_b hRm_b)
          exact (mul_le_mul_of_nonneg_left hsub_r (Real.sqrt_nonneg _)).trans_eq (by ring)
        have habs_add := abs_add_le (2 * (Matrix.trace ((P0.1 - 1) * Kp)).re)
          (Matrix.trace ((Pp.1 - P0.1 - P0.1 * Kp) - (Pm.1 - P0.1 + P0.1 * Kp))).re
        have habs2 : |2 * (Matrix.trace ((P0.1 - 1) * Kp)).re| =
            2 * |(Matrix.trace ((P0.1 - 1) * Kp)).re| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
        rw [habs2] at habs_add
        linarith
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      exact (mul_le_mul_of_nonneg_left hs hβ_pos.le).trans_eq (by ring)
    have hker_odd : |(∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ)))) -
        (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ))))| ≤
        640 * Real.sqrt (d : ℝ) * (L_act_set.card : ℝ) * β * Nu ^ 2 := by
      have hUm_eq : blockFibreGroupField L Nc Nf V_0
          (embedFreeHoleToGlobalVec L hNf Λ H_del (-u_f)) = Um := by
        dsimp only [Um]; rw [hnvu]
      have hsub_s : L_act_set ⊆ (regActiveCoarseLinks Nc H_del)ᶜ := fun ℓ hℓ ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hℓ).2
      have hsub : (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ)))) -
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ)))) =
          ∑ ℓ ∈ L_act_set,
            (Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ))) -
              Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ)))) := by
        rw [← Finset.sum_sub_distrib, ← hUm_eq]
        exact (Finset.sum_subset hsub_s fun ℓ hℓ hnot ↦ by
          have hout : ℓ ∉ regActiveCoarseLinks Nc Λ := fun ha_in ↦
            hnot (Finset.mem_sdiff.mpr ⟨ha_in, Finset.mem_compl.mp hℓ⟩)
          rw [hker_out_eq u_f (-u_f) ℓ hout, sub_self]).symm
      rw [hsub]
      have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
      have : IsProbabilityMeasure (probHaar H) := ⟨probHaar_univ H⟩
      have hpt : ∀ ℓ ∈ L_act_set,
          |Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ)))| ≤
            640 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := fun ℓ _ ↦ by
        set V₀ := carrierOnto L (Vc ℓ)
        have hcs_pair : ∀ (s : Site4D Nf) (ν : Fin 4) (b : Bool),
            ∃ K_c, SkewExpPair_orp2b Nu 2 4 (condStepHol V_0 s ν b).1
              (condStepHol Up s ν b).1 (condStepHol Um s ν b).1 K_c := fun s ν b ↦ by
          cases b
          · simp only [condStepHol, Bool.cond_false]
            refine ⟨0, ⟨by rw [Matrix.conjTranspose_zero, neg_zero],
              by rw [frobNorm_zero]; positivity,
              by rw [sub_self, frobNorm_zero]; positivity,
              by rw [sub_self, frobNorm_zero]; positivity,
              by rw [sub_self, mul_zero, sub_self, frobNorm_zero]; positivity,
              by rw [sub_self, mul_zero, add_zero, frobNorm_zero]; positivity⟩⟩
          · exact ⟨X_e (s, ν), hlink_pair (s, ν)⟩
        have hfwd_pair : ∀ (s0 : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
            ∃ K_f, SkewExpPair_orp2b Nu 8 40 (fwdTransPath V_0 s0 η σ).1
              (fwdTransPath Up s0 η σ).1 (fwdTransPath Um s0 η σ).1 K_f := fun s0 η σ ↦ by
          have m01 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
            (hcs_pair s0 (σ 0) (η (σ 0)))
            (hcs_pair (condStepSite s0 (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
          have m012 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num) m01
            (hcs_pair (condStepSite (condStepSite s0 (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
              (σ 2) (η (σ 2)))
          have m0123 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num) m012
            (hcs_pair (condStepSite (condStepSite (condStepSite s0 (σ 0) (η (σ 0)))
              (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)))
          have hd_e : (2 : ℝ) + 2 + 2 + 2 = 8 := by norm_num
          have he_e : ((4 : ℝ) + 4 + 2 * 2) + 4 + (2 + 2) * 2 + 4 + ((2 + 2) + 2) * 2 = 40 := by
            norm_num
          rw [hd_e, he_e] at m0123
          exact m0123
        have hpath_pair : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((stapledPathHolonomy Up ℓ η σ).1.1 - V₀.1.1) ≤ 20 * Nu ∧
            frobNorm ((stapledPathHolonomy Um ℓ η σ).1.1 - V₀.1.1) ≤ 20 * Nu ∧
            frobNorm ((((V₀⁻¹ * stapledPathHolonomy Up ℓ η σ)⁻¹).1.1) -
              (V₀⁻¹ * stapledPathHolonomy Um ℓ η σ).1.1) ≤ 440 * Nu ^ 2 := fun η hη σ ↦ by
          have hlts_p := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
            ⟨_, hlink_pair (blockSite4D ℓ.1 η, ℓ.2)⟩
            ⟨_, hlink_pair (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)⟩
          have m1 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
            (hfwd_pair (dblSite4D ℓ.1) η σ) hlts_p
          have m2 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
            m1 (exists_skewExpPair_inv_orp2b (hfwd_pair (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))
          have m3 := exists_skewExpPair_mul_orp2b hNu_nn (by norm_num) (by norm_num)
            ⟨0, skewExpPair_const_orp2b Nu V₀⁻¹.1⟩ m2
          have hS0 : stapledPathHolonomy V_0 ℓ η σ = V₀ :=
            (canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1
          have hd_e : (0 : ℝ) + (8 + (2 + 2) + 8) = 20 := by norm_num
          have he_e : (0 : ℝ) + ((40 + (4 + 4 + 2 * 2) + 8 * (2 + 2)) + 40 +
              (8 + (2 + 2)) * 8) + 0 * (8 + (2 + 2) + 8) = 220 := by norm_num
          rw [hd_e, he_e] at m3
          obtain ⟨KE, m3'⟩ : ∃ KE, SkewExpPair_orp2b Nu 20 220
              (V₀⁻¹ * stapledPathHolonomy V_0 ℓ η σ).1
              (V₀⁻¹ * stapledPathHolonomy Up ℓ η σ).1
              (V₀⁻¹ * stapledPathHolonomy Um ℓ η σ).1 KE := m3
          have hE0 : (V₀⁻¹ * stapledPathHolonomy V_0 ℓ η σ).1 = 1 := by
            rw [hS0, inv_mul_cancel]; rfl
          rw [hE0] at m3'
          rcases m3' with ⟨hKE_sk, _, hEp_b, hEm_b, hEp_r, hEm_r⟩
          set Ep := (V₀⁻¹ * stapledPathHolonomy Up ℓ η σ).1
          set Em := (V₀⁻¹ * stapledPathHolonomy Um ℓ η σ).1
          change frobNorm (Ep.1 - 1) ≤ 20 * Nu at hEp_b
          change frobNorm (Em.1 - 1) ≤ 20 * Nu at hEm_b
          have hV0_mi : V₀.1.1 * (V₀⁻¹).1.1 = 1 := congrArg Subtype.val (mul_inv_cancel V₀.1)
          have hSp_b : frobNorm ((stapledPathHolonomy Up ℓ η σ).1.1 - V₀.1.1) ≤ 20 * Nu := by
            have heq : (stapledPathHolonomy Up ℓ η σ).1.1 - V₀.1.1 = V₀.1.1 * (Ep.1 - 1) := by
              dsimp only [Ep]
              change _ - _ = V₀.1.1 * ((V₀⁻¹).1.1 * (stapledPathHolonomy Up ℓ η σ).1.1 - 1)
              rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV0_mi, Matrix.one_mul]
            rw [heq, frobNorm_unitary_mul_left]; exact hEp_b
          have hSm_b : frobNorm ((stapledPathHolonomy Um ℓ η σ).1.1 - V₀.1.1) ≤ 20 * Nu := by
            have heq : (stapledPathHolonomy Um ℓ η σ).1.1 - V₀.1.1 = V₀.1.1 * (Em.1 - 1) := by
              dsimp only [Em]
              change _ - _ = V₀.1.1 * ((V₀⁻¹).1.1 * (stapledPathHolonomy Um ℓ η σ).1.1 - 1)
              rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV0_mi, Matrix.one_mul]
            rw [heq, frobNorm_unitary_mul_left]; exact hEm_b
          change frobNorm (Ep.1 - 1 - 1 * KE) ≤ 220 * Nu ^ 2 at hEp_r
          change frobNorm (Em.1 - 1 + 1 * KE) ≤ 220 * Nu ^ 2 at hEm_r
          rw [Matrix.one_mul] at hEp_r hEm_r
          have hEp_star :
              frobNorm (((Ep⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 + KE) ≤ 220 * Nu ^ 2 := by
            have hconj : ((Ep⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 + KE = (Ep.1 - 1 - KE)ᴴ := by
              rw [unitary_inv_val_eq_star_orp2, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
                Matrix.conjTranspose_one, hKE_sk, sub_neg_eq_add]
            rw [hconj, frobNorm_conjTranspose_orp2]; exact hEp_r
          have hcancel : (((Ep⁻¹ : unitaryGroup (Fin d) ℂ).1) - Em.1) =
              (((Ep⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 + KE) - (Em.1 - 1 + KE) := by abel
          refine ⟨hSp_b, hSm_b, ?_⟩
          change frobNorm (((Ep⁻¹ : unitaryGroup (Fin d) ℂ).1) - Em.1) ≤ 440 * Nu ^ 2
          rw [hcancel]
          exact (frobNorm_sub_le _ _).trans (by linarith)
        have hact_odd : |stapledLinkAct (matrixPlaq L) a Up ℓ V₀ -
            stapledLinkAct (matrixPlaq L) a Um ℓ V₀| ≤ 200 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := by
          simp only [stapledLinkAct_def, ← mul_sub]
          rw [abs_mul, abs_of_nonneg (div_nonneg ha_nn (by norm_num))]
          have hs : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * V₀) -
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * V₀)| ≤
              192 * (200 * Nu ^ 2) := by
            have hc24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine ((Finset.sum_le_sum (g := fun _ ↦ 24 * (200 * Nu ^ 2))
              fun η hη ↦ ?_)).trans_eq ?_
            · rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine ((Finset.sum_le_sum (g := fun _ ↦ 200 * Nu ^ 2)
                fun σ _ ↦ ?_)).trans_eq ?_
              · obtain ⟨hSp, hSm, _⟩ := hpath_pair η hη σ
                have h2p := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
                  ((stapledPathHolonomy Up ℓ η σ)⁻¹ * V₀)
                have h2m := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
                  ((stapledPathHolonomy Um ℓ η σ)⁻¹ * V₀)
                have hfp : frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * V₀).1.1) - 1) ≤
                    20 * Nu := by
                  have hSp_im : ((stapledPathHolonomy Up ℓ η σ)⁻¹).1.1 *
                      (stapledPathHolonomy Up ℓ η σ).1.1 = 1 :=
                    congrArg Subtype.val (inv_mul_cancel (stapledPathHolonomy Up ℓ η σ).1)
                  have heq : (((stapledPathHolonomy Up ℓ η σ)⁻¹ * V₀).1.1) - 1 =
                      (((stapledPathHolonomy Up ℓ η σ)⁻¹).1.1) *
                        (V₀.1.1 - (stapledPathHolonomy Up ℓ η σ).1.1) := by
                    change ((stapledPathHolonomy Up ℓ η σ)⁻¹).1.1 * V₀.1.1 - 1 = _
                    rw [Matrix.mul_sub, hSp_im]
                  rw [heq, frobNorm_unitary_mul_left, ← neg_sub (stapledPathHolonomy Up ℓ η σ).1.1,
                    frobNorm_neg]
                  exact hSp
                have hfm : frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * V₀).1.1) - 1) ≤
                    20 * Nu := by
                  have hSm_im : ((stapledPathHolonomy Um ℓ η σ)⁻¹).1.1 *
                      (stapledPathHolonomy Um ℓ η σ).1.1 = 1 :=
                    congrArg Subtype.val (inv_mul_cancel (stapledPathHolonomy Um ℓ η σ).1)
                  have heq : (((stapledPathHolonomy Um ℓ η σ)⁻¹ * V₀).1.1) - 1 =
                      (((stapledPathHolonomy Um ℓ η σ)⁻¹).1.1) *
                        (V₀.1.1 - (stapledPathHolonomy Um ℓ η σ).1.1) := by
                    change ((stapledPathHolonomy Um ℓ η σ)⁻¹).1.1 * V₀.1.1 - 1 = _
                    rw [Matrix.mul_sub, hSm_im]
                  rw [heq, frobNorm_unitary_mul_left, ← neg_sub (stapledPathHolonomy Um ℓ η σ).1.1,
                    frobNorm_neg]
                  exact hSm
                have hsp_sq := pow_le_pow_left₀ (frobNorm_nonneg _) hfp 2
                have hsm_sq := pow_le_pow_left₀ (frobNorm_nonneg _) hfm 2
                have hnn_p :=
                  sq_nonneg (frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * V₀).1.1) - 1))
                have hnn_m :=
                  sq_nonneg (frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * V₀).1.1) - 1))
                rw [abs_le]
                exact ⟨by nlinarith, by nlinarith⟩
              · have hc24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
                simp [Finset.sum_const, Finset.card_univ, hc24, nsmul_eq_mul]
            · simp [Finset.sum_const, card_faceOffsets4D ℓ.2, nsmul_eq_mul]; ring
          have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
          have hm1 := mul_le_mul_of_nonneg_left hs (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
          have hm2 : a * (200 * Nu ^ 2) ≤ 200 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := by
            have hab : a ≤ Real.sqrt (d : ℝ) * β := by nlinarith
            nlinarith [sq_nonneg Nu]
          linarith
        have hnorm_odd : |Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) -
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)| ≤
            440 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := by
          let fp : H → ℝ := fun w ↦ stapledLinkAct (matrixPlaq L) a Up ℓ (V₀ * w)
          let fm : H → ℝ := fun w ↦ stapledLinkAct (matrixPlaq L) a Um ℓ (V₀ * w⁻¹)
          have hfp_c : Continuous (fun w : H ↦ Real.exp (fp w)) := by
            dsimp only [fp]; simp_rw [stapledLinkAct_def]
            exact Real.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
                hH_c.comp (continuous_const.mul (continuous_const.mul continuous_id))))
          have hfm_c : Continuous (fun w : H ↦ Real.exp (fm w)) := by
            dsimp only [fm]; simp_rw [stapledLinkAct_def]
            exact Real.continuous_exp.comp (continuous_const.mul
              (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
                hH_c.comp (continuous_const.mul (continuous_const.mul continuous_inv))))
          have hZp_eq : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ =
              ∫ w : H, Real.exp (fp w) ∂(probHaar H) := by
            unfold stapledLinkNorm
            have hmp := probHaar_mul_left H V₀
            have hraw_c : Continuous (fun v : H ↦
                Real.exp (stapledLinkAct (matrixPlaq L) a Up ℓ v)) := by
              simp_rw [stapledLinkAct_def]
              exact Real.continuous_exp.comp (continuous_const.mul
                (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
                  hH_c.comp (continuous_const.mul continuous_id)))
            have hsm : AEStronglyMeasurable
                (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Up ℓ v))
                (Measure.map (fun w : H ↦ V₀ * w) (probHaar H)) := by
              rw [hmp]; exact hraw_c.measurable.aestronglyMeasurable
            have him := integral_map (measurable_const_mul V₀).aemeasurable hsm
            rw [hmp] at him; exact him
          have hZm_eq : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ =
              ∫ w : H, Real.exp (fm w) ∂(probHaar H) := by
            unfold stapledLinkNorm
            have hmp1 := probHaar_mul_left H V₀
            have hmp2 := probHaar_inv H
            have hraw_c : Continuous (fun v : H ↦
                Real.exp (stapledLinkAct (matrixPlaq L) a Um ℓ v)) := by
              simp_rw [stapledLinkAct_def]
              exact Real.continuous_exp.comp (continuous_const.mul
                (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
                  hH_c.comp (continuous_const.mul continuous_id)))
            have hsm1 : AEStronglyMeasurable
                (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Um ℓ v))
                (Measure.map (fun w : H ↦ V₀ * w) (probHaar H)) := by
              rw [hmp1]; exact hraw_c.measurable.aestronglyMeasurable
            have him1 := integral_map (measurable_const_mul V₀).aemeasurable hsm1
            rw [hmp1] at him1
            have hmid_c : Continuous (fun w : H ↦
                Real.exp (stapledLinkAct (matrixPlaq L) a Um ℓ (V₀ * w))) := by
              simp_rw [stapledLinkAct_def]
              exact Real.continuous_exp.comp (continuous_const.mul
                (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
                  hH_c.comp (continuous_const.mul (continuous_const.mul continuous_id))))
            have hsm2 : AEStronglyMeasurable
                (fun w : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Um ℓ (V₀ * w)))
                (Measure.map (Inv.inv : H → H) (probHaar H)) := by
              rw [hmp2]; exact hmid_c.measurable.aestronglyMeasurable
            have him2 := integral_map measurable_inv.aemeasurable hsm2
            rw [hmp2] at him2
            exact him1.trans him2
          have hdiff_w : ∀ w : H, |fp w - fm w| ≤ 440 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := fun w ↦ by
            dsimp only [fp, fm]
            simp only [stapledLinkAct_def, ← mul_sub]
            rw [abs_mul, abs_of_nonneg (div_nonneg ha_nn (by norm_num))]
            have hs : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                  matrixPlaq L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * (V₀ * w)) -
                ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                  matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹))| ≤
                192 * (440 * Real.sqrt (d : ℝ) * Nu ^ 2) := by
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine ((Finset.sum_le_sum (g := fun _ ↦ 24 * (440 * Real.sqrt (d : ℝ) * Nu ^ 2))
                fun η hη ↦ ?_)).trans_eq ?_
              · rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine ((Finset.sum_le_sum (g := fun _ ↦ 440 * Real.sqrt (d : ℝ) * Nu ^ 2)
                  fun σ _ ↦ ?_)).trans_eq ?_
                · obtain ⟨_, _, hE_diff⟩ := hpath_pair η hη σ
                  set Ep : H := V₀⁻¹ * stapledPathHolonomy Up ℓ η σ
                  set Em : H := V₀⁻¹ * stapledPathHolonomy Um ℓ η σ
                  have hp_g : (stapledPathHolonomy Up ℓ η σ)⁻¹ * (V₀ * w) = Ep⁻¹ * w := by
                    dsimp only [Ep]; group
                  have hm_g : matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹)) =
                      matrixPlaq L (Em * w) := by
                    have hg1 : ((stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹))⁻¹ = w * Em := by
                      dsimp only [Em]; group
                    have hinv_pl : matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹)) =
                        matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹))⁻¹) := by
                      let g_m : H := (stapledPathHolonomy Um ℓ η σ)⁻¹ * (V₀ * w⁻¹)
                      unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
                      change (Matrix.trace g_m.1.1).re = (Matrix.trace (g_m.1.1ᴴ)).re
                      rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
                    rw [hinv_pl, hg1]
                    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
                    change (Matrix.trace (w.1.1 * Em.1.1)).re =
                      (Matrix.trace (Em.1.1 * w.1.1)).re
                    rw [Matrix.trace_mul_comm]
                  rw [hp_g, hm_g]
                  have htr : matrixPlaq L (Ep⁻¹ * w) - matrixPlaq L (Em * w) =
                      (Matrix.trace (((Ep⁻¹.1.1 - Em.1.1)) * w.1.1)).re := by
                    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
                    change (Matrix.trace ((Ep⁻¹).1.1 * w.1.1)).re -
                      (Matrix.trace (Em.1.1 * w.1.1)).re = _
                    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
                  rw [htr]
                  exact (abs_re_trace_mul_unitary_le_orp2 _ w.1).trans
                    ((mul_le_mul_of_nonneg_left hE_diff (Real.sqrt_nonneg _)).trans_eq (by ring))
                · simp [Finset.sum_const, Finset.card_univ,
                    (by decide : Fintype.card (Equiv.Perm (Fin 4)) = 24), nsmul_eq_mul]
              · simp [Finset.sum_const, card_faceOffsets4D ℓ.2, nsmul_eq_mul]; ring
            have hm1 :=
              mul_le_mul_of_nonneg_left hs (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
            have hm2 : a * (440 * Real.sqrt (d : ℝ) * Nu ^ 2) ≤
                440 * Real.sqrt (d : ℝ) * β * Nu ^ 2 := by
              nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (sq_nonneg Nu), ha_le_β]
            linarith
          set Δ_n := 440 * Real.sqrt (d : ℝ) * β * Nu ^ 2
          have hint_p : Integrable (fun w : H ↦ Real.exp (fp w)) (probHaar H) :=
            hfp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hint_m : Integrable (fun w : H ↦ Real.exp (fm w)) (probHaar H) :=
            hfm_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hpos_p := stapledLinkNorm_pos H hH_c a Up ℓ
          have hpos_m := stapledLinkNorm_pos H hH_c a Um ℓ
          have h1 : Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) ≤
              Δ_n + Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ) := by
            have hm : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ ≤
                Real.exp Δ_n *
                  stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ := by
              rw [hZp_eq, hZm_eq, ← MeasureTheory.integral_const_mul]
              refine MeasureTheory.integral_mono hint_p (hint_m.const_mul _) fun w ↦ ?_
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff_w w)).2])
            have hl := Real.log_le_log hpos_p hm
            rwa [Real.log_mul (Real.exp_pos _).ne' hpos_m.ne', Real.log_exp] at hl
          have h2 : Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ) ≤
              Δ_n + Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) := by
            have hm : stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ ≤
                Real.exp Δ_n *
                  stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ := by
              rw [hZp_eq, hZm_eq, ← MeasureTheory.integral_const_mul]
              refine MeasureTheory.integral_mono hint_m (hint_p.const_mul _) fun w ↦ ?_
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff_w w)).1])
            have hl := Real.log_le_log hpos_m hm
            rwa [Real.log_mul (Real.exp_pos _).ne' hpos_p.ne', Real.log_exp] at hl
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_c a Up ℓ).ne',
          Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_c a Um ℓ).ne',
          Real.log_exp, Real.log_exp]
        have he : (stapledLinkAct (matrixPlaq L) a Up ℓ V₀ -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ)) -
            (stapledLinkAct (matrixPlaq L) a Um ℓ V₀ -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) =
            (stapledLinkAct (matrixPlaq L) a Up ℓ V₀ -
              stapledLinkAct (matrixPlaq L) a Um ℓ V₀) -
            (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) := by ring
        rw [he]
        exact (abs_sub _ _).trans (by linarith)
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      exact hs.trans_eq (by ring)
    dsimp only [H_0]; unfold freeHoleStapledChartNegLogDensity
    have hUm_def : blockFibreGroupField L Nc Nf V_0
        (embedFreeHoleToGlobalVec L hNf Λ H_del (-u_f)) = Um := by
      dsimp only [Um]; rw [hnvu]
    dsimp only
    rw [hUm_def, hjac_ev]
    have hsplit : (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p)) -
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ)))) -
          haarJacobianChartSum L Nc Nf vu) -
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p)) -
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ)))) -
          haarJacobianChartSum L Nc Nf vu) =
        ((-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Up p))) -
          (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
            matrixPlaq L (plaquetteHolonomy4D Um p)))) -
        ((∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ)))) -
          (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
            Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ))))) := by ring
    rw [hsplit]
    have ht := abs_sub
      ((-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Up p))) -
        (-(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          matrixPlaq L (plaquetteHolonomy4D Um p))))
      ((∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Up ℓ (carrierOnto L (Vc ℓ)))) -
        (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
          Real.log (stapledLinkKer H (matrixPlaq L) a Um ℓ (carrierOnto L (Vc ℓ)))))
    have hNu2 : Nu ^ 2 ≤ (Real.sqrt (D_max_fn Λ.card) * r_k) * Nu := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hNu_le hNu_nn
    have hP_le : (P_col.card : ℝ) ≤ N_vol_fn Λ.card := by
      have : (0 : ℝ) ≤ L_act_set.card := Nat.cast_nonneg _; linarith [hPL_vol]
    have hL_le : (L_act_set.card : ℝ) ≤ N_vol_fn Λ.card := by
      have : (0 : ℝ) ≤ P_col.card := Nat.cast_nonneg _; linarith [hPL_vol]
    have hm_lin : (P_col.card : ℝ) * β * (32 * Real.sqrt T_c * Nu) ≤ 2 * ℓ₀ * Nu := by
      dsimp only [ℓ₀]
      have h1 := mul_le_mul_of_nonneg_right hP_le
        (by positivity : 0 ≤ 32 * β * Real.sqrt T_c * Nu)
      linarith
    have hm_quad : ((P_col.card : ℝ) * 80 + (L_act_set.card : ℝ) * 640) *
        (Real.sqrt (d : ℝ) * β) * Nu ^ 2 ≤ 2 * C_sh * r_k * Nu := by
      have h1 : (P_col.card : ℝ) * 80 + (L_act_set.card : ℝ) * 640 ≤
          2000 * N_vol_fn Λ.card := by linarith
      have h2 := mul_le_mul h1 hNu2 (sq_nonneg Nu) (by dsimp [N_vol_fn]; positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.sqrt (d : ℝ) * β)
      dsimp only [C_sh]
      linarith
    linarith
  have hNv_nn : 0 ≤ N_vol_fn Λ.card := Nat.cast_nonneg _
  have hDm_nn : 0 ≤ D_max_fn Λ.card := Nat.cast_nonneg _
  have hLact_nn : 0 ≤ L_act := by positivity
  have hCjac_nn : 0 ≤ C_jac := by positivity
  have hℓ0_nn : 0 ≤ ℓ₀ := by positivity
  have hCsh_nn : 0 ≤ C_sh := by positivity
  have hmc_res := (midConvexBox_minimizer_drift_and_fluct_sq_le hrsf_pos hκ_pos
    hLact_nn hCjac_nn hℓ0_nn hCsh_nn
    hH0_c hH0_mc hH0_osc hH0_odd).2 i_goal
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have h1log_ge1 : 1 ≤ 1 + Real.log β := by linarith
  have hdrift_bd : 2 * (2 * ℓ₀ / κ) ^ 2 ≤ C_bg_vol Λ.card * T_c := by
    have h1 : 2 * ℓ₀ / κ ≤ 2 * (16 * N_vol_fn Λ.card * β * Real.sqrt T_c) / (c_κ * β) := by
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos hcκ_pos hβ_pos) hκ_ge
    have h2 : 2 * (16 * N_vol_fn Λ.card * β * Real.sqrt T_c) / (c_κ * β) =
        (32 * N_vol_fn Λ.card / c_κ) * Real.sqrt T_c := by
      field_simp [hcκ_pos.ne', hβ_pos.ne']; ring
    rw [h2] at h1
    have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) hκ_pos.le) h1 2
    rw [mul_pow, Real.sq_sqrt hTc_nn] at hsq
    dsimp only [C_bg_vol]
    nlinarith [hTc_nn]
  have hfluct_bd : (8 / κ) * ((D_f : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1)) +
      C_jac + Real.log (1 + κ * r_sf ^ 2) + 2) ≤
      C_eq_vol Λ.card * (1 + Real.log β) / β := by
    set C_in1 := 4 + 128 * Real.sqrt (d : ℝ) * N_vol_fn Λ.card * (D_max_fn Λ.card + 1)
    have hCin1_ge1 : 1 ≤ C_in1 := by
      have : 0 ≤ 128 * Real.sqrt (d : ℝ) * N_vol_fn Λ.card * (D_max_fn Λ.card + 1) := by positivity
      linarith
    have hact_arg_nn : 0 ≤ 2 * r_sf * L_act * ((D_f : ℝ) + 1) := by positivity
    have hlog_act : (D_f : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1)) ≤
        D_max_fn Λ.card * (Real.log C_in1 + 1) * (1 + Real.log β) := by
      have hin_le : 2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1) ≤ C_in1 * β := by
        dsimp only [L_act, C_in1]
        have h1 : r_sf * ((D_f : ℝ) + 1) ≤ 1 * (D_max_fn Λ.card + 1) :=
          mul_le_mul hrsf_le1 (by linarith) (by positivity) zero_le_one
        have h2 := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ 128 * Real.sqrt (d : ℝ) * N_vol_fn Λ.card * β)
        nlinarith [hβ1]
      have hlog_le : Real.log (2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1)) ≤
          (Real.log C_in1 + 1) * (1 + Real.log β) := by
        have hl1 := Real.log_le_log (by linarith) hin_le
        rw [Real.log_mul (by linarith) hβ_pos.ne'] at hl1
        have hcl_nn : 0 ≤ Real.log C_in1 := Real.log_nonneg hCin1_ge1
        nlinarith
      exact (mul_le_mul hDf_le hlog_le (Real.log_nonneg (by linarith))
        (by positivity)).trans_eq (by ring)
    have hlog_κ : Real.log (1 + κ * r_sf ^ 2) ≤
        (Real.log (2 + killingRatio L) + 1) * (1 + Real.log β) := by
      have hca_le1 : sharpNonTreeCoercivityConst a_ker ≤ 1 :=
        (min_le_left _ _).trans (by norm_num)
      have hκ_ub : 1 + κ * r_sf ^ 2 ≤ (2 + killingRatio L) * β := by
        have hrsf2 : r_sf ^ 2 ≤ 1 := by nlinarith [hrsf_pos.le, hrsf_le1]
        have hκ1 : κ ≤ (1 + killingRatio L) * β := by
          dsimp [κ]; unfold kappaStapledChart
          nlinarith [hβ1, hkr_pos, hca_le1]
        nlinarith [hκ_pos.le, hrsf2, hβ1]
      have hl1 := Real.log_le_log (by positivity) hκ_ub
      rw [Real.log_mul (by linarith) hβ_pos.ne'] at hl1
      have hkl_nn : 0 ≤ Real.log (2 + killingRatio L) := Real.log_nonneg (by linarith)
      nlinarith
    set A_in : ℝ := (D_f : ℝ) * Real.log (2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1)) +
      C_jac + Real.log (1 + κ * r_sf ^ 2) + 2
    set B_in : ℝ := D_max_fn Λ.card * (Real.log C_in1 + 1) + 2 * D_max_fn Λ.card +
      (Real.log (2 + killingRatio L) + 1) + 2
    have hsum_in : A_in ≤ B_in * (1 + Real.log β) := by
      dsimp only [A_in, B_in, C_jac]
      have hD_nn : 0 ≤ D_max_fn Λ.card := by dsimp [D_max_fn]; positivity
      nlinarith
    have h8k : 8 / κ ≤ (8 / c_κ) / β := by
      have hrw : (8 / c_κ) / β = 8 / (c_κ * β) := div_div 8 c_κ β
      rw [hrw]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hcκ_pos hβ_pos) hκ_ge
    have hAin_nn : 0 ≤ A_in := by
      have hDf_nn : 0 ≤ (D_f : ℝ) := Nat.cast_nonneg _
      have hl_a : 0 ≤ Real.log (2 + 2 * r_sf * L_act * ((D_f : ℝ) + 1)) :=
        Real.log_nonneg (by linarith)
      have hl_k : 0 ≤ Real.log (1 + κ * r_sf ^ 2) :=
        Real.log_nonneg (by linarith [mul_nonneg hκ_pos.le (sq_nonneg r_sf)])
      dsimp only [A_in]
      linarith [mul_nonneg hDf_nn hl_a]
    have h8c_nn : 0 ≤ (8 / c_κ) / β :=
      div_nonneg (div_nonneg (by norm_num) hcκ_pos.le) hβ_pos.le
    calc (8 / κ) * A_in
        ≤ ((8 / c_κ) / β) * (B_in * (1 + Real.log β)) :=
          mul_le_mul h8k hsum_in hAin_nn h8c_nn
      _ ≤ C_eq_vol Λ.card * (1 + Real.log β) / β := by
          have hC_eq : C_eq_vol Λ.card = (8 / c_κ) * B_in + 1 := rfl
          rw [hC_eq]
          have hnum : (8 / c_κ) * B_in * (1 + Real.log β) ≤
              ((8 / c_κ) * B_in + 1) * (1 + Real.log β) := by linarith
          have heq : ((8 / c_κ) / β) * (B_in * (1 + Real.log β)) =
              ((8 / c_κ) * B_in * (1 + Real.log β)) / β := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right hnum hβ_pos.le
  linarith

private lemma freeHoleStapledChartNegLogDensity_congr_off_touch_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (a β : ℝ) {W₁ W₂ : NonTreeLink4D Nc Nf → G}
    (hW : ∀ w : NonTreeLink4D Nc Nf, ¬ linkTouchesRegion hNf H_del w.1 → W₁ w = W₂ w)
    (V : Link4D Nc → G) :
    freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W₁ V =
      freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W₂ V := by
  funext x_f
  let v := embedFreeHoleToGlobalVec L hNf Λ H_del x_f
  let U₁ := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v
  let U₂ := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₂) v
  have hU : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf H_del e → U₁ e = U₂ e := fun e he ↦ by
    dsimp only [U₁, U₂]
    unfold blockFibreGroupField nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only; rw [hW ⟨e, hnt⟩ he]
    · rw [dite_eq_right hnt, dite_eq_right hnt]
  unfold freeHoleStapledChartNegLogDensity
  dsimp only
  have hP : (∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U₁ p)) =
      ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U₂ p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [plaquetteHolonomy4D_congr_off_touch hNf H_del hU (Finset.mem_compl.mp hp)]
  have hK : (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₂ ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [stapledLinkKer_congr_off_touch (carrierRange L) hNf (matrixPlaq L) a H_del hU
        (Finset.mem_compl.mp hℓ) (carrierOnto L (V ℓ))]
  change -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U₁ p)) -
      (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U₁ ℓ (carrierOnto L (V ℓ)))) -
      haarJacobianChartSum L Nc Nf v = _
  rw [hP, hK]

private def freeHoleShiftedBg_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_rem H_del : Finset (Site4D Nc))
    (W_bg : NonTreeLink4D Nc Nf → G)
    (y_r : Fin (freeHoleBlockFibreDim L hNf Λ_rem H_del) → ℝ) :
    NonTreeLink4D Nc Nf → G :=
  fun w ↦ liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
    (embedFreeHoleToGlobalVec L hNf Λ_rem H_del y_r) w.1)

private lemma nonTreeBgToGroupField_freeHoleShiftedBg_eq_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_rem H_del : Finset (Site4D Nc))
    (W_bg : NonTreeLink4D Nc Nf → G)
    (y_r : Fin (freeHoleBlockFibreDim L hNf Λ_rem H_del) → ℝ) :
    nonTreeBgToGroupField L (freeHoleShiftedBg_orp2b L hNf Λ_rem H_del W_bg y_r) =
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
        (embedFreeHoleToGlobalVec L hNf Λ_rem H_del y_r) := by
  funext e
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have hlhs : nonTreeBgToGroupField L
        (freeHoleShiftedBg_orp2b L hNf Λ_rem H_del W_bg y_r) e =
        carrierOnto L (freeHoleShiftedBg_orp2b L hNf Λ_rem H_del W_bg y_r ⟨e, he⟩) := by
      unfold nonTreeBgToGroupField extendTreeOne; rw [dite_eq_left he]
    rw [hlhs]
    unfold freeHoleShiftedBg_orp2b
    exact (liftFromCarrier_laws L).2 _
  · have hlhs : nonTreeBgToGroupField L
        (freeHoleShiftedBg_orp2b L hNf Λ_rem H_del W_bg y_r) e = 1 := by
      unfold nonTreeBgToGroupField extendTreeOne; rw [dite_eq_right he]
    have hrhs : blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
        (embedFreeHoleToGlobalVec L hNf Λ_rem H_del y_r) e = 1 := by
      unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
        extendTreeOne extendTreeZero
      rw [dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one]
    rw [hlhs, hrhs]

private def freeHoleSubRegionCoordEquiv_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ) (H_del : Finset (Site4D Nc)) :
    Fin (freeHoleBlockFibreDim L hNf Λ H_del) ≃
      Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del +
        freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) :=
  let m := blockFibreLieDim L
  let hm_pos : 0 < m := blockFibreLieDim_pos L
  let linkSplit : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ≃
      FreeHoleNonTreeIn4D Nc Nf hNf Λ_sub H_del ⊕
        FreeHoleNonTreeIn4D Nc Nf hNf (Λ \ Λ_sub) H_del :=
    { toFun := fun u ↦
        if hs : fineBlock4D hNf u.1.1.1 ∈ Λ_sub then
          Sum.inl ⟨u.1, hs, u.2.2⟩
        else
          Sum.inr ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2.1, hs⟩, u.2.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl u => ⟨u.1, hsub u.2.1, u.2.2⟩
        | Sum.inr u => ⟨u.1, (Finset.mem_sdiff.mp u.2.1).1, u.2.2⟩
      left_inv := fun u ↦ by
        dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl u => dsimp only; rw [dite_eq_left u.2.1]
        | inr u =>
            have hnot : fineBlock4D hNf u.1.1.1 ∉ Λ_sub := (Finset.mem_sdiff.mp u.2.1).2
            dsimp only; rw [dite_eq_right hnot] }
  let eΛ := ((freeHoleIndexEquiv hNf Λ H_del).prodCongr (Equiv.refl (Fin m))).trans
    (blockSlicePairEquiv_orp2b _ m hm_pos)
  let eSub := ((freeHoleIndexEquiv hNf Λ_sub H_del).prodCongr (Equiv.refl (Fin m))).trans
    (blockSlicePairEquiv_orp2b _ m hm_pos)
  let eRem := ((freeHoleIndexEquiv hNf (Λ \ Λ_sub) H_del).prodCongr (Equiv.refl (Fin m))).trans
    (blockSlicePairEquiv_orp2b _ m hm_pos)
  eΛ.symm.trans (((linkSplit.prodCongr (Equiv.refl (Fin m))).trans
    (Equiv.sumProdDistrib _ _ (Fin m))).trans ((eSub.sumCongr eRem).trans finSumFinEquiv))

private lemma freeHoleSubRegionCoordEquiv_apply_inl_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ) (H_del : Finset (Site4D Nc))
    (u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
    (hs : fineBlock4D hNf u.1.1.1 ∈ Λ_sub) (r : Fin (blockFibreLieDim L)) :
    freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
        (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
          (freeHoleIndexEquiv hNf Λ H_del u, r)) =
      Fin.castAdd (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del)
        (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
          (freeHoleIndexEquiv hNf Λ_sub H_del ⟨u.1, hs, u.2.2⟩, r)) := by
  dsimp only [freeHoleSubRegionCoordEquiv_orp2b, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm]
  rw [(blockSlicePairEquiv_orp2b _ (blockFibreLieDim L)
      (blockFibreLieDim_pos L)).symm_apply_apply]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    (freeHoleIndexEquiv hNf Λ H_del).symm_apply_apply, Equiv.coe_fn_mk]
  rw [dite_eq_left hs]
  simp only [Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finSumFinEquiv_apply_left]

private lemma freeHoleSubRegionCoordEquiv_apply_inr_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ) (H_del : Finset (Site4D Nc))
    (u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del)
    (hs : fineBlock4D hNf u.1.1.1 ∉ Λ_sub) (r : Fin (blockFibreLieDim L)) :
    freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
        (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
          (freeHoleIndexEquiv hNf Λ H_del u, r)) =
      Fin.natAdd (freeHoleBlockFibreDim L hNf Λ_sub H_del)
        (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
          (freeHoleIndexEquiv hNf (Λ \ Λ_sub) H_del
            ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2.1, hs⟩, u.2.2⟩, r)) := by
  dsimp only [freeHoleSubRegionCoordEquiv_orp2b, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm]
  rw [(blockSlicePairEquiv_orp2b _ (blockFibreLieDim L)
      (blockFibreLieDim_pos L)).symm_apply_apply]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    (freeHoleIndexEquiv hNf Λ H_del).symm_apply_apply, Equiv.coe_fn_mk]
  rw [dite_eq_right hs]
  simp only [Equiv.sumProdDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finSumFinEquiv_apply_right]

private lemma freeHoleStapledChartNegLogDensity_eq_of_groupField_and_jac_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ₁ Λ₂ H_del : Finset (Site4D Nc)) (a β : ℝ)
    (W₁ W₂ : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
    (x₁ : Fin (freeHoleBlockFibreDim L hNf Λ₁ H_del) → ℝ)
    (x₂ : Fin (freeHoleBlockFibreDim L hNf Λ₂ H_del) → ℝ)
    (J_r : ℝ)
    (hU : blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
          (embedFreeHoleToGlobalVec L hNf Λ₁ H_del x₁) =
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₂)
          (embedFreeHoleToGlobalVec L hNf Λ₂ H_del x₂))
    (hJ : haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ₁ H_del x₁) =
        haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ₂ H_del x₂) + J_r) :
    freeHoleStapledChartNegLogDensity L hNf Λ₁ H_del a β W₁ Vc x₁ =
      freeHoleStapledChartNegLogDensity L hNf Λ₂ H_del a β W₂ Vc x₂ - J_r := by
  let act : (Link4D Nf → carrierRange L) → ℝ := fun U ↦
    -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U p)) -
      (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ
          (carrierOnto L (Vc ℓ))))
  change act (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
        (embedFreeHoleToGlobalVec L hNf Λ₁ H_del x₁)) -
      haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ₁ H_del x₁) =
    (act (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₂)
        (embedFreeHoleToGlobalVec L hNf Λ₂ H_del x₂)) -
      haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ₂ H_del x₂)) - J_r
  rw [hU, hJ]
  exact sub_add_eq_sub_sub _ _ _

private lemma freeHoleStapledChartNegLogDensity_subRegion_split_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
    (x_s : Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ)
    (y_r : Fin (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) → ℝ) :
    freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc
        (fun idx ↦ Fin.append x_s y_r (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del idx)) =
      freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β
        (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc x_s -
      haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf (Λ \ Λ_sub) H_del y_r) := by
  let m := blockFibreLieDim L
  have hslice_split : ∀ w : NonTreeLink4D Nc Nf,
      coordBlockSlice (embedFreeHoleToGlobalVec L hNf Λ H_del
          (fun idx ↦ Fin.append x_s y_r
            (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del idx)))
          (nonTreeIndexEquiv Nc Nf w) =
        if hs : fineBlock4D hNf w.1.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del w.1 then
          coordBlockSlice x_s (freeHoleIndexEquiv hNf Λ_sub H_del ⟨w, hs⟩)
        else if hr : fineBlock4D hNf w.1.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del w.1 then
          coordBlockSlice y_r (freeHoleIndexEquiv hNf (Λ \ Λ_sub) H_del ⟨w, hr⟩)
        else 0 := fun w ↦ by
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ ∧ ¬ linkTouchesRegion hNf H_del w.1
    · rw [coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del _ w hw]
      by_cases hs : fineBlock4D hNf w.1.1 ∈ Λ_sub
      · have hs' : fineBlock4D hNf w.1.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del w.1 :=
          ⟨hs, hw.2⟩
        rw [dite_eq_left hs']
        funext r
        change Fin.append x_s y_r (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
            (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
              (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩, r))) =
          x_s (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
            (freeHoleIndexEquiv hNf Λ_sub H_del ⟨w, hs'⟩, r))
        rw [freeHoleSubRegionCoordEquiv_apply_inl_orp2b L hNf hsub H_del ⟨w, hw⟩ hs r,
          Fin.append_left]
      · have hs_not : ¬ (fineBlock4D hNf w.1.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del w.1) :=
          fun h ↦ hs h.1
        have hr' : fineBlock4D hNf w.1.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del w.1 :=
          ⟨Finset.mem_sdiff.mpr ⟨hw.1, hs⟩, hw.2⟩
        rw [dite_eq_right hs_not, dite_eq_left hr']
        funext r
        change Fin.append x_s y_r (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
            (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
              (freeHoleIndexEquiv hNf Λ H_del ⟨w, hw⟩, r))) =
          y_r (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L)
            (freeHoleIndexEquiv hNf (Λ \ Λ_sub) H_del ⟨w, hr'⟩, r))
        rw [freeHoleSubRegionCoordEquiv_apply_inr_orp2b L hNf hsub H_del ⟨w, hw⟩ hs r,
          Fin.append_right]
    · have hs_not : ¬ (fineBlock4D hNf w.1.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del w.1) :=
        fun h ↦ hw ⟨hsub h.1, h.2⟩
      have hr_not : ¬ (fineBlock4D hNf w.1.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del w.1) :=
        fun h ↦ hw ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩
      rw [coordBlockSlice_embedFreeHole_out_orp L hNf Λ H_del _ w hw,
        dite_eq_right hs_not, dite_eq_right hr_not]
  have hU_eq : blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
        (embedFreeHoleToGlobalVec L hNf Λ H_del
          (fun idx ↦ Fin.append x_s y_r
            (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del idx))) =
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r))
        (embedFreeHoleToGlobalVec L hNf Λ_sub H_del x_s) := by
    rw [nonTreeBgToGroupField_freeHoleShiftedBg_eq_orp2b]
    funext ef
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases hef : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hef, dite_eq_left hef, dite_eq_left hef, hslice_split ⟨ef, hef⟩]
      by_cases hs : fineBlock4D hNf ef.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del ef
      · have hr_not : ¬ (fineBlock4D hNf ef.1 ∈ (Λ \ Λ_sub) ∧
            ¬ linkTouchesRegion hNf H_del ef) :=
          fun hr ↦ (Finset.mem_sdiff.mp hr.1).2 hs.1
        rw [dite_eq_left hs,
          coordBlockSlice_embedFreeHole_in_orp L hNf Λ_sub H_del x_s ⟨ef, hef⟩ hs,
          coordBlockSlice_embedFreeHole_out_orp L hNf (Λ \ Λ_sub) H_del y_r ⟨ef, hef⟩ hr_not]
        have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext r; rfl
        rw [h0, expEucl_zero, mul_one]
      · rw [dite_eq_right hs,
          coordBlockSlice_embedFreeHole_out_orp L hNf Λ_sub H_del x_s ⟨ef, hef⟩ hs]
        have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext r; rfl
        rw [h0, expEucl_zero, mul_one]
        by_cases hr : fineBlock4D hNf ef.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del ef
        · rw [dite_eq_left hr,
            coordBlockSlice_embedFreeHole_in_orp L hNf (Λ \ Λ_sub) H_del y_r ⟨ef, hef⟩ hr]
        · rw [dite_eq_right hr,
            coordBlockSlice_embedFreeHole_out_orp L hNf (Λ \ Λ_sub) H_del y_r ⟨ef, hef⟩ hr]
    · rw [dite_eq_right hef, dite_eq_right hef, dite_eq_right hef, expEucl_zero, mul_one, mul_one]
  have hJ_eq : haarJacobianChartSum L Nc Nf
        (embedFreeHoleToGlobalVec L hNf Λ H_del
          (fun idx ↦ Fin.append x_s y_r
            (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del idx))) =
      haarJacobianChartSum L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ_sub H_del x_s) +
        haarJacobianChartSum L Nc Nf
          (embedFreeHoleToGlobalVec L hNf (Λ \ Λ_sub) H_del y_r) := by
    unfold haarJacobianChartSum
    rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf),
      ← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf),
      ← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hslice_split w]
    have hzero_j : Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (0 : Fin m → ℝ))))) = 0 := by
      have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext r; rfl
      rw [h0, map_zero, haarExpJacobian_zero,
        max_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), Real.log_one]
    by_cases hs : fineBlock4D hNf w.1.1 ∈ Λ_sub ∧ ¬ linkTouchesRegion hNf H_del w.1
    · have hr_not : ¬ (fineBlock4D hNf w.1.1 ∈ (Λ \ Λ_sub) ∧
          ¬ linkTouchesRegion hNf H_del w.1) := fun hr ↦ (Finset.mem_sdiff.mp hr.1).2 hs.1
      rw [dite_eq_left hs,
        coordBlockSlice_embedFreeHole_in_orp L hNf Λ_sub H_del x_s w hs,
        coordBlockSlice_embedFreeHole_out_orp L hNf (Λ \ Λ_sub) H_del y_r w hr_not,
        hzero_j, add_zero]
    · rw [dite_eq_right hs,
        coordBlockSlice_embedFreeHole_out_orp L hNf Λ_sub H_del x_s w hs,
        hzero_j, zero_add]
      by_cases hr : fineBlock4D hNf w.1.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del w.1
      · rw [dite_eq_left hr,
          coordBlockSlice_embedFreeHole_in_orp L hNf (Λ \ Λ_sub) H_del y_r w hr]
      · rw [dite_eq_right hr,
          coordBlockSlice_embedFreeHole_out_orp L hNf (Λ \ Λ_sub) H_del y_r w hr]
  exact freeHoleStapledChartNegLogDensity_eq_of_groupField_and_jac_orp2b L hNf Λ Λ_sub H_del
    a β W_bg (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc _ x_s _ hU_eq hJ_eq

private lemma boxProbExpect_marginal_le_of_split_orp2b
    {D_Λ D_sub D_rem : ℕ} (e : Fin D_Λ ≃ Fin (D_sub + D_rem))
    {r_sf B_const : ℝ} (hrsf_pos : 0 < r_sf)
    {H_Λ : (Fin D_Λ → ℝ) → ℝ} (hHΛ_c : Continuous H_Λ)
    {H_sub : (Fin D_rem → ℝ) → (Fin D_sub → ℝ) → ℝ}
    {J_rem : (Fin D_rem → ℝ) → ℝ}
    {φ : (Fin D_sub → ℝ) → ℝ} (hφ_c : Continuous φ)
    (hH_split : ∀ (x_s : Fin D_sub → ℝ) (y_r : Fin D_rem → ℝ),
      H_Λ (fun idx ↦ Fin.append x_s y_r (e idx)) = H_sub y_r x_s - J_rem y_r)
    (hcond : ∀ y_r : Fin D_rem → ℝ, (∀ j, y_r j ∈ Set.Icc (-r_sf) r_sf) →
      Continuous (H_sub y_r) ∧
      boxProbExpect D_sub (-r_sf) r_sf (H_sub y_r) φ ≤ B_const) :
    boxProbExpect D_Λ (-r_sf) r_sf H_Λ
      (fun x_Λ ↦ φ (fun i ↦ x_Λ (e.symm (Fin.castAdd D_rem i)))) ≤ B_const := by
  have hlt : -r_sf < r_sf := by linarith
  have hle : -r_sf ≤ r_sf := hlt.le
  let H_sum : (Fin (D_sub + D_rem) → ℝ) → ℝ := fun z ↦ H_Λ (fun idx ↦ z (e idx))
  let Φ_sum : (Fin (D_sub + D_rem) → ℝ) → ℝ := fun z ↦ φ (fun i ↦ z (Fin.castAdd D_rem i))
  have hHsum_c : Continuous H_sum :=
    hHΛ_c.comp (continuous_pi fun idx ↦ continuous_apply (e idx))
  have hΦsum_c : Continuous Φ_sum :=
    hφ_c.comp (continuous_pi fun i ↦ continuous_apply (Fin.castAdd D_rem i))
  have hreidx := boxProbExpect_reindex hle e hHsum_c hΦsum_c
  have hH_comp : (fun x_Λ : Fin D_Λ → ℝ ↦ H_sum (fun j ↦ x_Λ (e.symm j))) = H_Λ := by
    funext x_Λ; dsimp only [H_sum]
    refine congrArg H_Λ ?_
    funext idx; exact congrArg x_Λ (e.symm_apply_apply idx)
  have hΦ_comp : (fun x_Λ : Fin D_Λ → ℝ ↦ Φ_sum (fun j ↦ x_Λ (e.symm j))) =
      fun x_Λ ↦ φ (fun i ↦ x_Λ (e.symm (Fin.castAdd D_rem i))) := rfl
  rw [hH_comp, hΦ_comp] at hreidx
  rw [hreidx]
  unfold boxProbExpect
  have hZ_pos : 0 < boxIterIntegral (D_sub + D_rem) (-r_sf) r_sf (fun z ↦ Real.exp (-H_sum z)) :=
    boxPartition_pos hlt hHsum_c
  rw [div_le_iff₀ hZ_pos]
  let e_swap : Fin (D_rem + D_sub) ≃ Fin (D_sub + D_rem) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin D_rem) (Fin D_sub)).trans finSumFinEquiv)
  have hswap_app : ∀ (y_r : Fin D_rem → ℝ) (x_s : Fin D_sub → ℝ),
      (fun j ↦ (Fin.append y_r x_s) (e_swap.symm j)) = Fin.append x_s y_r := fun y_r x_s ↦ by
    funext j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s with
    | inl i =>
        dsimp only [e_swap, Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [finSumFinEquiv.symm_apply_apply]
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl,
          finSumFinEquiv_apply_right, Fin.append_right, finSumFinEquiv_apply_left,
          Fin.append_left]
    | inr i =>
        dsimp only [e_swap, Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [finSumFinEquiv.symm_apply_apply]
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr,
          finSumFinEquiv_apply_right, Fin.append_right, finSumFinEquiv_apply_left,
          Fin.append_left]
  have hsw_proj_c : Continuous (fun z : Fin (D_rem + D_sub) → ℝ ↦ fun j ↦ z (e_swap.symm j)) :=
    continuous_pi fun j ↦ continuous_apply (e_swap.symm j)
  have hexp_neg_c : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hsw_den_c : Continuous (fun z : Fin (D_rem + D_sub) → ℝ ↦
      Real.exp (-H_sum (fun j ↦ z (e_swap.symm j)))) :=
    hexp_neg_c.comp (hHsum_c.comp hsw_proj_c)
  have hsw_num_c : Continuous (fun z : Fin (D_rem + D_sub) → ℝ ↦
      Φ_sum (fun j ↦ z (e_swap.symm j)) * Real.exp (-H_sum (fun j ↦ z (e_swap.symm j)))) :=
    (hΦsum_c.comp hsw_proj_c).mul hsw_den_c
  have hsw_den_app_c := continuous_boxIterIntegral_parameter D_sub (-r_sf) r_sf
    (F := fun y_r x_s ↦ Real.exp (-H_sum (fun j ↦ (Fin.append y_r x_s) (e_swap.symm j))))
    (hsw_den_c.comp (continuous_append_pair D_rem D_sub))
  have hsw_num_app_c := continuous_boxIterIntegral_parameter D_sub (-r_sf) r_sf
    (F := fun y_r x_s ↦ Φ_sum (fun j ↦ (Fin.append y_r x_s) (e_swap.symm j)) *
      Real.exp (-H_sum (fun j ↦ (Fin.append y_r x_s) (e_swap.symm j))))
    (hsw_num_c.comp (continuous_append_pair D_rem D_sub))
  have hnum_sw := (boxIterIntegral_reindex hle e_swap
    (f := fun z ↦ Φ_sum z * Real.exp (-H_sum z))
    (hΦsum_c.mul (hexp_neg_c.comp hHsum_c))).symm.trans
    (boxIterIntegral_append_split hle D_rem D_sub hsw_num_c)
  have hden_sw := (boxIterIntegral_reindex hle e_swap
    (f := fun z ↦ Real.exp (-H_sum z))
    (hexp_neg_c.comp hHsum_c)).symm.trans
    (boxIterIntegral_append_split hle D_rem D_sub hsw_den_c)
  rw [hnum_sw, hden_sw, ← boxIterIntegral_const_mul' hle D_rem B_const hsw_den_app_c]
  refine boxIterIntegral_mono_on_box_orp2b D_rem hrsf_pos.le hsw_num_app_c
    (continuous_const.mul hsw_den_app_c) fun y_r hy_r ↦ ?_
  obtain ⟨hHyr_c, hExp_yr⟩ := hcond y_r hy_r
  unfold boxProbExpect at hExp_yr
  have hZyr_pos : 0 < boxIterIntegral D_sub (-r_sf) r_sf
      (fun x_s ↦ Real.exp (-H_sub y_r x_s)) :=
    boxPartition_pos hlt hHyr_c
  rw [div_le_iff₀ hZyr_pos] at hExp_yr
  set J_yr := Real.exp (J_rem y_r)
  have hΦ_app : ∀ x_s : Fin D_sub → ℝ, Φ_sum (Fin.append x_s y_r) = φ x_s := fun x_s ↦
    congrArg φ (funext fun i ↦ Fin.append_left x_s y_r i)
  have hH_app : ∀ x_s : Fin D_sub → ℝ,
      Real.exp (-H_sum (Fin.append x_s y_r)) =
        J_yr * Real.exp (-H_sub y_r x_s) := fun x_s ↦ by
    dsimp only [H_sum, J_yr]
    rw [hH_split x_s y_r, neg_sub, sub_eq_add_neg, Real.exp_add]
  have h1 : (fun x_s ↦ Φ_sum (fun j ↦ Fin.append y_r x_s (e_swap.symm j)) *
        Real.exp (-H_sum (fun j ↦ Fin.append y_r x_s (e_swap.symm j)))) =
      fun x_s ↦ J_yr * (φ x_s * Real.exp (-H_sub y_r x_s)) := by
    funext x_s; rw [hswap_app y_r x_s, hΦ_app x_s, hH_app x_s]; exact mul_left_comm _ _ _
  have h2 : (fun x_s ↦ Real.exp (-H_sum (fun j ↦ Fin.append y_r x_s (e_swap.symm j)))) =
      fun x_s ↦ J_yr * Real.exp (-H_sub y_r x_s) := by
    funext x_s; rw [hswap_app y_r x_s, hH_app x_s]
  have hf1_c : Continuous (fun x_s : Fin D_sub → ℝ ↦ φ x_s * Real.exp (-H_sub y_r x_s)) :=
    hφ_c.mul (Real.continuous_exp.comp hHyr_c.neg)
  have hf2_c : Continuous (fun x_s : Fin D_sub → ℝ ↦ Real.exp (-H_sub y_r x_s)) :=
    Real.continuous_exp.comp hHyr_c.neg
  rw [h1, h2,
    boxIterIntegral_const_mul' hle D_sub J_yr hf1_c,
    boxIterIntegral_const_mul' hle D_sub J_yr hf2_c]
  have hJ_pos : 0 < J_yr := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_left hExp_yr hJ_pos.le).trans_eq (mul_left_comm J_yr B_const _)

private lemma freeHoleStapledChart_subRegion_marginal_expect_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ_sub Λ : Finset (Site4D Nc)} (hsub : Λ_sub ⊆ Λ) (H_del : Finset (Site4D Nc))
    {a β r_sf B_const : ℝ} (hrsf_pos : 0 < r_sf)
    (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
    (hHΛ_c : Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc))
    {φ : (Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ) → ℝ}
    (hφ_c : Continuous φ)
    (hcond : ∀ y_r : Fin (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) → ℝ,
      (∀ j, y_r j ∈ Set.Icc (-r_sf) r_sf) →
      Continuous (freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β
        (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc) ∧
      boxProbExpect (freeHoleBlockFibreDim L hNf Λ_sub H_del) (-r_sf) r_sf
        (freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β
          (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc) φ ≤ B_const) :
    let e := freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
    let proj_sub : (Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ) →
        (Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ) :=
      fun x_Λ i ↦ x_Λ (e.symm (Fin.castAdd (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) i))
    boxProbExpect (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
      (freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc)
      (fun x_Λ ↦ φ (proj_sub x_Λ)) ≤ B_const :=
  boxProbExpect_marginal_le_of_split_orp2b
    (freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del) hrsf_pos hHΛ_c hφ_c
    (fun x_s y_r ↦ freeHoleStapledChartNegLogDensity_subRegion_split_orp2b
      L hNf hsub H_del a β W_bg Vc x_s y_r)
    hcond

private lemma carrierRange_inv_frobNorm_diff_eq_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a b : carrierRange L) :
    frobNorm ((a⁻¹).1.1 - (b⁻¹).1.1) = frobNorm (a.1.1 - b.1.1) := by
  have ha : (a⁻¹).1.1 = (a.1.1)ᴴ := by
    rw [Subgroup.coe_inv, unitary_inv_val_eq_star_orp2]
  have hb : (b⁻¹).1.1 = (b.1.1)ᴴ := by
    rw [Subgroup.coe_inv, unitary_inv_val_eq_star_orp2]
  rw [ha, hb, ← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]

private def freeHoleOuterShells4D_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (j : ℕ) : Finset (Site4D Nc) :=
  annulusOuterShells4D z₀ 0 n j \ H_del

private def freeHoleShell4D_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ) : Finset (Site4D Nc) :=
  annulusBlockShell4D z₀ 0 n k \ H_del

private abbrev freeHoleShellDim4D_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ) : ℕ :=
  freeHoleBlockFibreDim L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del

private lemma freeHoleOuterShells4D_zero_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) :
    freeHoleOuterShells4D_orp2b z₀ n H_del 0 = freeHoleShell4D_orp2b z₀ n H_del 0 := by
  ext w; simp [freeHoleOuterShells4D_orp2b, freeHoleShell4D_orp2b, annulusOuterShells4D]

private lemma freeHoleShell_disjoint_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (freeHoleShell4D_orp2b z₀ n H_del k₁) (freeHoleShell4D_orp2b z₀ n H_del k₂) :=
  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
    ((concentricBlockAnnulus_biUnion_disjoint z₀ 0 n).1 hne)

private lemma freeHoleOuterShells4D_succ_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (j : ℕ) :
    freeHoleOuterShells4D_orp2b z₀ n H_del (j + 1) =
      freeHoleShell4D_orp2b z₀ n H_del (j + 1) ∪ freeHoleOuterShells4D_orp2b z₀ n H_del j ∧
    Disjoint (freeHoleShell4D_orp2b z₀ n H_del (j + 1))
      (freeHoleOuterShells4D_orp2b z₀ n H_del j) := by
  have h1 : annulusOuterShells4D z₀ 0 n (j + 1) =
      annulusBlockShell4D z₀ 0 n (j + 1) ∪ annulusOuterShells4D z₀ 0 n j := by
    ext w
    simp only [annulusOuterShells4D, Finset.mem_biUnion, Finset.mem_range_succ_iff,
      Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hwk⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl hwk
      · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hwk⟩
    · rintro (hwj | ⟨k, hlt, hwk⟩)
      · exact ⟨j + 1, le_rfl, hwj⟩
      · exact ⟨k, Nat.le_succ_of_le hlt, hwk⟩
  refine ⟨?_, ?_⟩
  · ext w
    simp only [freeHoleOuterShells4D_orp2b, freeHoleShell4D_orp2b, h1, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  · refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    have ha1 : w ∈ annulusBlockShell4D z₀ 0 n (j + 1) := (Finset.mem_sdiff.mp hw1).1
    have ha2 : w ∈ annulusOuterShells4D z₀ 0 n j := (Finset.mem_sdiff.mp hw2).1
    obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp ha2
    have hne : j + 1 ≠ k := Nat.ne_of_gt (Finset.mem_range.mp hk)
    exact Finset.disjoint_left.mp
      ((concentricBlockAnnulus_biUnion_disjoint z₀ 0 n).1 hne) ha1 hwk

private lemma freeHoleOuterShells4D_top_orp2b {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) :
    freeHoleOuterShells4D_orp2b z₀ n H_del n = concentricBlockBall4D z₀ n \ H_del := by
  unfold freeHoleOuterShells4D_orp2b
  rw [(concentricBlockAnnulus_biUnion_disjoint z₀ 0 n).2, concentricBlockAnnulus_zero_eq_ball]
  rfl

private lemma coordBlockSlice_annulusCoordPairEquiv_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf Λ) (r : Fin (blockFibreLieDim L)) :
    coordBlockSlice x (regNonTreeIndexEquiv hNf Λ u) r =
      x (annulusCoordPairEquiv4D L hNf Λ (u, r)) := rfl

private def plaqBoundaryLink_orp2b {Nf : Fin 4 → ℕ} (p : Plaquette4D Nf) : Fin 4 → Link4D Nf
  | 0 => (p.1, p.2.1.1)
  | 1 => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | 2 => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | 3 => (p.1, p.2.1.2)

private lemma card_plaquettes_containing_link_le_six_orp2b
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (e₀ : Link4D Nf) :
    (Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
      plaqBoundaryLink_orp2b pr.1 pr.2 = e₀)).card ≤ 6 := by
  let enc : { pr : Plaquette4D Nf × Fin 4 // plaqBoundaryLink_orp2b pr.1 pr.2 = e₀ } →
      Bool × { ν : Fin 4 // ν ≠ e₀.2 } := fun ⟨⟨p, r⟩, hpr⟩ ↦
    match r, hpr with
    | 0, h0 =>
        have hlt : e₀.2 < p.2.1.2 := by
          have hm : p.2.1.1 = e₀.2 := congrArg Prod.snd h0
          rw [← hm]; exact p.2.2
        (false, ⟨p.2.1.2, (ne_of_lt hlt).symm⟩)
    | 1, h1 =>
        have hlt : p.2.1.1 < e₀.2 := by
          have hm : p.2.1.2 = e₀.2 := congrArg Prod.snd h1
          rw [← hm]; exact p.2.2
        (true, ⟨p.2.1.1, ne_of_lt hlt⟩)
    | 2, h2 =>
        have hlt : e₀.2 < p.2.1.2 := by
          have hm : p.2.1.1 = e₀.2 := congrArg Prod.snd h2
          rw [← hm]; exact p.2.2
        (true, ⟨p.2.1.2, (ne_of_lt hlt).symm⟩)
    | 3, h3 =>
        have hlt : p.2.1.1 < e₀.2 := by
          have hm : p.2.1.2 = e₀.2 := congrArg Prod.snd h3
          rw [← hm]; exact p.2.2
        (false, ⟨p.2.1.1, ne_of_lt hlt⟩)
  have shift_inj : ∀ (ν : Fin 4),
      Function.Injective (fun x : Site4D Nf ↦ shiftSite4D x ν) := by
    intro ν x₁ x₂ heq
    funext ρ
    by_cases hρ : ρ = ν
    · subst hρ
      have h := congrFun heq ρ
      simp only [shiftSite4D, Function.update_self] at h
      exact add_right_cancel h
    · have h := congrFun heq ρ
      simpa [shiftSite4D, hρ] using h
  have hinj : Function.Injective enc := by
    rintro ⟨⟨⟨x₁, ⟨⟨μ₁, ν₁⟩, hlt₁⟩⟩, r₁⟩, h₁⟩
      ⟨⟨⟨x₂, ⟨⟨μ₂, ν₂⟩, hlt₂⟩⟩, r₂⟩, h₂⟩ henc
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp [enc, plaqBoundaryLink_orp2b] at h₁ h₂ henc
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have hν' : ν₁ = ν₂ := Subtype.ext_iff.mp hν
      have hx : x₁ = x₂ := (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
      have hμ : μ₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hx hμ hν'; rfl
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : ν₁ = μ₂ := Subtype.ext_iff.mp hν
      have h2 : μ₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h1 ▸ hlt₁) (h2 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hμ⟩ := Prod.mk.inj henc
      have hμ' : μ₁ = μ₂ := Subtype.ext_iff.mp hμ
      have hν' : ν₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hμ' hν'
      have hx : x₁ = x₂ :=
        shift_inj μ₁ ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm)
      subst hx; rfl
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : μ₁ = ν₂ := Subtype.ext_iff.mp hν
      have h2 : ν₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h2 ▸ hlt₁) (h1 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : ν₁ = μ₂ := Subtype.ext_iff.mp hν
      have h2 : μ₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h1 ▸ hlt₁) (h2 ▸ hlt₂)) (lt_irrefl _)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have hν' : ν₁ = ν₂ := Subtype.ext_iff.mp hν
      have hμ' : μ₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      subst hμ' hν'
      have hx : x₁ = x₂ :=
        shift_inj ν₁ ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm)
      subst hx; rfl
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hν⟩ := Prod.mk.inj henc
      have h1 : μ₁ = ν₂ := Subtype.ext_iff.mp hν
      have h2 : ν₁ = μ₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      exact absurd (lt_trans (h2 ▸ hlt₁) (h1 ▸ hlt₂)) (lt_irrefl _)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · exact absurd (Prod.mk.inj henc).1 (by decide)
    · obtain ⟨_, hμ⟩ := Prod.mk.inj henc
      have hμ' : μ₁ = μ₂ := Subtype.ext_iff.mp hμ
      have hν' : ν₁ = ν₂ := (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
      have hx : x₁ = x₂ := (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
      subst hx hμ' hν'; rfl
  have hcard_cod : Fintype.card (Bool × { ν : Fin 4 // ν ≠ e₀.2 }) = 6 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hc : ∀ α₀ : Fin 4, Fintype.card { ν : Fin 4 // ν ≠ α₀ } = 3 :=
      fun α₀ ↦ by fin_cases α₀ <;> decide
    rw [hc e₀.2]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_le_of_injective enc hinj).trans (le_of_eq hcard_cod)

private def freeHoleCoordPairEquiv_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc)) :
    (FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del × Fin (blockFibreLieDim L)) ≃
      Fin (freeHoleBlockFibreDim L hNf Λ H_del) :=
  ((freeHoleIndexEquiv hNf Λ H_del).prodCongr (Equiv.refl _)).trans
    (blockSlicePairEquiv_orp2b _ (blockFibreLieDim L) (blockFibreLieDim_pos L))

private lemma coordBlockSlice_freeHoleCoordPair_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ H_del : Finset (Site4D Nc))
    (x : Fin (freeHoleBlockFibreDim L hNf Λ H_del) → ℝ)
    (u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del) (r : Fin (blockFibreLieDim L)) :
    coordBlockSlice x (freeHoleIndexEquiv hNf Λ H_del u) r =
      x (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r)) := rfl

private def freeHoleUnionSplitEquiv_orp2b
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ Λ : Finset (Site4D Nc)} (hun : Λ = Λ₁ ∪ Λ₂) (hdisj : Disjoint Λ₁ Λ₂)
    (H_del : Finset (Site4D Nc)) :
    FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del ≃
      (FreeHoleNonTreeIn4D Nc Nf hNf Λ₁ H_del ⊕ FreeHoleNonTreeIn4D Nc Nf hNf Λ₂ H_del) where
  toFun u :=
    if h1 : fineBlock4D hNf u.1.1.1 ∈ Λ₁ then
      Sum.inl ⟨u.1, h1, u.2.2⟩
    else
      Sum.inr ⟨u.1, (Finset.mem_union.mp (hun ▸ u.2.1)).resolve_left h1, u.2.2⟩
  invFun
    | Sum.inl u₁ => ⟨u₁.1, hun.symm ▸ Finset.mem_union_left Λ₂ u₁.2.1, u₁.2.2⟩
    | Sum.inr u₂ => ⟨u₂.1, hun.symm ▸ Finset.mem_union_right Λ₁ u₂.2.1, u₂.2.2⟩
  left_inv u := by dsimp only; split_ifs <;> rfl
  right_inv s := by
    cases s with
    | inl u₁ => dsimp only; rw [dite_eq_left u₁.2.1]
    | inr u₂ =>
        have hnot1 : fineBlock4D hNf u₂.1.1.1 ∉ Λ₁ := Finset.disjoint_right.mp hdisj u₂.2.1
        dsimp only; rw [dite_eq_right hnot1]

private def freeHoleOuterPairToFlatEquiv_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) :
    ∀ j : ℕ,
      (FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleOuterShells4D_orp2b z₀ n H_del j) H_del ×
          Fin (blockFibreLieDim L)) ≃
        Fin (flatDim (freeHoleShellDim4D_orp2b L hNf z₀ n H_del) j)
  | 0 =>
      let h0 : freeHoleOuterShells4D_orp2b z₀ n H_del 0 = freeHoleShell4D_orp2b z₀ n H_del 0 := by
        ext w; simp [freeHoleOuterShells4D_orp2b, freeHoleShell4D_orp2b, annulusOuterShells4D]
      let eSub : FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleOuterShells4D_orp2b z₀ n H_del 0) H_del ≃
          FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del :=
        { toFun := fun u ↦ ⟨u.1, h0 ▸ u.2.1, u.2.2⟩
          invFun := fun u ↦ ⟨u.1, h0.symm ▸ u.2.1, u.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      (eSub.prodCongr (Equiv.refl _)).trans
        (freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del)
  | j + 1 =>
      let hs := freeHoleOuterShells4D_succ_orp2b z₀ n H_del j
      let eSplit := freeHoleUnionSplitEquiv_orp2b hNf hs.1 hs.2 H_del
      ((eSplit.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (((freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z₀ n H_del (j + 1))
            H_del).sumCongr
          (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j)).trans finSumFinEquiv)

private def freeHoleBallEquivFlatDim_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) :
    Fin (freeHoleBlockFibreDim L hNf (concentricBlockBall4D z₀ n \ H_del) H_del) ≃
      Fin (flatDim (freeHoleShellDim4D_orp2b L hNf z₀ n H_del) n) :=
  let htop := freeHoleOuterShells4D_top_orp2b z₀ n H_del
  let eSub : FreeHoleNonTreeIn4D Nc Nf hNf (concentricBlockBall4D z₀ n \ H_del) H_del ≃
      FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleOuterShells4D_orp2b z₀ n H_del n) H_del :=
    { toFun := fun u ↦ ⟨u.1, htop.symm ▸ u.2.1, u.2.2⟩
      invFun := fun u ↦ ⟨u.1, htop ▸ u.2.1, u.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (freeHoleCoordPairEquiv_orp2b L hNf (concentricBlockBall4D z₀ n \ H_del) H_del).symm.trans
    ((eSub.prodCongr (Equiv.refl _)).trans
      (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del n))

private lemma flatLayerProj_zero_pos_orp2b (D : ℕ → ℕ) {k : ℕ} (hk : k = 0)
    (z : Fin (flatDim D 0) → ℝ) :
    flatLayerProj D 0 k z = fun i ↦ z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_eq_left hk

private lemma flatLayerProj_succ_pos_orp2b (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k = M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z =
      fun i ↦ flatHead D (M + 1) z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_eq_left hk

private lemma flatLayerProj_succ_neg_orp2b (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k ≠ M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z = flatLayerProj D M k (flatTail D M z) := by
  dsimp only [flatLayerProj]; exact dite_eq_right hk

private lemma freeHoleOuterPairEquiv_reads_flatLayerProj_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) :
    ∀ (j : ℕ) (z : Fin (flatDim (freeHoleShellDim4D_orp2b L hNf z₀ n H_del) j) → ℝ)
      (k : ℕ), k ≤ j →
      ∀ (w : NonTreeLink4D Nc Nf) (hnot : ¬ linkTouchesRegion hNf H_del w.1)
      (hw : fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k)
      (hw_out : fineBlock4D hNf w.1.1 ∈ freeHoleOuterShells4D_orp2b z₀ n H_del j)
      (r : Fin (blockFibreLieDim L)),
      z (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j (⟨w, hw_out, hnot⟩, r)) =
        flatLayerProj (freeHoleShellDim4D_orp2b L hNf z₀ n H_del) j k z
          (freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
            (⟨w, hw, hnot⟩, r))
  | 0, z, k, hkj, w, hnot, hw, hw_out, r => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
      subst hk0
      rw [flatLayerProj_zero_pos_orp2b _ rfl]
      dsimp only [freeHoleOuterPairToFlatEquiv_orp2b, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, Fin.cast]
      congr 1
  | j + 1, z, k, hkj, w, hnot, hw, hw_out, r => by
      let D := freeHoleShellDim4D_orp2b L hNf z₀ n H_del
      have hstep_eq : freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del (j + 1)
          (⟨w, hw_out, hnot⟩, r) =
        finSumFinEquiv
          (((freeHoleCoordPairEquiv_orp2b L hNf
              (freeHoleShell4D_orp2b z₀ n H_del (j + 1)) H_del).sumCongr
            (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j))
            (Equiv.sumProdDistrib _ _ _
              (freeHoleUnionSplitEquiv_orp2b hNf
                (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).1
                (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).2 H_del
                ⟨w, hw_out, hnot⟩, r))) := rfl
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · have hproj_top : flatLayerProj D (j + 1) (j + 1) z = flatHead D (j + 1) z := by
          rw [flatLayerProj_succ_pos_orp2b _ j rfl]; rfl
        rw [hproj_top]
        have hsp : freeHoleUnionSplitEquiv_orp2b hNf
            (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).1
            (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).2 H_del
            ⟨w, hw_out, hnot⟩ = Sum.inl ⟨w, hw, hnot⟩ := by
          unfold freeHoleUnionSplitEquiv_orp2b
          dsimp only [Equiv.coe_fn_mk]; rw [dite_eq_left hw]
        have hidx : freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del (j + 1)
            (⟨w, hw_out, hnot⟩, r) =
          Fin.castAdd (flatDim D j)
            (freeHoleCoordPairEquiv_orp2b L hNf
              (freeHoleShell4D_orp2b z₀ n H_del (j + 1)) H_del (⟨w, hw, hnot⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((freeHoleCoordPairEquiv_orp2b L hNf
                (freeHoleShell4D_orp2b z₀ n H_del (j + 1)) H_del).sumCongr
              (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact congrArg z hidx
      · have hne : k ≠ j + 1 := Nat.ne_of_lt hlt
        rw [flatLayerProj_succ_neg_orp2b _ j hne z]
        have hnot_top : fineBlock4D hNf w.1.1 ∉ freeHoleShell4D_orp2b z₀ n H_del (j + 1) :=
          Finset.disjoint_left.mp (freeHoleShell_disjoint_orp2b z₀ n H_del hne) hw
        have hw_j : fineBlock4D hNf w.1.1 ∈ freeHoleOuterShells4D_orp2b z₀ n H_del j := by
          have hm : fineBlock4D hNf w.1.1 ∈
              freeHoleShell4D_orp2b z₀ n H_del (j + 1) ∪
                freeHoleOuterShells4D_orp2b z₀ n H_del j :=
            (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).1 ▸ hw_out
          exact (Finset.mem_union.mp hm).resolve_left hnot_top
        have hsp : freeHoleUnionSplitEquiv_orp2b hNf
            (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).1
            (freeHoleOuterShells4D_succ_orp2b z₀ n H_del j).2 H_del
            ⟨w, hw_out, hnot⟩ = Sum.inr ⟨w, hw_j, hnot⟩ := by
          unfold freeHoleUnionSplitEquiv_orp2b
          dsimp only [Equiv.coe_fn_mk]; rw [dite_eq_right hnot_top]
        have hidx : freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del (j + 1)
            (⟨w, hw_out, hnot⟩, r) =
          Fin.natAdd (D (j + 1))
            (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j (⟨w, hw_j, hnot⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((freeHoleCoordPairEquiv_orp2b L hNf
                (freeHoleShell4D_orp2b z₀ n H_del (j + 1)) H_del).sumCongr
              (freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact (congrArg z hidx).trans
          (freeHoleOuterPairEquiv_reads_flatLayerProj_orp2b L hNf z₀ n H_del j
            (flatTail D j z) k (Nat.lt_succ_iff.mp hlt) w hnot hw hw_j r)

private def freeHoleShellJacSum_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ)
    (v_k : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ) : ℝ :=
  ∑ idx : Fin (Fintype.card
      (FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del)),
    Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
      (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2 (coordBlockSlice v_k idx)))))

private def freeHoleExtConst_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G) : ℝ :=
  let V_bg := nonTreeBgToGroupField L W_bg
  (-β * ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ n < plaquetteMinShellDist hNf z₀ p),
    matrixPlaq L (plaquetteHolonomy4D V_bg p)) -
  (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ n < coarseLinkMinShellDist z₀ ℓ),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a V_bg ℓ (carrierOnto L (V ℓ))))

private def freeHoleInnerPot_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (y_n : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del n) → ℝ) : ℝ :=
  let U_y := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
    (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del n) H_del y_n)
  (-β * ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ plaquetteMaxShellDist hNf z₀ p = 0),
    matrixPlaq L (plaquetteHolonomy4D U_y p)) -
  (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)))) -
  freeHoleShellJacSum_orp2b L hNf z₀ n H_del n y_n

private def freeHoleLayerCoupling_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G) (k : ℕ)
    (y : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del (k + 1)) → ℝ)
    (x : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ) : ℝ :=
  let U_yx := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
    (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y +
      embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del x)
  (-β * ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n - k),
    matrixPlaq L (plaquetteHolonomy4D U_yx p)) -
  (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n - k),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_yx ℓ (carrierOnto L (V ℓ)))) -
  freeHoleShellJacSum_orp2b L hNf z₀ n H_del k x

private def freeHoleOuterPot_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (x₀ : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del 0) → ℝ) : ℝ :=
  let U_0 := blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
    (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del x₀)
  (-β * ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ plaquetteMinShellDist hNf z₀ p ≤ n ∧ n < plaquetteMaxShellDist hNf z₀ p),
    matrixPlaq L (plaquetteHolonomy4D U_0 p)) -
  (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ coarseLinkMinShellDist z₀ ℓ ≤ n ∧ n < coarseLinkMaxShellDist z₀ ℓ),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_0 ℓ (carrierOnto L (V ℓ))))

private lemma flatLayeredDensity_eq_sum_layers_orp2b {D : ℕ → ℕ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) :
    ∀ (j : ℕ) (t : ℝ) (z : Fin (flatDim D j) → ℝ),
      flatLayeredDensity D A B j t z =
        (∑ k ∈ Finset.range j,
          A k (flatLayerProj D j (k + 1) z) (flatLayerProj D j k z)) +
        B t (flatLayerProj D j 0 z)
  | 0, t, z => by
      dsimp only [flatLayeredDensity]
      have h0 : flatLayerProj D 0 0 z = z := flatLayerProj_zero_pos_orp2b D rfl z
      rw [h0]; simp
  | j + 1, t, z => by
      change A j (flatHead D (j + 1) z) (flatHead D j (flatTail D j z)) +
          flatLayeredDensity D A B j t (flatTail D j z) = _
      rw [flatLayeredDensity_eq_sum_layers_orp2b A B j t (flatTail D j z),
        Finset.sum_range_succ]
      have htop : flatLayerProj D (j + 1) (j + 1) z = flatHead D (j + 1) z :=
        flatLayerProj_succ_pos_orp2b D j rfl z
      have hsub : flatLayerProj D (j + 1) j z = flatHead D j (flatTail D j z) := by
        rw [flatLayerProj_succ_neg_orp2b D j (Nat.ne_of_lt (Nat.lt_succ_self j))]
        cases j with
        | zero => exact flatLayerProj_zero_pos_orp2b D rfl (flatTail D 0 z)
        | succ j' => exact flatLayerProj_succ_pos_orp2b D j' rfl (flatTail D (j' + 1) z)
      have h0 : flatLayerProj D (j + 1) 0 z = flatLayerProj D j 0 (flatTail D j z) :=
        flatLayerProj_succ_neg_orp2b D j (Nat.ne_of_lt (Nat.zero_lt_succ j)) z
      have hsum : (∑ k ∈ Finset.range j,
            A k (flatLayerProj D (j + 1) (k + 1) z) (flatLayerProj D (j + 1) k z)) =
          ∑ k ∈ Finset.range j,
            A k (flatLayerProj D j (k + 1) (flatTail D j z))
              (flatLayerProj D j k (flatTail D j z)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hlt : k < j := Finset.mem_range.mp hk
          rw [flatLayerProj_succ_neg_orp2b D j (Nat.ne_of_lt (Nat.succ_lt_succ hlt)) z,
            flatLayerProj_succ_neg_orp2b D j (Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)) z]
      rw [htop, hsub, h0, hsum]; ring

private lemma finset_bucket_partition_zero_orp2b {ι : Type*} (S : Finset ι)
    (n : ℕ) (mn mx : ι → ℕ) (hmn_le : ∀ i ∈ S, mn i ≤ mx i) (f : ι → ℝ) :
    (∑ i ∈ S, f i) =
      (∑ i ∈ S.filter (fun i ↦ n < mn i), f i) +
      (∑ i ∈ S.filter (fun i ↦ mx i = 0), f i) +
      (∑ k ∈ Finset.range n, ∑ i ∈ S.filter (fun i ↦ mx i = n - k), f i) +
      (∑ i ∈ S.filter (fun i ↦ mn i ≤ n ∧ n < mx i), f i) := by
  classical
  let S₁ := S.filter (fun i ↦ n < mn i)
  let S₂ := S.filter (fun i ↦ mx i = 0)
  let S₃ := (Finset.range n).biUnion (fun k ↦ S.filter (fun i ↦ mx i = n - k))
  let S₄ := S.filter (fun i ↦ mn i ≤ n ∧ n < mx i)
  have hpw3 : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k ↦ S.filter (fun i ↦ mx i = n - k)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hlt₁ : k₁ < n := Finset.mem_range.mp hk₁
    have hlt₂ : k₂ < n := Finset.mem_range.mp hk₂
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  rw [← Finset.sum_biUnion hpw3]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    have hle := hmn_le i (Finset.mem_filter.mp h1).1; omega
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun i h12 h3 ↦ by
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
    have hlt : k < n := Finset.mem_range.mp hk
    have a3 := (Finset.mem_filter.mp hik).2
    have hle := hmn_le i (Finset.mem_filter.mp hik).1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have a1 := (Finset.mem_filter.mp h1).2; omega
    · have a2 := (Finset.mem_filter.mp h2).2; omega
  have hd123_4 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ :=
    Finset.disjoint_left.mpr fun i h123 h4 ↦ by
      have a4 := (Finset.mem_filter.mp h4).2
      have hle := hmn_le i (Finset.mem_filter.mp h4).1
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have a1 := (Finset.mem_filter.mp h1).2; omega
        · have a2 := (Finset.mem_filter.mp h2).2; omega
      · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
        have hlt : k < n := Finset.mem_range.mp hk
        have a3 := (Finset.mem_filter.mp hik).2; omega
  rw [← Finset.sum_union hd12, ← Finset.sum_union hd12_3, ← Finset.sum_union hd123_4]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_union, S₁, S₂, S₃, S₄, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_range]
  constructor
  · intro hi
    have hle := hmn_le i hi
    by_cases heq0 : mx i = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hi, heq0⟩))
    · by_cases hle_top : mx i ≤ n
      · exact Or.inl (Or.inr ⟨n - mx i, by omega, hi, by omega⟩)
      · by_cases hmn_top : mn i ≤ n
        · exact Or.inr ⟨hi, hmn_top, by omega⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hi, by omega⟩))
  · rintro (((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨_, _, hi, _⟩) | ⟨hi, _⟩) <;> exact hi

private lemma freeHoleSingle_eq_twoShell_on_pair_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del (k + 1)) → ℝ)
    (x : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ) (e_f : Link4D Nf) :
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n (k + 1) →
      blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y +
            embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf
            (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y) e_f) ∧
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n k →
      blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y +
            embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf
            (freeHoleShell4D_orp2b z₀ n H_del k) H_del x) e_f) := by
  have hdisj := (concentricBlockAnnulus_biUnion_disjoint z₀ 0 n).1 (Nat.succ_ne_self k)
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hnot0 : ¬ (fineBlock4D hNf e_f.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
        ¬ linkTouchesRegion hNf H_del e_f) :=
      fun hp0 ↦ Finset.disjoint_left.mp hdisj h1 (Finset.sdiff_subset hp0.1)
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      congr 3; funext r
      have hz0 : coordBlockSlice
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del x ⟨e_f, he⟩ hnot0]; rfl
      change _ + coordBlockSlice
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = _
      rw [hz0, add_zero]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]
  · have hnot1 : ¬ (fineBlock4D hNf e_f.1 ∈ freeHoleShell4D_orp2b z₀ n H_del (k + 1) ∧
        ¬ linkTouchesRegion hNf H_del e_f) :=
      fun hp1 ↦ Finset.disjoint_right.mp hdisj h0 (Finset.sdiff_subset hp1.1)
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      congr 3; funext r
      have hz1 : coordBlockSlice
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del y ⟨e_f, he⟩ hnot1]; rfl
      change coordBlockSlice
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r + _ = _
      rw [hz1, zero_add]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he]

set_option maxHeartbeats 800000 in
-- Shell-by-shell flat-layered decomposition of freeHoleStapledChartNegLogDensity on a ball
private lemma freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (z : Fin (flatDim (freeHoleShellDim4D_orp2b L hNf z₀ n H_del) n) → ℝ) :
    let Λ_p := concentricBlockBall4D z₀ n \ H_del
    let D := freeHoleShellDim4D_orp2b L hNf z₀ n H_del
    let e := freeHoleBallEquivFlatDim_orp2b L hNf z₀ n H_del
    freeHoleStapledChartNegLogDensity L hNf Λ_p H_del a β W_bg V (fun i ↦ z (e i)) =
      freeHoleExtConst_orp2b L hNf z₀ n H_del a β W_bg V +
        freeHoleInnerPot_orp2b L hNf z₀ n H_del a β W_bg V (flatHead D n z) +
        flatLayeredDensity D
          (freeHoleLayerCoupling_orp2b L hNf z₀ n H_del a β W_bg V)
          (fun _ ↦ freeHoleOuterPot_orp2b L hNf z₀ n H_del a β W_bg V) n 0 z := by
  intro Λ_p D e
  set V_bg := nonTreeBgToGroupField L W_bg
  let U_z := blockFibreGroupField L Nc Nf V_bg
    (embedFreeHoleToGlobalVec L hNf Λ_p H_del (fun i ↦ z (e i)))
  have hproj_self : flatLayerProj D n n z = flatHead D n z := by
    cases n with
    | zero => exact flatLayerProj_zero_pos_orp2b D rfl z
    | succ m => exact flatLayerProj_succ_pos_orp2b D m rfl z
  have hUz_out : ∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∉ Λ_p → U_z e_f = V_bg e_f :=
    fun e_f hout ↦
      ((embedFreeHoleToGlobalVec_laws_orp L hNf Λ_p H_del).2.2.2.2.2 V_bg _ e_f
        (fun h ↦ hout h.1)).2
  have hUz_shell : ∀ (k : ℕ) (_hk : k ≤ n) (e_f : Link4D Nf),
      fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n k →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
          (flatLayerProj D n k z)) e_f := fun k hk e_f hsh_full ↦ by
    by_cases hact : fineBlock4D hNf e_f.1 ∉ H_del ∧ ¬ linkTouchesRegion hNf H_del e_f
    · have hsh_p : fineBlock4D hNf e_f.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k :=
        Finset.mem_sdiff.mpr ⟨hsh_full, hact.1⟩
      have hout_p : fineBlock4D hNf e_f.1 ∈ freeHoleOuterShells4D_orp2b z₀ n H_del n := by
        refine Finset.mem_sdiff.mpr ⟨?_, hact.1⟩
        simp only [annulusOuterShells4D]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hsh_full⟩
      have hmem_p : fineBlock4D hNf e_f.1 ∈ Λ_p := by
        dsimp only [Λ_p]; rw [← freeHoleOuterShells4D_top_orp2b z₀ n H_del]; exact hout_p
      by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · dsimp only [U_z]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [dite_eq_left he, dite_eq_left he,
          coordBlockSlice_embedFreeHole_in_orp L hNf Λ_p H_del (fun i ↦ z (e i))
            ⟨e_f, he⟩ ⟨hmem_p, hact.2⟩,
          coordBlockSlice_embedFreeHole_in_orp L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
            (flatLayerProj D n k z) ⟨e_f, he⟩ ⟨hsh_p, hact.2⟩]
        congr 3; funext r
        rw [coordBlockSlice_freeHoleCoordPair_orp2b, coordBlockSlice_freeHoleCoordPair_orp2b]
        have hkey := freeHoleOuterPairEquiv_reads_flatLayerProj_orp2b L hNf z₀ n H_del n z k hk
          ⟨e_f, he⟩ hact.2 hsh_p hout_p r
        have hpair : e (freeHoleCoordPairEquiv_orp2b L hNf Λ_p H_del
              (⟨⟨e_f, he⟩, hmem_p, hact.2⟩, r)) =
            freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del n
              (⟨⟨e_f, he⟩, hout_p, hact.2⟩, r) := by
          dsimp [e, freeHoleBallEquivFlatDim_orp2b]
          rw [(freeHoleCoordPairEquiv_orp2b L hNf Λ_p H_del).symm_apply_apply]
          rfl
        rw [← hkey, ← hpair]
      · dsimp only [U_z]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_eq_right he, dite_eq_right he]
    · have hnot_p : ¬ (fineBlock4D hNf e_f.1 ∈ Λ_p ∧ ¬ linkTouchesRegion hNf H_del e_f) :=
        fun hp ↦ hact ⟨(Finset.mem_sdiff.mp hp.1).2, hp.2⟩
      have hnot_s : ¬ (fineBlock4D hNf e_f.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
          ¬ linkTouchesRegion hNf H_del e_f) :=
        fun hs ↦ hact ⟨(Finset.mem_sdiff.mp hs.1).2, hs.2⟩
      dsimp only [U_z]
      rw [((embedFreeHoleToGlobalVec_laws_orp L hNf Λ_p H_del).2.2.2.2.2 V_bg _ e_f hnot_p).2,
        ((embedFreeHoleToGlobalVec_laws_orp L hNf (freeHoleShell4D_orp2b z₀ n H_del k)
          H_del).2.2.2.2.2 V_bg _ e_f hnot_s).2]
  have hplaq_links : ∀ (p : Plaquette4D Nf) {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e_f : Link4D Nf,
        plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
        siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ plaquetteMaxShellDist hNf z₀ p →
        U₁ e_f = U₂ e_f) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := fun p {U₁ U₂} hU ↦ by
    have d0 : plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf p.1) ∧
        siteInfDist z₀ (fineBlock4D hNf p.1) ≤ plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d1 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d2 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    dsimp only [plaquetteHolonomy4D]
    rw [hU (p.1, p.2.1.1) d0.1 d0.2, hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) d1.1 d1.2,
      hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) d2.1 d2.2, hU (p.1, p.2.1.2) d0.1 d0.2]
  have hclink_bounds : ∀ (ℓ : Link4D Nc) (e_f : Link4D Nf),
      (fineBlock4D hNf e_f.1 = ℓ.1 ∨ fineBlock4D hNf e_f.1 = shiftSite4D ℓ.1 ℓ.2) →
      coarseLinkMinShellDist z₀ ℓ ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) ∧
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ coarseLinkMaxShellDist z₀ ℓ := by
    rintro ℓ e_f (h1 | h2) <;> [rw [h1]; rw [h2]] <;>
      (unfold coarseLinkMinShellDist coarseLinkMaxShellDist; omega)
  have hlink_b1 : ∀ {mn mx : ℕ}, n < mn →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx → U_z e_f = V_bg e_f :=
    fun {mn mx} hmn e_f hge _ ↦ hUz_out e_f fun hmem ↦ by
      have hd := (Finset.mem_filter.mp (Finset.sdiff_subset hmem)).2; omega
  have hlink_b2 : ∀ {mn mx : ℕ}, mx = 0 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del n) H_del
          (flatHead D n z)) e_f := fun {mn mx} hmx e_f _ hle ↦ by
    have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = 0 := by omega
    have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n n := by
      simp [annulusBlockShell4D, hdeq]
    rw [hUz_shell n le_rfl e_f hsh, hproj_self]
  have hlink_b3 : ∀ {k : ℕ} (hk : k < n) {mn mx : ℕ}, mx = n - k → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del
            (flatLayerProj D n (k + 1) z) +
          embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
            (flatLayerProj D n k z)) e_f := fun {k} hk {mn mx} hmx hspan e_f hge hle ↦ by
    rcases eq_or_ne (siteInfDist z₀ (fineBlock4D hNf e_f.1)) (n - k) with heq | hne
    · have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n k := by
        rw [annulusBlockShell4D, orp_ite_pos hk.le]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hUz_shell k hk.le e_f hsh,
        (freeHoleSingle_eq_twoShell_on_pair_orp2b L hNf z₀ n H_del k V_bg _ _ e_f).2 hsh]
    · have heq1 : siteInfDist z₀ (fineBlock4D hNf e_f.1) = n - (k + 1) := by omega
      have hsh1 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n (k + 1) := by
        rw [annulusBlockShell4D, orp_ite_pos (Nat.succ_le_of_lt hk)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hUz_shell (k + 1) hk e_f hsh1,
        (freeHoleSingle_eq_twoShell_on_pair_orp2b L hNf z₀ n H_del k V_bg _ _ e_f).1 hsh1]
  have hlink_b4 : ∀ {mn mx : ℕ}, mn ≤ n → n < mx → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del
          (flatLayerProj D n 0 z)) e_f := fun {mn mx} hmn hmx hspan e_f hge hle ↦ by
    rcases le_or_gt (siteInfDist z₀ (fineBlock4D hNf e_f.1)) n with hle_n | hgt_n
    · have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = n := by omega
      have hsh0 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ 0 n 0 := by
        simp [annulusBlockShell4D, hdeq]
      exact hUz_shell 0 (Nat.zero_le n) e_f hsh0
    · have hnot_p : fineBlock4D hNf e_f.1 ∉ Λ_p := fun hp ↦ by
        have hd := (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2; omega
      have hnot0 : ¬ (fineBlock4D hNf e_f.1 ∈ freeHoleShell4D_orp2b z₀ n H_del 0 ∧
          ¬ linkTouchesRegion hNf H_del e_f) := fun hs0 ↦ by
        have hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) = n := by
          simpa [annulusBlockShell4D] using (Finset.sdiff_subset hs0.1)
        omega
      rw [hUz_out e_f hnot_p,
        ((embedFreeHoleToGlobalVec_laws_orp L hNf (freeHoleShell4D_orp2b z₀ n H_del 0)
          H_del).2.2.2.2.2 V_bg _ e_f hnot0).2]
  have hp_split := finset_bucket_partition_zero_orp2b ((plaqTouchesRegion hNf H_del)ᶜ) n
    (plaquetteMinShellDist hNf z₀) (plaquetteMaxShellDist hNf z₀)
    (fun p _ ↦ (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).1)
    (fun p ↦ matrixPlaq L (plaquetteHolonomy4D U_z p))
  have hl_split := finset_bucket_partition_zero_orp2b ((regActiveCoarseLinks Nc H_del)ᶜ) n
    (coarseLinkMinShellDist z₀) (coarseLinkMaxShellDist z₀)
    (fun ℓ _ ↦ (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).1)
    (fun ℓ ↦ Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
      (carrierOnto L (V ℓ))))
  have hp1_eq : (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D V_bg p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b1 (Finset.mem_filter.mp hp).2))
  have hp2_eq : (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMaxShellDist hNf z₀ p = 0),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMaxShellDist hNf z₀ p = 0),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del n) H_del
          (flatHead D n z))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b2 (Finset.mem_filter.mp hp).2))
  have hp3_eq : ∀ k ∈ Finset.range n,
      (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n - k),
        matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n - k),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del
            (flatLayerProj D n (k + 1) z) +
          embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
            (flatLayerProj D n k z))) p) :=
    fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hp).2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hp4_eq : (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMinShellDist hNf z₀ p ≤ n ∧ n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMinShellDist hNf z₀ p ≤ n ∧ n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del
          (flatLayerProj D n 0 z))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b4 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hl1_eq : (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a V_bg ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b1 (Finset.mem_filter.mp hℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl2_eq : (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del n) H_del
            (flatHead D n z))) ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b2 (Finset.mem_filter.mp hℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl3_eq : ∀ k ∈ Finset.range n,
      (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n - k),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
          (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n - k),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del
              (flatLayerProj D n (k + 1) z) +
            embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
              (flatLayerProj D n k z))) ℓ (carrierOnto L (V ℓ))) :=
    fun k hk ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hℓ).2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl4_eq : (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMinShellDist z₀ ℓ ≤ n ∧ n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMinShellDist z₀ ℓ ≤ n ∧ n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del 0) H_del
            (flatLayerProj D n 0 z))) ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b4 (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hjac_split : haarJacobianChartSum L Nc Nf
      (embedFreeHoleToGlobalVec L hNf Λ_p H_del (fun i ↦ z (e i))) =
      freeHoleShellJacSum_orp2b L hNf z₀ n H_del n (flatHead D n z) +
        ∑ k ∈ Finset.range n,
          freeHoleShellJacSum_orp2b L hNf z₀ n H_del k (flatLayerProj D n k z) := by
    unfold haarJacobianChartSum
    rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)]
    let f_jac : NonTreeLink4D Nc Nf → ℝ := fun w ↦
      Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice
            (embedFreeHoleToGlobalVec L hNf Λ_p H_del (fun i ↦ z (e i)))
            (nonTreeIndexEquiv Nc Nf w))))))
    change (∑ w : NonTreeLink4D Nc Nf, f_jac w) = _
    have hzero_out : ∀ w : NonTreeLink4D Nc Nf,
        ¬ (fineBlock4D hNf w.1.1 ∈ Λ_p ∧ ¬ linkTouchesRegion hNf H_del w.1) →
        f_jac w = 0 := fun w hout ↦ by
      dsimp only [f_jac]
      rw [coordBlockSlice_embedFreeHole_out_orp L hNf Λ_p H_del (fun i ↦ z (e i)) w hout]
      have h0 : WithLp.toLp 2 (0 : Fin (blockFibreLieDim L) → ℝ) = 0 := by ext r; rfl
      rw [h0, map_zero, haarExpJacobian_zero,
        max_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), Real.log_one]
    have hfilt_p : (∑ w : NonTreeLink4D Nc Nf, f_jac w) =
        ∑ w ∈ Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ Λ_p ∧ ¬ linkTouchesRegion hNf H_del w.1),
          f_jac w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ_p ∧ ¬ linkTouchesRegion hNf H_del w.1
      · simp [hw]
      · simp [hw, hzero_out w hw]
    rw [hfilt_p]
    have hpw_sh : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
          fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
            ¬ linkTouchesRegion hNf H_del w.1)) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp (freeHoleShell_disjoint_orp2b z₀ n H_del hne)
          (Finset.mem_filter.mp hw₁).2.1 (Finset.mem_filter.mp hw₂).2.1
    have hbi_eq : Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ Λ_p ∧ ¬ linkTouchesRegion hNf H_del w.1) =
        (Finset.range (n + 1)).biUnion (fun k ↦ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
              ¬ linkTouchesRegion hNf H_del w.1)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Λ_p, ← freeHoleOuterShells4D_top_orp2b z₀ n H_del,
        freeHoleOuterShells4D_orp2b, freeHoleShell4D_orp2b, annulusOuterShells4D,
        Finset.mem_sdiff]
      tauto
    rw [hbi_eq, Finset.sum_biUnion hpw_sh, Finset.sum_range_succ, add_comm]
    have hshell_jac : ∀ (k : ℕ) (_hk : k ≤ n),
        (∑ w ∈ Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
              ¬ linkTouchesRegion hNf H_del w.1),
          f_jac w) =
        freeHoleShellJacSum_orp2b L hNf z₀ n H_del k (flatLayerProj D n k z) := fun k hk ↦ by
      unfold freeHoleShellJacSum_orp2b
      rw [← Equiv.sum_comp (freeHoleIndexEquiv hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del)]
      let eSub : FreeHoleNonTreeIn4D Nc Nf hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del ≃
          { w : NonTreeLink4D Nc Nf //
            w ∈ Finset.univ.filter (fun w ↦
              fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
                ¬ linkTouchesRegion hNf H_del w.1) } :=
        { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦
          fineBlock4D hNf w.1.1 ∈ freeHoleShell4D_orp2b z₀ n H_del k ∧
            ¬ linkTouchesRegion hNf H_del w.1)),
        ← Equiv.sum_comp eSub]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change f_jac u.1 = _
      dsimp only [f_jac]
      have hout_u : fineBlock4D hNf u.1.1.1 ∈ freeHoleOuterShells4D_orp2b z₀ n H_del n := by
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp u.2.1).2⟩
        simp only [annulusOuterShells4D]
        exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), (Finset.mem_sdiff.mp u.2.1).1⟩
      have hmem_u : fineBlock4D hNf u.1.1.1 ∈ Λ_p := by
        dsimp only [Λ_p]; rw [← freeHoleOuterShells4D_top_orp2b z₀ n H_del]; exact hout_u
      rw [coordBlockSlice_embedFreeHole_in_orp L hNf Λ_p H_del (fun i ↦ z (e i))
        u.1 ⟨hmem_u, u.2.2⟩]
      congr 4; congr 1; funext r
      rw [coordBlockSlice_freeHoleCoordPair_orp2b, coordBlockSlice_freeHoleCoordPair_orp2b]
      have hkey := freeHoleOuterPairEquiv_reads_flatLayerProj_orp2b L hNf z₀ n H_del n z k hk
        u.1 u.2.2 u.2.1 hout_u r
      have hpair : e (freeHoleCoordPairEquiv_orp2b L hNf Λ_p H_del
            (⟨u.1, hmem_u, u.2.2⟩, r)) =
          freeHoleOuterPairToFlatEquiv_orp2b L hNf z₀ n H_del n
            (⟨u.1, hout_u, u.2.2⟩, r) := by
        dsimp [e, freeHoleBallEquivFlatDim_orp2b]
        rw [(freeHoleCoordPairEquiv_orp2b L hNf Λ_p H_del).symm_apply_apply]
        rfl
      rw [← hkey, ← hpair]
    rw [hshell_jac n le_rfl, hproj_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ hshell_jac k (Finset.mem_range.mp hk).le
  unfold freeHoleStapledChartNegLogDensity
  change -(β * ∑ p ∈ (plaqTouchesRegion hNf H_del)ᶜ, matrixPlaq L (plaquetteHolonomy4D U_z p)) -
    (∑ ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ,
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) - _ = _
  rw [hp_split, hl_split, hjac_split, hp1_eq, hp2_eq, hp4_eq, hl1_eq, hl2_eq, hl4_eq,
    Finset.sum_congr rfl hp3_eq, Finset.sum_congr rfl hl3_eq,
    flatLayeredDensity_eq_sum_layers_orp2b]
  dsimp only [freeHoleExtConst_orp2b, freeHoleInnerPot_orp2b, freeHoleLayerCoupling_orp2b,
    freeHoleOuterPot_orp2b, V_bg]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private def embedFreeHoleShellToRegShell_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ)
    (v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ) :
    Fin (annulusShellDim4D L hNf z₀ 0 n k) → ℝ := fun idx ↦
  let p := (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k)).symm idx
  if hnt : ¬ linkTouchesRegion hNf H_del p.1.1.1 then
    have hH : fineBlock4D hNf p.1.1.1.1 ∉ H_del := fun h ↦ hnt (Or.inl h)
    v (freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
      (⟨p.1.1, Finset.mem_sdiff.mpr ⟨p.1.2, hH⟩, hnt⟩, p.2))
  else 0

private lemma embedFreeHoleShellToRegShell_apply_pair_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ)
    (v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 n k))
    (r : Fin (blockFibreLieDim L)) :
    embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v
      (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k) (u, r)) =
      if hnt : ¬ linkTouchesRegion hNf H_del u.1.1 then
        v (freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del
          (⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, fun h ↦ hnt (Or.inl h)⟩, hnt⟩, r))
      else 0 := by
  have hp : (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k)).symm
      (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k) (u, r)) = (u, r) :=
    (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k)).symm_apply_apply (u, r)
  unfold embedFreeHoleShellToRegShell_orp2b
  simp only [hp]

private lemma embedFreeHoleShellToRegShell_laws_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc)) (k : ℕ) :
    (∀ v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ,
      embedRegChartVec L hNf (annulusBlockShell4D z₀ 0 n k)
        (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v) =
      embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del v) ∧
    (∀ {r_sf : ℝ}, 0 ≤ r_sf →
      ∀ v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ,
        (∀ j, v j ∈ Set.Icc (-r_sf) r_sf) →
        ∀ i, embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v i ∈ Set.Icc (-r_sf) r_sf) ∧
    (∀ v₁ v₂ : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ,
      (∑ i, (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₁ i -
        embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₂ i) ^ 2) =
      ∑ j, (v₁ j - v₂ j) ^ 2) := by
  let m := blockFibreLieDim L
  let S_k := annulusBlockShell4D z₀ 0 n k
  let S_p := freeHoleShell4D_orp2b z₀ n H_del k
  refine ⟨fun v ↦ ?_, fun {r_sf} hrsf v hv i ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · funext idx
    unfold embedRegChartVec embedFreeHoleToGlobalVec coordBlockSlice
    dsimp only
    generalize hw : (nonTreeIndexEquiv Nc Nf).symm _ = w
    set r_m : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (blockFibreLieDim_pos L)⟩
    by_cases hS : fineBlock4D hNf w.1.1 ∈ S_k
    · rw [dite_eq_left hS]
      change embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k) (⟨w, hS⟩, r_m)) = _
      rw [embedFreeHoleShellToRegShell_apply_pair_orp2b L hNf z₀ n H_del k v ⟨w, hS⟩ r_m]
      by_cases hnt : ¬ linkTouchesRegion hNf H_del w.1
      · have hH : fineBlock4D hNf w.1.1 ∉ H_del := fun h ↦ hnt (Or.inl h)
        have hp : fineBlock4D hNf w.1.1 ∈ S_p ∧ ¬ linkTouchesRegion hNf H_del w.1 :=
          ⟨Finset.mem_sdiff.mpr ⟨hS, hH⟩, hnt⟩
        rw [dite_eq_left hnt, dite_eq_left hp]; rfl
      · have hnp : ¬ (fineBlock4D hNf w.1.1 ∈ S_p ∧ ¬ linkTouchesRegion hNf H_del w.1) :=
          fun h ↦ hnt h.2
        rw [dite_eq_right hnt, dite_eq_right hnp]
    · have hnp : ¬ (fineBlock4D hNf w.1.1 ∈ S_p ∧ ¬ linkTouchesRegion hNf H_del w.1) :=
        fun h ↦ hS (Finset.sdiff_subset h.1)
      rw [dite_eq_right hS, dite_eq_right hnp]
  · unfold embedFreeHoleShellToRegShell_orp2b; dsimp only
    by_cases hnt : ¬ linkTouchesRegion hNf H_del
        ((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 n k)).symm i).1.1.1
    · rw [dite_eq_left hnt]; exact hv _
    · rw [dite_eq_right hnt]; exact ⟨by linarith, hrsf⟩
  · rw [← Equiv.sum_comp (annulusCoordPairEquiv4D L hNf S_k), Fintype.sum_prod_type]
    let eqvC := Equiv.sumCompl (fun u : NonTreeIn4D Nc Nf hNf S_k ↦
      ¬ linkTouchesRegion hNf H_del u.1.1)
    rw [← Equiv.sum_comp eqvC, Fintype.sum_sum_type]
    have h2 : (∑ u' : { u : NonTreeIn4D Nc Nf hNf S_k //
          ¬ ¬ linkTouchesRegion hNf H_del u.1.1 },
        ∑ r : Fin m,
          (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₁
              (annulusCoordPairEquiv4D L hNf S_k (eqvC (Sum.inr u'), r)) -
            embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₂
              (annulusCoordPairEquiv4D L hNf S_k (eqvC (Sum.inr u'), r))) ^ 2) = 0 :=
      Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        dsimp only [eqvC, Equiv.sumCompl_apply_inr, S_k]
        rw [embedFreeHoleShellToRegShell_apply_pair_orp2b L hNf z₀ n H_del k v₁ u'.1 r,
          embedFreeHoleShellToRegShell_apply_pair_orp2b L hNf z₀ n H_del k v₂ u'.1 r,
          dite_eq_right u'.2, dite_eq_right u'.2]
        norm_num
    rw [h2, add_zero]
    let eIn : FreeHoleNonTreeIn4D Nc Nf hNf S_p H_del ≃
        { u : NonTreeIn4D Nc Nf hNf S_k // ¬ linkTouchesRegion hNf H_del u.1.1 } :=
      { toFun := fun u ↦ ⟨⟨u.1, (Finset.mem_sdiff.mp u.2.1).1⟩, u.2.2⟩
        invFun := fun u ↦ ⟨u.1.1, Finset.mem_sdiff.mpr ⟨u.1.2, fun h ↦ u.2 (Or.inl h)⟩, u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eIn]
    have hmatch : (∑ u : FreeHoleNonTreeIn4D Nc Nf hNf S_p H_del, ∑ r : Fin m,
          (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₁
              (annulusCoordPairEquiv4D L hNf S_k (eqvC (Sum.inl (eIn u)), r)) -
            embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k v₂
              (annulusCoordPairEquiv4D L hNf S_k (eqvC (Sum.inl (eIn u)), r))) ^ 2) =
        ∑ p : FreeHoleNonTreeIn4D Nc Nf hNf S_p H_del × Fin m,
          (v₁ (freeHoleCoordPairEquiv_orp2b L hNf S_p H_del p) -
            v₂ (freeHoleCoordPairEquiv_orp2b L hNf S_p H_del p)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      have heq_u : (eqvC (Sum.inl (eIn u))) = ⟨u.1, (Finset.mem_sdiff.mp u.2.1).1⟩ := rfl
      rw [heq_u]
      dsimp only [S_k]
      rw [embedFreeHoleShellToRegShell_apply_pair_orp2b L hNf z₀ n H_del k v₁ _ r,
        embedFreeHoleShellToRegShell_apply_pair_orp2b L hNf z₀ n H_del k v₂ _ r,
        dite_eq_left u.2.2, dite_eq_left u.2.2]
    rw [hmatch]
    exact (freeHoleCoordPairEquiv_orp2b L hNf S_p H_del).sum_comp (fun j ↦ (v₁ j - v₂ j) ^ 2)

private lemma plaquette_mixedDiff_matrixPlaq_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (U₀₀ U₁₀ U₀₁ U₁₁ : Link4D Nf → carrierRange L)
    (δy δx : Link4D Nf → ℝ) (p : Plaquette4D Nf)
    (hy : ∀ r : Fin 4,
      frobNorm ((U₁₀ (plaqBoundaryLink_orp2b p r)).1.1 -
        (U₀₀ (plaqBoundaryLink_orp2b p r)).1.1) ≤ δy (plaqBoundaryLink_orp2b p r) ∧
      frobNorm ((U₁₁ (plaqBoundaryLink_orp2b p r)).1.1 -
        (U₀₁ (plaqBoundaryLink_orp2b p r)).1.1) ≤ δy (plaqBoundaryLink_orp2b p r))
    (hx : ∀ r : Fin 4,
      frobNorm ((U₀₁ (plaqBoundaryLink_orp2b p r)).1.1 -
        (U₀₀ (plaqBoundaryLink_orp2b p r)).1.1) ≤ δx (plaqBoundaryLink_orp2b p r) ∧
      frobNorm ((U₁₁ (plaqBoundaryLink_orp2b p r)).1.1 -
        (U₁₀ (plaqBoundaryLink_orp2b p r)).1.1) ≤ δx (plaqBoundaryLink_orp2b p r))
    (hmix : ∀ r : Fin 4,
      frobNorm (((U₁₁ (plaqBoundaryLink_orp2b p r)).1.1 -
          (U₀₁ (plaqBoundaryLink_orp2b p r)).1.1) -
        ((U₁₀ (plaqBoundaryLink_orp2b p r)).1.1 -
          (U₀₀ (plaqBoundaryLink_orp2b p r)).1.1)) ≤
        δy (plaqBoundaryLink_orp2b p r) * δx (plaqBoundaryLink_orp2b p r)) :
    |((matrixPlaq L (plaquetteHolonomy4D U₁₀ p) -
        matrixPlaq L (plaquetteHolonomy4D U₀₀ p)) -
      (matrixPlaq L (plaquetteHolonomy4D U₁₁ p) -
        matrixPlaq L (plaquetteHolonomy4D U₀₁ p)))| ≤
    Real.sqrt (L.repDim : ℝ) *
      ((∑ r : Fin 4, δy (plaqBoundaryLink_orp2b p r)) *
        (∑ r : Fin 4, δx (plaqBoundaryLink_orp2b p r))) := by
  let u_of := fun (U₀ : Link4D Nf → carrierRange L) (r : Fin 4) ↦
    match r with
    | 0 => (U₀ (plaqBoundaryLink_orp2b p 0)).1
    | 1 => (U₀ (plaqBoundaryLink_orp2b p 1)).1
    | 2 => ((U₀ (plaqBoundaryLink_orp2b p 2)).1)⁻¹
    | 3 => ((U₀ (plaqBoundaryLink_orp2b p 3)).1)⁻¹
  have hinv_frob : ∀ u₁ u₂ : Matrix.unitaryGroup (Fin L.repDim) ℂ,
      frobNorm ((u₁⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₂⁻¹).1) =
        frobNorm (u₁.1 - u₂.1) := fun u₁ u₂ ↦ by
    change frobNorm (u₁.1ᴴ - u₂.1ᴴ) = _
    rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
  have hinv_mix : ∀ u₁₁ u₀₁ u₁₀ u₀₀ : Matrix.unitaryGroup (Fin L.repDim) ℂ,
      frobNorm (((u₁₁⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ).1 - (u₀₁⁻¹).1) -
        ((u₁₀⁻¹).1 - (u₀₀⁻¹).1)) =
      frobNorm ((u₁₁.1 - u₀₁.1) - (u₁₀.1 - u₀₀.1)) := fun u₁₁ u₀₁ u₁₀ u₀₀ ↦ by
    change frobNorm ((u₁₁.1ᴴ - u₀₁.1ᴴ) - (u₁₀.1ᴴ - u₀₀.1ᴴ)) = _
    simp only [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
  have hu_step := frobNorm_mixedDiff_unitary_prod4_le
    (u_of U₀₀) (u_of U₁₀) (u_of U₀₁) (u_of U₁₁)
    (fun r ↦ δy (plaqBoundaryLink_orp2b p r)) (fun r ↦ δx (plaqBoundaryLink_orp2b p r))
    (fun r ↦ by
      have hs := hy r
      fin_cases r <;> dsimp only [u_of] <;>
        first | exact hs | (rw [hinv_frob, hinv_frob]; exact hs))
    (fun r ↦ by
      have hs := hx r
      fin_cases r <;> dsimp only [u_of] <;>
        first | exact hs | (rw [hinv_frob, hinv_frob]; exact hs))
    (fun r ↦ by
      have hs := hmix r
      fin_cases r <;> dsimp only [u_of] <;> first | exact hs | (rw [hinv_mix]; exact hs))
  have htr_lin : ((matrixPlaq L (plaquetteHolonomy4D U₁₀ p) -
        matrixPlaq L (plaquetteHolonomy4D U₀₀ p)) -
      (matrixPlaq L (plaquetteHolonomy4D U₁₁ p) -
        matrixPlaq L (plaquetteHolonomy4D U₀₁ p))) =
      -(Matrix.trace ((((plaquetteHolonomy4D U₁₁ p).1.1 -
          (plaquetteHolonomy4D U₀₁ p).1.1) -
        ((plaquetteHolonomy4D U₁₀ p).1.1 -
          (plaquetteHolonomy4D U₀₀ p).1.1)) *
          (1 : Matrix.unitaryGroup (Fin L.repDim) ℂ).1)).re := by
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    dsimp only; rw [Submonoid.coe_one, Matrix.mul_one]
    simp only [Matrix.trace_sub, Complex.sub_re]; ring
  rw [htr_lin, abs_neg]
  exact (abs_re_trace_mul_unitary_le_orp2 _ 1).trans
    (mul_le_mul_of_nonneg_left hu_step (Real.sqrt_nonneg _))

set_option maxHeartbeats 2400000 in
-- Clean-collar cross-Lipschitz bound on freeHoleLayerCoupling around canonicalCoarseBg
private lemma freeHoleLayerCoupling_canonicalBg_crossLip_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    {a β r_sf : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hcollar_cap : 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ cleanCollarPathRadius L)
    (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
    (hW_canon : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ concentricBlockBall4D z₀ n →
      ¬ linkTouchesRegion hNf H_del w.1 → W_bg w = canonicalCoarseBg hNf Vc w)
    {k : ℕ} (hk : k < n)
    (y y' : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (freeHoleShellDim4D_orp2b L hNf z₀ n H_del k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    let A := freeHoleLayerCoupling_orp2b L hNf z₀ n H_del a β W_bg Vc k
    |(A y' x - A y x) - (A y' x' - A y x')| ≤
      annulusCleanCrossConst L a β *
        Real.sqrt (∑ j, (y' j - y j) ^ 2) *
        Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  intro A
  by_cases hDy : freeHoleShellDim4D_orp2b L hNf z₀ n H_del (k + 1) = 0
  · have hy_eq : y' = y := funext fun j ↦ Fin.elim0 (hDy ▸ j)
    rw [hy_eq, sub_self, sub_self, sub_self, abs_zero]
    have hc := (cleanStapledKerCrossConst_pos L).le
    unfold annulusCleanCrossConst; positivity
  · by_cases hDx : freeHoleShellDim4D_orp2b L hNf z₀ n H_del k = 0
    · have hx_eq : x' = x := funext fun i ↦ Fin.elim0 (hDx ▸ i)
      rw [hx_eq, sub_self, abs_zero]
      have hc := (cleanStapledKerCrossConst_pos L).le
      unfold annulusCleanCrossConst; positivity
    · have hrsf_nn : 0 ≤ r_sf := by
        have b := hy ⟨0, Nat.pos_of_ne_zero hDy⟩; linarith [b.1, b.2]
      have hc_rad : cleanCollarPathRadius L ≤ 1 / 128 := by
        let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
          (Classical.choose (exists_ball_subset_exp_lieTangent
            (carrierRange L) (isClosed_carrierRange L)) / 2)
        have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
        have hrb_1024 : cleanCollarChartRadius L ≤ 1 / 1024 := by
          unfold cleanCollarChartRadius
          have hm_nn : (0 : ℝ) ≤ (blockFibreLieDim L : ℝ) := Nat.cast_nonneg _
          rw [div_le_iff₀ (by linarith)]
          have hmin : min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L)) (1 / 512) ≤
              1 / 512 := min_le_right _ _
          linarith
        have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent
          (carrierRange L) (isClosed_carrierRange L))).1
        have hgp : 0 < g_rad := lt_min (div_pos (cleanCollarChartRadius_pos L) zero_lt_two)
          (by positivity)
        have hgp_le : g_rad ≤ 1 / 2048 := (min_le_left _ _).trans (by linarith)
        have hd1 : (1 : ℝ) ≤ Real.sqrt (L.repDim : ℝ) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (L.repDim : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) L.hrepDim))
        rw [hdef, div_le_iff₀ (by positivity)]
        have hsq : g_rad ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hgp.le hgp_le 2
        nlinarith
      have hr_sf16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := by linarith
      have hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 :=
        hr_sf16.trans (by norm_num)
      -- Embed shell vectors into full unpunctured shells (setting H_del-touching links to 0)
      let Y := embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del (k + 1) y
      let Y' := embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del (k + 1) y'
      let X := embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k x
      let X' := embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k x'
      obtain ⟨hY_emb, hY_box_fn, hY_sq⟩ :=
        embedFreeHoleShellToRegShell_laws_orp2b L hNf z₀ n H_del (k + 1)
      obtain ⟨hX_emb, hX_box_fn, hX_sq⟩ :=
        embedFreeHoleShellToRegShell_laws_orp2b L hNf z₀ n H_del k
      have hY_box := hY_box_fn hrsf_nn y hy
      have hY'_box := hY_box_fn hrsf_nn y' hy'
      have hX_box := hX_box_fn hrsf_nn x hx
      have hX'_box := hX_box_fn hrsf_nn x' hx'
      set V_bg := nonTreeBgToGroupField L W_bg
      let S_k1 := annulusBlockShell4D z₀ 0 n (k + 1)
      let S_k0 := annulusBlockShell4D z₀ 0 n k
      let U_fn := fun (yv : Fin (annulusShellDim4D L hNf z₀ 0 n (k + 1)) → ℝ)
          (xv : Fin (annulusShellDim4D L hNf z₀ 0 n k) → ℝ) ↦
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf S_k1 yv + embedRegChartVec L hNf S_k0 xv)
      -- 1. Plaquette mixed-difference bound over P_surv ⊆ P_filt
      set P_surv := ((plaqTouchesRegion hNf H_del)ᶜ).filter
        (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n - k)
      let δy : Link4D Nf → ℝ := fun e ↦
        if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
          if hs : fineBlock4D hNf e.1 ∈ S_k1 then
            (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice Y'
                (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs⟩)) -
              WithLp.toLp 2 (coordBlockSlice Y
                (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs⟩))‖
          else 0
        else 0
      let δx : Link4D Nf → ℝ := fun e ↦
        if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
          if hs : fineBlock4D hNf e.1 ∈ S_k0 then
            (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice X'
                (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs⟩)) -
              WithLp.toLp 2 (coordBlockSlice X
                (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs⟩))‖
          else 0
        else 0
      have hδy_nn : ∀ e, 0 ≤ δy e := fun e ↦ by dsimp only [δy]; split_ifs <;> positivity
      have hδx_nn : ∀ e, 0 ≤ δx e := fun e ↦ by dsimp only [δx]; split_ifs <;> positivity
      have hslice_tenth : ∀ {Λ_s : Finset (Site4D Nc)}
          {v : Fin (regBlockFibreDim L hNf Λ_s) → ℝ}
          (hv : ∀ j, v j ∈ Set.Icc (-r_sf) r_sf)
          (idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ_s))),
          ‖WithLp.toLp 2 (coordBlockSlice v idx)‖ ≤ 1 / 10 := fun {Λ_s} {v} hv idx ↦ by
        have hsq : ‖WithLp.toLp 2 (coordBlockSlice v idx)‖ ^ 2 ≤
            (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans ?_
          · have hr := hv ((annulusCoordPairEquiv4D L hNf Λ_s)
              ((regNonTreeIndexEquiv hNf Λ_s).symm idx, r))
            have heq : coordBlockSlice v idx r =
                v ((annulusCoordPairEquiv4D L hNf Λ_s)
                  ((regNonTreeIndexEquiv hNf Λ_s).symm idx, r)) := by
              conv_lhs => rw [← (regNonTreeIndexEquiv hNf Λ_s).apply_symm_apply idx]
              exact coordBlockSlice_annulusCoordPairEquiv_orp2b L hNf Λ_s v _ r
            change (coordBlockSlice v idx r) ^ 2 ≤ r_sf ^ 2
            rw [heq]; exact sq_le_sq' hr.1 hr.2
          · simp [Finset.sum_const, nsmul_eq_mul]
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans hr_sf10
      have hdisj_k : Disjoint S_k1 S_k0 :=
        (concentricBlockAnnulus_biUnion_disjoint z₀ 0 n).1 (Nat.succ_ne_self k)
      have htwo_eq : ∀ (yv : Fin (annulusShellDim4D L hNf z₀ 0 n (k + 1)) → ℝ)
          (xv : Fin (annulusShellDim4D L hNf z₀ 0 n k) → ℝ) (e : Link4D Nf),
          (fineBlock4D hNf e.1 ∈ S_k1 →
            U_fn yv xv e = blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf S_k1 yv) e) ∧
          (fineBlock4D hNf e.1 ∈ S_k0 →
            U_fn yv xv e = blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf S_k0 xv) e) :=
        fun yv xv e ↦ by
          refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
          · have hn0 : fineBlock4D hNf e.1 ∉ S_k0 := Finset.disjoint_left.mp hdisj_k h1
            by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
            · dsimp only [U_fn]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
              rw [dite_eq_left he, dite_eq_left he]; congr 3; funext r
              change _ + coordBlockSlice (embedRegChartVec L hNf S_k0 xv)
                (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r = _
              rw [coordBlockSlice_embedRegChartVec_out L hNf S_k0 xv ⟨e, he⟩ hn0]; simp; rfl
            · dsimp only [U_fn]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
              rw [dite_eq_right he, dite_eq_right he]
          · have hn1 : fineBlock4D hNf e.1 ∉ S_k1 := Finset.disjoint_right.mp hdisj_k h0
            by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
            · dsimp only [U_fn]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
              rw [dite_eq_left he, dite_eq_left he]; congr 3; funext r
              change coordBlockSlice (embedRegChartVec L hNf S_k1 yv)
                (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) r + _ = _
              rw [coordBlockSlice_embedRegChartVec_out L hNf S_k1 yv ⟨e, he⟩ hn1]; simp; rfl
            · dsimp only [U_fn]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
              rw [dite_eq_right he, dite_eq_right he]
      have hlink_step : ∀ (e : Link4D Nf),
          fineBlock4D hNf e.1 ∈ S_k1 ∨ fineBlock4D hNf e.1 ∈ S_k0 →
          (∀ x₀, frobNorm ((U_fn Y' x₀ e).1.1 - (U_fn Y x₀ e).1.1) ≤ δy e) ∧
          (∀ y₀, frobNorm ((U_fn y₀ X' e).1.1 - (U_fn y₀ X e).1.1) ≤ δx e) ∧
          frobNorm (((U_fn Y' X' e).1.1 - (U_fn Y X' e).1.1) -
            ((U_fn Y' X e).1.1 - (U_fn Y X e).1.1)) ≤ δy e * δx e := fun e hmem ↦ by
        have hmul_bg : ∀ g₁ g₂ : carrierRange L,
            frobNorm ((V_bg e * g₁).1.1 - (V_bg e * g₂).1.1) = frobNorm (g₁.1.1 - g₂.1.1) :=
          fun g₁ g₂ ↦ by
            have hm : (V_bg e * g₁).1.1 - (V_bg e * g₂).1.1 = (V_bg e).1.1 * (g₁.1.1 - g₂.1.1) := by
              change (V_bg e).1.1 * g₁.1.1 - (V_bg e).1.1 * g₂.1.1 = _; rw [← Matrix.mul_sub]
            rw [hm, frobNorm_unitary_mul_left]
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rcases hmem with hs1 | hs0
          · have heq_s : ∀ yv xv, U_fn yv xv e =
                V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
                  (WithLp.toLp 2 (coordBlockSlice yv
                    (regNonTreeIndexEquiv hNf S_k1 ⟨⟨e, he⟩, hs1⟩))) := fun yv xv ↦ by
              rw [(htwo_eq yv xv e).1 hs1]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
              rw [dite_eq_left he,
                coordBlockSlice_embedRegChartVec_in L hNf S_k1 yv ⟨e, he⟩ hs1]
            refine ⟨fun x₀ ↦ ?_, fun y₀ ↦ ?_, ?_⟩
            · rw [heq_s Y' x₀, heq_s Y x₀, hmul_bg]
              dsimp only [δy]; rw [dite_eq_left he, dite_eq_left hs1]
              exact (expEucl_biLipschitz_tenth _ _ (hslice_tenth hY'_box _)
                (hslice_tenth hY_box _)).2
            · rw [heq_s y₀ X', heq_s y₀ X, sub_self, frobNorm_zero]; exact hδx_nn e
            · simp only [heq_s, sub_self, frobNorm_zero]; exact mul_nonneg (hδy_nn e) (hδx_nn e)
          · have heq_s : ∀ yv xv, U_fn yv xv e =
                V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
                  (WithLp.toLp 2 (coordBlockSlice xv
                    (regNonTreeIndexEquiv hNf S_k0 ⟨⟨e, he⟩, hs0⟩))) := fun yv xv ↦ by
              rw [(htwo_eq yv xv e).2 hs0]
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
              rw [dite_eq_left he,
                coordBlockSlice_embedRegChartVec_in L hNf S_k0 xv ⟨e, he⟩ hs0]
            refine ⟨fun x₀ ↦ ?_, fun y₀ ↦ ?_, ?_⟩
            · rw [heq_s Y' x₀, heq_s Y x₀, sub_self, frobNorm_zero]; exact hδy_nn e
            · rw [heq_s y₀ X', heq_s y₀ X, hmul_bg]
              dsimp only [δx]; rw [dite_eq_left he, dite_eq_left hs0]
              exact (expEucl_biLipschitz_tenth _ _ (hslice_tenth hX'_box _)
                (hslice_tenth hX_box _)).2
            · simp only [heq_s, sub_self, frobNorm_zero]; exact mul_nonneg (hδy_nn e) (hδx_nn e)
        · have heq_t : ∀ yv xv, U_fn yv xv e = V_bg e := fun yv xv ↦ by
            dsimp only [U_fn]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
            rw [dite_eq_right he, expEucl_zero, mul_one]
          refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩ <;>
            simp only [heq_t, sub_self, frobNorm_zero, hδy_nn, hδx_nn, mul_nonneg]
      have hplaq_pt : ∀ p ∈ P_surv,
          |((matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X) p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn Y X) p)) -
            (matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X') p) -
              matrixPlaq L (plaquetteHolonomy4D (U_fn Y X') p)))| ≤
          Real.sqrt (L.repDim : ℝ) *
            ((∑ r : Fin 4, δy (plaqBoundaryLink_orp2b p r)) *
              (∑ r : Fin 4, δx (plaqBoundaryLink_orp2b p r))) := fun p hp ↦ by
        have hmx_p : plaquetteMaxShellDist hNf z₀ p = n - k := (Finset.mem_filter.mp hp).2
        have hspan_p := plaquetteMaxShellDist_le_min_add_one hNf z₀ p
        have hmem_r : ∀ r : Fin 4,
            fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1 ∈ S_k1 ∨
            fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1 ∈ S_k0 := fun r ↦ by
          have hbd : plaquetteMinShellDist hNf z₀ p ≤
                siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1) ∧
              siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1) ≤
                plaquetteMaxShellDist hNf z₀ p := by
            fin_cases r <;>
              (dsimp only [plaqBoundaryLink_orp2b]
               unfold plaquetteMinShellDist plaquetteMaxShellDist
               omega)
          rcases eq_or_ne (siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1))
              (n - k) with heq | hne
          · right
            rw [show S_k0 = annulusBlockShell4D z₀ 0 n k from rfl, annulusBlockShell4D,
              orp_ite_pos hk.le]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · left
            have heq1 : siteInfDist z₀ (fineBlock4D hNf (plaqBoundaryLink_orp2b p r).1) =
                n - (k + 1) := by omega
            rw [show S_k1 = annulusBlockShell4D z₀ 0 n (k + 1) from rfl, annulusBlockShell4D,
              orp_ite_pos (Nat.succ_le_of_lt hk)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact plaquette_mixedDiff_matrixPlaq_le_orp2b L
          (U_fn Y X) (U_fn Y' X) (U_fn Y X') (U_fn Y' X') δy δx p
          (fun r ↦ ⟨(hlink_step _ (hmem_r r)).1 X, (hlink_step _ (hmem_r r)).1 X'⟩)
          (fun r ↦ ⟨(hlink_step _ (hmem_r r)).2.1 Y, (hlink_step _ (hmem_r r)).2.1 Y'⟩)
          (fun r ↦ (hlink_step _ (hmem_r r)).2.2)
      have hsum_δ_sq : ∀ {Λ_s : Finset (Site4D Nc)}
          (v₁ v₂ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ),
          (∑ e : Link4D Nf,
            (if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
              if hs : fineBlock4D hNf e.1 ∈ Λ_s then
                (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨e, he⟩, hs⟩)) -
                  WithLp.toLp 2 (coordBlockSlice v₂
                    (regNonTreeIndexEquiv hNf Λ_s ⟨⟨e, he⟩, hs⟩))‖
              else 0
            else 0) ^ 2) =
          (9 / 4 : ℝ) * ∑ j : Fin (regBlockFibreDim L hNf Λ_s), (v₁ j - v₂ j) ^ 2 :=
        fun {Λ_s} v₁ v₂ ↦ by
          let eqvT := Equiv.sumCompl (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
          rw [← Equiv.sum_comp eqvT, Fintype.sum_sum_type]
          have htree0 : (∑ t : { e : Link4D Nf // ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) },
              (if he : (eqvT (Sum.inr t)) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
                if hs : fineBlock4D hNf (eqvT (Sum.inr t)).1 ∈ Λ_s then
                  (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inr t), he⟩, hs⟩)) -
                    WithLp.toLp 2 (coordBlockSlice v₂
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inr t), he⟩, hs⟩))‖
                else 0
              else 0) ^ 2) = 0 := Finset.sum_eq_zero fun t _ ↦ by
            change (if he : t.1 ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then _ else (0 : ℝ)) ^ 2 = 0
            rw [dite_eq_right t.2]; norm_num
          rw [htree0, add_zero]
          have hnt : (∑ w : NonTreeLink4D Nc Nf,
              (if he : (eqvT (Sum.inl w)) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
                if hs : fineBlock4D hNf (eqvT (Sum.inl w)).1 ∈ Λ_s then
                  (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inl w), he⟩, hs⟩)) -
                    WithLp.toLp 2 (coordBlockSlice v₂
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨eqvT (Sum.inl w), he⟩, hs⟩))‖
                else 0
              else 0) ^ 2) =
              ∑ w : NonTreeLink4D Nc Nf,
                (if hs : fineBlock4D hNf w.1.1 ∈ Λ_s then
                  (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                    (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨w, hs⟩) r -
                      coordBlockSlice v₂ (regNonTreeIndexEquiv hNf Λ_s ⟨w, hs⟩) r) ^ 2
                else 0) := Finset.sum_congr rfl fun w _ ↦ by
            change (if he : w.1 ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
                if hs : fineBlock4D hNf w.1.1 ∈ Λ_s then
                  (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v₁
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨w.1, he⟩, hs⟩)) -
                    WithLp.toLp 2 (coordBlockSlice v₂
                      (regNonTreeIndexEquiv hNf Λ_s ⟨⟨w.1, he⟩, hs⟩))‖
                else (0 : ℝ)
              else (0 : ℝ)) ^ 2 = _
            rw [dite_eq_left w.2]
            by_cases hs : fineBlock4D hNf w.1.1 ∈ Λ_s
            · rw [dite_eq_left hs, dite_eq_left hs, mul_pow, EuclideanSpace.real_norm_sq_eq]
              simp only [WithLp.ofLp_sub, Pi.sub_apply, Subtype.eta]
              ring
            · rw [dite_eq_right hs, dite_eq_right hs]; norm_num
          rw [hnt]
          let eqvS := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_s)
          rw [← Equiv.sum_comp eqvS, Fintype.sum_sum_type]
          have hout0 : (∑ v : NonTreeOut4D Nc Nf hNf Λ_s,
              (if hs : fineBlock4D hNf (eqvS (Sum.inr v)).1.1 ∈ Λ_s then
                (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                  (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inr v), hs⟩) r -
                    coordBlockSlice v₂
                      (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inr v), hs⟩) r) ^ 2
              else 0)) = 0 := Finset.sum_eq_zero fun v _ ↦ dite_eq_right v.2
          rw [hout0, add_zero]
          have hin_eq : (∑ u : NonTreeIn4D Nc Nf hNf Λ_s,
              (if hs : fineBlock4D hNf (eqvS (Sum.inl u)).1.1 ∈ Λ_s then
                (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                  (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inl u), hs⟩) r -
                    coordBlockSlice v₂
                      (regNonTreeIndexEquiv hNf Λ_s ⟨eqvS (Sum.inl u), hs⟩) r) ^ 2
              else 0)) =
              (9 / 4 : ℝ) * ∑ u : NonTreeIn4D Nc Nf hNf Λ_s, ∑ r : Fin (blockFibreLieDim L),
                (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                  v₂ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            change (if hs : fineBlock4D hNf u.1.1.1 ∈ Λ_s then
                (9 / 4 : ℝ) * ∑ r : Fin (blockFibreLieDim L),
                  (coordBlockSlice v₁ (regNonTreeIndexEquiv hNf Λ_s ⟨u.1, hs⟩) r -
                    coordBlockSlice v₂ (regNonTreeIndexEquiv hNf Λ_s ⟨u.1, hs⟩) r) ^ 2
              else 0) = _
            rw [dite_eq_left u.2]
            rfl
          rw [hin_eq, ← Fintype.sum_prod_type (fun p ↦
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s p) -
                v₂ (annulusCoordPairEquiv4D L hNf Λ_s p)) ^ 2),
            Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_s) (fun j ↦ (v₁ j - v₂ j) ^ 2)]
      have hdeg24 : ∀ (δ : Link4D Nf → ℝ),
          (∑ p ∈ P_surv, (∑ r : Fin 4, δ (plaqBoundaryLink_orp2b p r)) ^ 2) ≤
            24 * ∑ e : Link4D Nf, (δ e) ^ 2 := fun δ ↦ by
        have h4 : ∀ p : Plaquette4D Nf,
            (∑ r : Fin 4, δ (plaqBoundaryLink_orp2b p r)) ^ 2 ≤
              4 * ∑ r : Fin 4, (δ (plaqBoundaryLink_orp2b p r)) ^ 2 := fun p ↦ by
          simp only [Fin.sum_univ_four]
          nlinarith [sq_nonneg (δ (plaqBoundaryLink_orp2b p 0) - δ (plaqBoundaryLink_orp2b p 1)),
            sq_nonneg (δ (plaqBoundaryLink_orp2b p 0) - δ (plaqBoundaryLink_orp2b p 2)),
            sq_nonneg (δ (plaqBoundaryLink_orp2b p 0) - δ (plaqBoundaryLink_orp2b p 3)),
            sq_nonneg (δ (plaqBoundaryLink_orp2b p 1) - δ (plaqBoundaryLink_orp2b p 2)),
            sq_nonneg (δ (plaqBoundaryLink_orp2b p 1) - δ (plaqBoundaryLink_orp2b p 3)),
            sq_nonneg (δ (plaqBoundaryLink_orp2b p 2) - δ (plaqBoundaryLink_orp2b p 3))]
        have hsub_all : (∑ p ∈ P_surv, (∑ r : Fin 4, δ (plaqBoundaryLink_orp2b p r)) ^ 2) ≤
            4 * ∑ p : Plaquette4D Nf, ∑ r : Fin 4, (δ (plaqBoundaryLink_orp2b p r)) ^ 2 := by
          refine (Finset.sum_le_sum fun p _ ↦ h4 p).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun p ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
            (by norm_num)
        have hfiber : (∑ p : Plaquette4D Nf, ∑ r : Fin 4, (δ (plaqBoundaryLink_orp2b p r)) ^ 2) ≤
            6 * ∑ e : Link4D Nf, (δ e) ^ 2 := by
          rw [← Fintype.sum_prod_type' (fun p r ↦ (δ (plaqBoundaryLink_orp2b p r)) ^ 2)]
          have hpart := (Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Plaquette4D Nf × Fin 4)))
            (t := (Finset.univ : Finset (Link4D Nf)))
            (g := fun pr ↦ plaqBoundaryLink_orp2b pr.1 pr.2)
            (fun _ _ ↦ Finset.mem_univ _)
            (f := fun pr ↦ (δ (plaqBoundaryLink_orp2b pr.1 pr.2)) ^ 2)).symm
          change (∑ pr : Plaquette4D Nf × Fin 4, (δ (plaqBoundaryLink_orp2b pr.1 pr.2)) ^ 2) ≤ _
          rw [hpart, Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hconst : (∑ pr ∈ Finset.univ.filter
              (fun pr : Plaquette4D Nf × Fin 4 ↦ plaqBoundaryLink_orp2b pr.1 pr.2 = e),
              (δ (plaqBoundaryLink_orp2b pr.1 pr.2)) ^ 2) =
              ((Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
                plaqBoundaryLink_orp2b pr.1 pr.2 = e)).card : ℝ) * (δ e) ^ 2 := by
            trans (∑ _pr ∈ Finset.univ.filter
                (fun pr : Plaquette4D Nf × Fin 4 ↦ plaqBoundaryLink_orp2b pr.1 pr.2 = e), (δ e) ^ 2)
            · exact Finset.sum_congr rfl fun pr hpr ↦ by rw [(Finset.mem_filter.mp hpr).2]
            · simp [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hc6 : ((Finset.univ.filter (fun pr : Plaquette4D Nf × Fin 4 ↦
              plaqBoundaryLink_orp2b pr.1 pr.2 = e)).card : ℝ) ≤ 6 := by
            exact_mod_cast card_plaquettes_containing_link_le_six_orp2b e
          exact mul_le_mul_of_nonneg_right hc6 (sq_nonneg _)
        linarith
      have hwil_part : |(-β * ∑ p ∈ P_surv,
            ((matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn Y X) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X') p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn Y X') p))))| ≤
          (54 * Real.sqrt (L.repDim : ℝ) * β) *
            Real.sqrt (∑ j, (y' j - y j) ^ 2) *
            Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hβ]
        have hs1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hplaq_pt)
        rw [← Finset.mul_sum] at hs1
        have hcs : (∑ p ∈ P_surv, (∑ r : Fin 4, δy (plaqBoundaryLink_orp2b p r)) *
              (∑ r : Fin 4, δx (plaqBoundaryLink_orp2b p r))) ≤
            Real.sqrt (∑ p ∈ P_surv, (∑ r : Fin 4, δy (plaqBoundaryLink_orp2b p r)) ^ 2) *
              Real.sqrt (∑ p ∈ P_surv, (∑ r : Fin 4, δx (plaqBoundaryLink_orp2b p r)) ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq P_surv _ _)
        have hdy_le : Real.sqrt (∑ p ∈ P_surv,
              (∑ r : Fin 4, δy (plaqBoundaryLink_orp2b p r)) ^ 2) ≤
            Real.sqrt (54 * ∑ j, (y' j - y j) ^ 2) := by
          refine Real.sqrt_le_sqrt ((hdeg24 δy).trans ?_)
          change 24 * ∑ e : Link4D Nf, (δy e) ^ 2 ≤ _
          rw [hsum_δ_sq Y' Y, hY_sq y' y]; linarith
        have hdx_le : Real.sqrt (∑ p ∈ P_surv,
              (∑ r : Fin 4, δx (plaqBoundaryLink_orp2b p r)) ^ 2) ≤
            Real.sqrt (54 * ∑ i, (x i - x' i) ^ 2) := by
          refine Real.sqrt_le_sqrt ((hdeg24 δx).trans ?_)
          change 24 * ∑ e : Link4D Nf, (δx e) ^ 2 ≤ _
          rw [hsum_δ_sq X' X, hX_sq x' x]
          have hsym : (∑ i, (x' i - x i) ^ 2) = ∑ i, (x i - x' i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsym]; linarith
        have hprod := (hcs.trans (mul_le_mul hdy_le hdx_le (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))).trans_eq (by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), mul_mul_mul_comm,
              Real.mul_self_sqrt (by norm_num)])
        have hm := mul_le_mul_of_nonneg_left
          (hs1.trans (mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _))) hβ
        linarith
      -- 2. Stapled kernel mixed-difference bound via puncturedLayerCoupling_cleanActive_crossLip_le
      -- Apply stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a directly per ℓ ∈ L_surv
      set L_surv := ((regActiveCoarseLinks Nc H_del)ᶜ).filter
        (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n - k)
      let Δy : Site4D Nc → ℝ := fun w ↦
        (3 / 2 : ℝ) * Real.sqrt
          (∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_k1 ↦
              fineBlock4D hNf u.1.1.1 = w),
            ∑ r : Fin (blockFibreLieDim L),
              (Y' (annulusCoordPairEquiv4D L hNf S_k1 (u, r)) -
                Y (annulusCoordPairEquiv4D L hNf S_k1 (u, r))) ^ 2)
      let Δx : Site4D Nc → ℝ := fun w ↦
        (3 / 2 : ℝ) * Real.sqrt
          (∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_k0 ↦
              fineBlock4D hNf u.1.1.1 = w),
            ∑ r : Fin (blockFibreLieDim L),
              (X (annulusCoordPairEquiv4D L hNf S_k0 (u, r)) -
                X' (annulusCoordPairEquiv4D L hNf S_k0 (u, r))) ^ 2)
      have hΔ_props : ∀ (Λ_s : Finset (Site4D Nc))
          {v₁ v₀ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ}
          (hv₁ : ∀ j, v₁ j ∈ Set.Icc (-r_sf) r_sf)
          (hv₀ : ∀ j, v₀ j ∈ Set.Icc (-r_sf) r_sf),
          let Δ : Site4D Nc → ℝ := fun w ↦
            (3 / 2 : ℝ) * Real.sqrt
              (∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦
                  fineBlock4D hNf u.1.1.1 = w),
                ∑ r : Fin (blockFibreLieDim L),
                  (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                    v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
          (∀ w, 0 ≤ Δ w) ∧ (∀ w, Δ w ≤ 2) ∧
          (∑ w : Site4D Nc, (Δ w) ^ 2) =
            (9 / 4 : ℝ) * ∑ j : Fin (regBlockFibreDim L hNf Λ_s), (v₁ j - v₀ j) ^ 2 ∧
          (∀ (s s' : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
            ∀ (w : Site4D Nc) (e : Link4D Nf), fineBlock4D hNf e.1 = w →
              let vs := fun τ : ℝ ↦ fun j ↦ (1 - τ) * v₀ j + τ * v₁ j
              frobNorm ((blockFibreGroupField L Nc Nf V_bg
                    (embedRegChartVec L hNf Λ_s (vs s')) e).1.1 -
                  (blockFibreGroupField L Nc Nf V_bg
                    (embedRegChartVec L hNf Λ_s (vs s)) e).1.1) ≤
                Δ w * |s' - s|) := fun Λ_s {v₁ v₀} hv₁ hv₀ ↦ by
        intro Δ
        refine ⟨fun w ↦ by dsimp only [Δ]; positivity, fun w ↦ ?_, ?_,
          fun s s' hs hs' w e hew ↦ ?_⟩
        · have hcard64 : (Finset.univ.filter
              (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).card ≤ 64 := by
            let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
              fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
            have hsub : (Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).image
                  (fun u ↦ u.1.1) ⊆ Finset.univ.image f := fun e_f hef ↦ by
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hef
              have huw : ((blockSiteEquiv hNf).symm u.1.1.1).1 = w := (Finset.mem_filter.mp hu).2
              refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm u.1.1.1).2, u.1.1.2),
                Finset.mem_univ _, Prod.ext ?_ rfl⟩
              change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm u.1.1.1).2 = u.1.1.1
              rw [← huw]; exact (blockSiteEquiv hNf).apply_symm_apply u.1.1.1
            have hinj : Set.InjOn (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ u.1.1)
                ↑(Finset.univ.filter
                  (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)) :=
              fun u₁ _ u₂ _ h ↦ Subtype.ext (Subtype.ext h)
            have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
          have hsum1 : (∑ u ∈ Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
              ∑ r : Fin (blockFibreLieDim L),
                (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                  v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤ 1 := by
            have hin : ∀ u : NonTreeIn4D Nc Nf hNf Λ_s,
                (∑ r : Fin (blockFibreLieDim L),
                  (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                    v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤
                4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := fun u ↦ by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              refine (Finset.sum_le_sum (g := fun _ ↦ 4 * r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
              · have b1 := hv₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
                have b0 := hv₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
                nlinarith [b1.1, b1.2, b0.1, b0.2, hrsf_nn]
              · simp [Finset.sum_const, nsmul_eq_mul]; ring
            have h64 : ((Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).card : ℝ) ≤
                64 := by exact_mod_cast hcard64
            have htot := (Finset.sum_le_sum fun u _ ↦ hin u).trans
              (by simp only [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right h64 (by positivity))
            have hmr := pow_le_pow_left₀ (by positivity) hr_sf16 2
            nlinarith
          dsimp only [Δ]
          have hsq1 := (Real.sqrt_le_sqrt hsum1).trans_eq Real.sqrt_one
          linarith only [hsq1]
        · have hpt : ∀ w : Site4D Nc, (Δ w) ^ 2 =
              (9 / 4 : ℝ) * ∑ u ∈ Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
                ∑ r : Fin (blockFibreLieDim L),
                  (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                    v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2 := fun w ↦ by
            dsimp only [Δ]
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              sq_nonneg _)]
            ring
          simp_rw [hpt, ← Finset.mul_sum]; congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (NonTreeIn4D Nc Nf hNf Λ_s)))
            (t := (Finset.univ : Finset (Site4D Nc)))
            (g := fun u ↦ fineBlock4D hNf u.1.1.1) (fun _ _ ↦ Finset.mem_univ _)
            (f := fun u ↦ ∑ r : Fin (blockFibreLieDim L),
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
          change (∑ w ∈ Finset.univ, _) = _; rw [hfib]
          change (∑ u : NonTreeIn4D Nc Nf hNf Λ_s, _) = _
          rw [← Fintype.sum_prod_type (fun p ↦
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s p) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s p)) ^ 2),
            Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_s) (fun j ↦ (v₁ j - v₀ j) ^ 2)]
        · intro vs
          have hvs_in : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
              ∀ j, vs τ j ∈ Set.Icc (-r_sf) r_sf := fun {τ} hτ j ↦
            ⟨by dsimp [vs]; nlinarith [(hv₀ j).1, (hv₁ j).1, hτ.1, hτ.2],
             by dsimp [vs]; nlinarith [(hv₀ j).2, (hv₁ j).2, hτ.1, hτ.2]⟩
          by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · by_cases hw_in : w ∈ Λ_s
            · have he_in : fineBlock4D hNf e.1 ∈ Λ_s := hew ▸ hw_in
              let u₀ : NonTreeIn4D Nc Nf hNf Λ_s := ⟨⟨e, he⟩, he_in⟩
              have hgf : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
                  (embedRegChartVec L hNf Λ_s (vs τ)) e =
                  V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L) (WithLp.toLp 2
                    (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀))) := fun τ ↦ by
                unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
                rw [dite_eq_left he,
                  coordBlockSlice_embedRegChartVec_in L hNf Λ_s (vs τ) ⟨e, he⟩ he_in]
              rw [hgf s', hgf s]
              have hm : ((V_bg e * expEucl _ _ (WithLp.toLp 2
                    (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
                  (V_bg e * expEucl _ _ (WithLp.toLp 2
                    (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) =
                  (V_bg e).1.1 * ((expEucl _ _ (WithLp.toLp 2
                    (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
                  (expEucl _ _ (WithLp.toLp 2
                    (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) := by
                change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _; rw [← Matrix.mul_sub]
              rw [hm, frobNorm_unitary_mul_left]
              have hbi := (expEucl_biLipschitz_tenth _ _
                (hslice_tenth (hvs_in hs') (regNonTreeIndexEquiv hNf Λ_s u₀))
                (hslice_tenth (hvs_in hs) (regNonTreeIndexEquiv hNf Λ_s u₀))).2
              refine hbi.trans ?_
              have hnorm_eq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
                    (regNonTreeIndexEquiv hNf Λ_s u₀)) -
                  WithLp.toLp 2 (coordBlockSlice (vs s)
                    (regNonTreeIndexEquiv hNf Λ_s u₀))‖ =
                  |s' - s| * Real.sqrt (∑ r : Fin (blockFibreLieDim L),
                    (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                      v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) := by
                have hsq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
                      (regNonTreeIndexEquiv hNf Λ_s u₀)) -
                    WithLp.toLp 2 (coordBlockSlice (vs s)
                      (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ^ 2 =
                    (s' - s) ^ 2 * ∑ r : Fin (blockFibreLieDim L),
                      (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                        v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2 := by
                  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  change (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀) r -
                    coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀) r) ^ 2 = _
                  rw [coordBlockSlice_annulusCoordPairEquiv_orp2b,
              coordBlockSlice_annulusCoordPairEquiv_orp2b]
                  dsimp only [vs]; ring
                rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _),
                  Real.sqrt_sq_eq_abs]
              rw [hnorm_eq]
              have hle_sum : Real.sqrt (∑ r : Fin (blockFibreLieDim L),
                    (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                      v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) ≤
                  Real.sqrt (∑ u ∈ Finset.univ.filter
                      (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
                    ∑ r : Fin (blockFibreLieDim L),
                      (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                        v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) :=
                Real.sqrt_le_sqrt (Finset.single_le_sum
                  (f := fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦
                    ∑ r : Fin (blockFibreLieDim L),
                      (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                        v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hew⟩))
              dsimp only [Δ]
              have hm2 := mul_le_mul_of_nonneg_left hle_sum
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (abs_nonneg (s' - s)))
              linarith
            · have he_out : fineBlock4D hNf e.1 ∉ Λ_s := hew ▸ hw_in
              rw [((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s') e he_out).2,
                ((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s) e he_out).2,
                sub_self, frobNorm_zero]
              dsimp only [Δ]; positivity
          · have htr : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
                (embedRegChartVec L hNf Λ_s (vs τ)) e = V_bg e := fun τ ↦ by
              unfold blockFibreGroupField blockFibreEuclField extendTreeZero
              rw [dite_eq_right he, expEucl_zero, mul_one]
            rw [htr s', htr s, sub_self, frobNorm_zero]
            dsimp only [Δ]; positivity
      obtain ⟨hΔy_nn, hΔy_2, hΔy_sum, hΔy_move⟩ := hΔ_props S_k1 hY'_box hY_box
      obtain ⟨hΔx_nn, hΔx_2, hΔx_sum, hΔx_move⟩ := hΔ_props S_k0 hX_box hX'_box
      change ∀ w, 0 ≤ Δy w at hΔy_nn
      change ∀ w, 0 ≤ Δx w at hΔx_nn
      have hker_pt : ∀ ℓ ∈ L_surv,
          |(((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X) ℓ
                (carrierOnto L (Vc ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X) ℓ
                (carrierOnto L (Vc ℓ))))) -
            ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X') ℓ
                (carrierOnto L (Vc ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X') ℓ
                (carrierOnto L (Vc ℓ))))))| ≤
          cleanStapledKerCrossConst L * a *
            (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
        fun ℓ hℓ ↦ by
          obtain ⟨hℓ_notH, hmx⟩ := Finset.mem_filter.mp hℓ
          have hnotH : ℓ.1 ∉ H_del ∧ shiftSite4D ℓ.1 ℓ.2 ∉ H_del := by
            have hc := Finset.mem_compl.mp hℓ_notH
            exact ⟨fun h1 ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h1⟩),
              fun h2 ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h2⟩)⟩
          have hspan := coarseLinkMaxShellDist_le_min_add_one z₀ ℓ
          have hends : (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
              (ℓ.1 ∈ S_k1 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
              (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k1) := by
            unfold coarseLinkMaxShellDist at hmx
            unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hspan
            by_cases h1 : siteInfDist z₀ ℓ.1 = n - k
            · by_cases h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = n - k
              · exact Or.inl ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                              by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩
              · have h2' : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = n - (k + 1) := by omega
                exact Or.inr (Or.inr ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                                      by simp [S_k1, annulusBlockShell4D, hk, h2']⟩)
            · have h1' : siteInfDist z₀ ℓ.1 = n - (k + 1) := by omega
              have h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = n - k := by omega
              exact Or.inr (Or.inl ⟨by simp [S_k1, annulusBlockShell4D, hk, h1'],
                                    by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩)
          have h1_ball : ℓ.1 ∈ concentricBlockBall4D z₀ n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold coarseLinkMaxShellDist at hmx; omega
          have h2_ball : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockBall4D z₀ n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold coarseLinkMaxShellDist at hmx; omega
          have hVbg_S0 : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              stapledPathHolonomy V_bg ℓ η σ = carrierOnto L (Vc ℓ) := fun η hη σ ↦ by
            have heq := stapledPathHolonomy_congr_ends (U₁ := V_bg)
              (U₂ := nonTreeBgToGroupField L (canonicalCoarseBg hNf Vc)) hNf ℓ (fun e_f he1 he2 ↦ by
              by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
              · have hb : fineBlock4D hNf e_f.1 ∈ concentricBlockBall4D z₀ n := by
                  rcases he1 with h | h <;> [rw [h]; rw [h]] <;> assumption
                have hnot_t : ¬ linkTouchesRegion hNf H_del e_f := by
                  rintro (ht1 | ht2)
                  · rcases he1 with h | h <;> rw [h] at ht1 <;>
                      [exact hnotH.1 ht1; exact hnotH.2 ht1]
                  · rcases he2 with h | h <;> rw [h] at ht2 <;>
                      [exact hnotH.1 ht2; exact hnotH.2 ht2]
                change nonTreeBgToGroupField L W_bg e_f = _
                unfold nonTreeBgToGroupField extendTreeOne
                rw [dite_eq_left hnt, dite_eq_left hnt]
                exact congrArg (carrierOnto L) (hW_canon ⟨e_f, hnt⟩ hb hnot_t)
              · change nonTreeBgToGroupField L W_bg e_f = _
                unfold nonTreeBgToGroupField extendTreeOne
                rw [dite_eq_right hnt, dite_eq_right hnt]) hη σ
            rw [heq]; exact (canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1
          let ys := fun s : ℝ ↦ fun j ↦ (1 - s) * Y j + s * Y' j
          let xt := fun t : ℝ ↦ fun i ↦ (1 - t) * X' i + t * X i
          have hys0 : ys 0 = Y := by funext j; dsimp [ys]; ring
          have hys1 : ys 1 = Y' := by funext j; dsimp [ys]; ring
          have hxt0 : xt 0 = X' := by funext i; dsimp [xt]; ring
          have hxt1 : xt 1 = X := by funext i; dsimp [xt]; ring
          have hcollar_st : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
                frobNorm ((stapledPathHolonomy (U_fn (ys s) (xt t)) ℓ η σ).1.1 -
                  (carrierOnto L (Vc ℓ)).1.1) ≤ cleanCollarPathRadius L :=
            fun s hs t ht η hη σ ↦ by
              rw [← hVbg_S0 η hη σ]
              have hys_box : ∀ j, ys s j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ by
                have hYj := hY_box j; have hY'j := hY'_box j
                dsimp only [ys, Y, Y']
                exact ⟨by nlinarith only [hYj.1, hY'j.1, hs.1, hs.2],
                       by nlinarith only [hYj.2, hY'j.2, hs.1, hs.2]⟩
              have hxt_box : ∀ i, xt t i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ by
                have hXi := hX_box i; have hX'i := hX'_box i
                dsimp only [xt, X, X']
                exact ⟨by nlinarith only [hXi.1, hX'i.1, ht.1, ht.2],
                       by nlinarith only [hXi.2, hX'i.2, ht.1, ht.2]⟩
              have hbond : ∀ e : Link4D Nf,
                  frobNorm ((U_fn (ys s) (xt t) e).1.1 - (V_bg e).1.1) ≤
                    (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := fun e ↦ by
                have hbox : ∀ idx, (embedRegChartVec L hNf S_k1 (ys s) +
                    embedRegChartVec L hNf S_k0 (xt t)) idx ∈ Set.Icc (-r_sf) r_sf := fun idx ↦ by
                  change embedRegChartVec L hNf S_k1 (ys s) idx +
                    embedRegChartVec L hNf S_k0 (xt t) idx ∈ Set.Icc (-r_sf) r_sf
                  unfold embedRegChartVec coordBlockSlice; dsimp only
                  generalize hw : (nonTreeIndexEquiv Nc Nf).symm _ = w
                  by_cases h1 : fineBlock4D hNf w.1.1 ∈ S_k1
                  · have h0 : fineBlock4D hNf w.1.1 ∉ S_k0 := Finset.disjoint_left.mp hdisj_k h1
                    rw [dite_eq_left h1, dite_eq_right h0, add_zero]
                    exact hys_box _
                  · rw [dite_eq_right h1, zero_add]
                    split_ifs
                    · exact hxt_box _
                    · exact ⟨by linarith only [hrsf_nn], hrsf_nn⟩
                by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
                · dsimp only [U_fn]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
                    nonTreeVecToEucl
                  rw [dite_eq_left hnt]
                  set v_s := embedRegChartVec L hNf S_k1 (ys s) + embedRegChartVec L hNf S_k0 (xt t)
                  have hm : ((V_bg e * expEucl _ _ (WithLp.toLp 2 (coordBlockSlice v_s
                        (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩)))).1.1 - (V_bg e).1.1) =
                      (V_bg e).1.1 * ((expEucl _ _ (WithLp.toLp 2 (coordBlockSlice v_s
                        (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩)))).1.1 - 1) := by
                    change (V_bg e).1.1 * _ - (V_bg e).1.1 = _; rw [Matrix.mul_sub, Matrix.mul_one]
                  rw [hm, frobNorm_unitary_mul_left]
                  have hn_le : ‖WithLp.toLp 2 (coordBlockSlice v_s
                      (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩))‖ ≤
                      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by
                    have hsq : ‖WithLp.toLp 2 (coordBlockSlice v_s
                        (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩))‖ ^ 2 ≤
                        (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
                      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
                      refine (Finset.sum_le_sum fun r _ ↦
                        sq_le_sq' (hbox _).1 (hbox _).2).trans_eq ?_
                      simp [Finset.sum_const, nsmul_eq_mul]
                    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
                  exact (expEucl_sub_one_le _ _ (hn_le.trans hr_sf10)).trans
                    (mul_le_mul_of_nonneg_left hn_le (by positivity))
                · dsimp only [U_fn]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
                  rw [dite_eq_right hnt, expEucl_zero, mul_one, sub_self, frobNorm_zero]; positivity
              have hcs : ∀ (s0 : Site4D Nf) (ν : Fin 4) (b : Bool),
                  frobNorm ((condStepHol (U_fn (ys s) (xt t)) s0 ν b).1.1 -
                    (condStepHol V_bg s0 ν b).1.1) ≤
                    (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := fun s0 ν b ↦ by
                cases b
                · simp only [condStepHol, Bool.cond_false, sub_self, frobNorm_zero]; positivity
                · exact hbond (s0, ν)
              have hfwd : ∀ s0 : Site4D Nf,
                  frobNorm ((fwdTransPath (U_fn (ys s) (xt t)) s0 η σ).1.1 -
                    (fwdTransPath V_bg s0 η σ).1.1) ≤
                    6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := fun s0 ↦ by
                unfold fwdTransPath; dsimp only
                set y1 := condStepSite s0 (σ 0) (η (σ 0))
                set y2 := condStepSite y1 (σ 1) (η (σ 1))
                set y3 := condStepSite y2 (σ 2) (η (σ 2))
                have m1 := carrier_mul_diff_frobNorm_le_orp2b L
                  (condStepHol (U_fn (ys s) (xt t)) s0 (σ 0) (η (σ 0)) *
                    condStepHol (U_fn (ys s) (xt t)) y1 (σ 1) (η (σ 1)) *
                    condStepHol (U_fn (ys s) (xt t)) y2 (σ 2) (η (σ 2)))
                  (condStepHol V_bg s0 (σ 0) (η (σ 0)) *
                    condStepHol V_bg y1 (σ 1) (η (σ 1)) *
                    condStepHol V_bg y2 (σ 2) (η (σ 2)))
                  (condStepHol (U_fn (ys s) (xt t)) y3 (σ 3) (η (σ 3)))
                  (condStepHol V_bg y3 (σ 3) (η (σ 3)))
                have m2 := carrier_mul_diff_frobNorm_le_orp2b L
                  (condStepHol (U_fn (ys s) (xt t)) s0 (σ 0) (η (σ 0)) *
                    condStepHol (U_fn (ys s) (xt t)) y1 (σ 1) (η (σ 1)))
                  (condStepHol V_bg s0 (σ 0) (η (σ 0)) *
                    condStepHol V_bg y1 (σ 1) (η (σ 1)))
                  (condStepHol (U_fn (ys s) (xt t)) y2 (σ 2) (η (σ 2)))
                  (condStepHol V_bg y2 (σ 2) (η (σ 2)))
                have m3 := carrier_mul_diff_frobNorm_le_orp2b L
                  (condStepHol (U_fn (ys s) (xt t)) s0 (σ 0) (η (σ 0)))
                  (condStepHol V_bg s0 (σ 0) (η (σ 0)))
                  (condStepHol (U_fn (ys s) (xt t)) y1 (σ 1) (η (σ 1)))
                  (condStepHol V_bg y1 (σ 1) (η (σ 1)))
                linarith [hcs s0 (σ 0) (η (σ 0)), hcs y1 (σ 1) (η (σ 1)),
                  hcs y2 (σ 2) (η (σ 2)), hcs y3 (σ 3) (η (σ 3))]
              have hlts : frobNorm ((longTwoStep (U_fn (ys s) (xt t)) (blockSite4D ℓ.1 η) ℓ.2).1.1 -
                  (longTwoStep V_bg (blockSite4D ℓ.1 η) ℓ.2).1.1) ≤
                  3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
                unfold longTwoStep
                exact (carrier_mul_diff_frobNorm_le_orp2b L
                  (U_fn (ys s) (xt t) _) (V_bg _)
                  (U_fn (ys s) (xt t) _) (V_bg _)).trans
                  (by linarith [hbond (blockSite4D ℓ.1 η, ℓ.2),
                    hbond (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)])
              unfold stapledPathHolonomy
              have p1 := carrier_mul_diff_frobNorm_le_orp2b L
                (fwdTransPath (U_fn (ys s) (xt t)) (dblSite4D ℓ.1) η σ *
                  longTwoStep (U_fn (ys s) (xt t)) (blockSite4D ℓ.1 η) ℓ.2)
                (fwdTransPath V_bg (dblSite4D ℓ.1) η σ *
                  longTwoStep V_bg (blockSite4D ℓ.1 η) ℓ.2)
                ((fwdTransPath (U_fn (ys s) (xt t))
                  (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
                ((fwdTransPath V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
              have p2 := carrier_mul_diff_frobNorm_le_orp2b L
                (fwdTransPath (U_fn (ys s) (xt t)) (dblSite4D ℓ.1) η σ)
                (fwdTransPath V_bg (dblSite4D ℓ.1) η σ)
                (longTwoStep (U_fn (ys s) (xt t)) (blockSite4D ℓ.1 η) ℓ.2)
                (longTwoStep V_bg (blockSite4D ℓ.1 η) ℓ.2)
              have hinv_f : frobNorm ((((fwdTransPath (U_fn (ys s) (xt t))
                    (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1) -
                  (((fwdTransPath V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1)) =
                  frobNorm ((fwdTransPath (U_fn (ys s) (xt t))
                    (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1 -
                    (fwdTransPath V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1) := by
                change frobNorm (_ᴴ - _ᴴ) = _
                rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose_orp2]
              rw [hinv_f] at p1
              linarith [hfwd (dblSite4D ℓ.1), hlts, hfwd (dblSite4D (shiftSite4D ℓ.1 ℓ.2)),
                hcollar_cap]
          rcases hends with ⟨h10, h20⟩ | ⟨h11, h20⟩ | ⟨h10, h21⟩
          · have hind_y : ∀ xv, stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' xv) ℓ
                (carrierOnto L (Vc ℓ)) =
              stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y xv) ℓ
                (carrierOnto L (Vc ℓ)) := fun xv ↦
              (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
                (fun e he ↦ by
                  have hs : fineBlock4D hNf e.1 ∈ S_k0 := by
                    rcases he with he1 | he2 <;> [exact he1 ▸ h10; exact he2 ▸ h20]
                  rw [(htwo_eq Y' xv e).2 hs, (htwo_eq Y xv e).2 hs]) _).2.2
            rw [hind_y X, hind_y X', sub_self, sub_self, sub_self, abs_zero]
            have hc := (cleanStapledKerCrossConst_pos L).le; positivity
          · have hfwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
              (fun s t ↦ U_fn (ys s) (xt t)) (carrierOnto L (Vc ℓ))
              (hΔy_nn ℓ.1) (hΔx_nn (shiftSite4D ℓ.1 ℓ.2))
              (hΔy_2 ℓ.1) (hΔx_2 (shiftSite4D ℓ.1 ℓ.2)) hcollar_st
              (fun s hs s' hs' t _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
                rw [(htwo_eq (ys s') (xt t) e).1 hs0, (htwo_eq (ys s) (xt t) e).1 hs0]
                exact hΔy_move s s' hs hs' ℓ.1 e he)
              (fun s _ s' _ t _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
                rw [(htwo_eq (ys s') (xt t) e).2 hs0, (htwo_eq (ys s) (xt t) e).2 hs0])
              (fun s _ t ht t' ht' e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
                rw [(htwo_eq (ys s) (xt t') e).2 hs0, (htwo_eq (ys s) (xt t) e).2 hs0]
                exact hΔx_move t t' ht ht' (shiftSite4D ℓ.1 ℓ.2) e he)
              (fun s _ t _ t' _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
                rw [(htwo_eq (ys s) (xt t') e).1 hs0, (htwo_eq (ys s) (xt t) e).1 hs0])
              (carrierOnto L (Vc ℓ))
            dsimp only at hfwd; rw [hys0, hys1, hxt0, hxt1] at hfwd
            have hextra : 0 ≤ cleanStapledKerCrossConst L * a *
                (Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
              mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
                (mul_nonneg (hΔy_nn _) (hΔx_nn _))
            linarith
          · have hbwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
              (fun t s ↦ U_fn (ys s) (xt t)) (carrierOnto L (Vc ℓ))
              (hΔx_nn ℓ.1) (hΔy_nn (shiftSite4D ℓ.1 ℓ.2))
              (hΔx_2 ℓ.1) (hΔy_2 (shiftSite4D ℓ.1 ℓ.2))
              (fun t ht s hs ↦ hcollar_st s hs t ht)
              (fun t ht t' ht' s _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
                rw [(htwo_eq (ys s) (xt t') e).2 hs0, (htwo_eq (ys s) (xt t) e).2 hs0]
                exact hΔx_move t t' ht ht' ℓ.1 e he)
              (fun t _ t' _ s _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
                rw [(htwo_eq (ys s) (xt t') e).1 hs0, (htwo_eq (ys s) (xt t) e).1 hs0])
              (fun t _ s hs s' hs' e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
                rw [(htwo_eq (ys s') (xt t) e).1 hs0, (htwo_eq (ys s) (xt t) e).1 hs0]
                exact hΔy_move s s' hs hs' (shiftSite4D ℓ.1 ℓ.2) e he)
              (fun t _ s _ s' _ e he ↦ by
                have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
                rw [(htwo_eq (ys s') (xt t) e).2 hs0, (htwo_eq (ys s) (xt t) e).2 hs0])
              (carrierOnto L (Vc ℓ))
            dsimp only at hbwd; rw [hys0, hys1, hxt0, hxt1] at hbwd
            have hsym : ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y' X) ℓ (carrierOnto L (Vc ℓ)))) -
                  (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y X) ℓ (carrierOnto L (Vc ℓ))))) -
                ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y' X') ℓ (carrierOnto L (Vc ℓ)))) -
                  (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y X') ℓ (carrierOnto L (Vc ℓ))))) =
                ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y' X) ℓ (carrierOnto L (Vc ℓ)))) -
                  (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y' X') ℓ (carrierOnto L (Vc ℓ))))) -
                ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y X) ℓ (carrierOnto L (Vc ℓ)))) -
                  (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
                    (U_fn Y X') ℓ (carrierOnto L (Vc ℓ))))) := by ring
            rw [hsym]
            have hextra : 0 ≤ cleanStapledKerCrossConst L * a *
                (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) :=
              mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
                (mul_nonneg (hΔy_nn _) (hΔx_nn _))
            linarith
      -- CS bound over L_surv ⊆ Finset.univ
      have hshift_sum : ∀ f : Site4D Nc → ℝ,
          (∑ ℓ : Link4D Nc, f ℓ.1) = 4 * ∑ w : Site4D Nc, f w ∧
          (∑ ℓ : Link4D Nc, f (shiftSite4D ℓ.1 ℓ.2)) = 4 * ∑ w : Site4D Nc, f w := fun f ↦ by
        have hc4 : Fintype.card (Fin 4) = 4 := by decide
        refine ⟨?_, ?_⟩
        · rw [Fintype.sum_prod_type_right]
          simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
        · rw [Fintype.sum_prod_type_right]
          have hbij : ∀ μ : Fin 4,
              (∑ w : Site4D Nc, f (shiftSite4D w μ)) = ∑ w : Site4D Nc, f w := fun μ ↦ by
            let eqv : Site4D Nc ≃ Site4D Nc :=
              { toFun := fun w ↦ shiftSite4D w μ
                invFun := fun w ↦ Function.update w μ (w μ - 1)
                left_inv := fun w ↦ by
                  funext ρ; by_cases h : ρ = μ <;> [subst h; skip] <;> simp [shiftSite4D, *]
                right_inv := fun w ↦ by
                  funext ρ; by_cases h : ρ = μ <;> [subst h; skip] <;> simp [shiftSite4D, *] }
            exact Equiv.sum_comp eqv f
          simp_rw [hbij]
          simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
      have hker_part : |∑ ℓ ∈ L_surv,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X) ℓ
                  (carrierOnto L (Vc ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X) ℓ
                  (carrierOnto L (Vc ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X') ℓ
                  (carrierOnto L (Vc ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X') ℓ
                  (carrierOnto L (Vc ℓ))))))| ≤
          (18 * cleanStapledKerCrossConst L * a) *
            Real.sqrt (∑ j, (y' j - y j) ^ 2) *
            Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        have hs1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hker_pt)
        rw [← Finset.mul_sum] at hs1
        have hle_u : (∑ ℓ ∈ L_surv,
              (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
            (∑ ℓ : Link4D Nc, Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) +
              (∑ ℓ : Link4D Nc, Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦
            add_nonneg (mul_nonneg (hΔy_nn _) (hΔx_nn _)) (mul_nonneg (hΔy_nn _) (hΔx_nn _))
        have cs1 : (∑ ℓ : Link4D Nc, Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) ≤
            Real.sqrt (∑ ℓ : Link4D Nc, (Δy ℓ.1) ^ 2) *
              Real.sqrt (∑ ℓ : Link4D Nc, (Δx (shiftSite4D ℓ.1 ℓ.2)) ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        have cs2 : (∑ ℓ : Link4D Nc, Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) ≤
            Real.sqrt (∑ ℓ : Link4D Nc, (Δy (shiftSite4D ℓ.1 ℓ.2)) ^ 2) *
              Real.sqrt (∑ ℓ : Link4D Nc, (Δx ℓ.1) ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).1, (hshift_sum (fun w ↦ (Δx w) ^ 2)).2] at cs1
        rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).2, (hshift_sum (fun w ↦ (Δx w) ^ 2)).1] at cs2
        change (∑ w : Site4D Nc, (Δy w) ^ 2) = _ at hΔy_sum
        change (∑ w : Site4D Nc, (Δx w) ^ 2) = _ at hΔx_sum
        rw [hΔy_sum, hΔx_sum, hY_sq y' y, hX_sq x x'] at cs1 cs2
        have h9y : Real.sqrt (4 * ((9 / 4 : ℝ) * ∑ j, (y' j - y j) ^ 2)) =
            3 * Real.sqrt (∑ j, (y' j - y j) ^ 2) := by
          have h1 : 4 * ((9 / 4 : ℝ) * ∑ j, (y' j - y j) ^ 2) =
              (3 : ℝ) ^ 2 * ∑ j, (y' j - y j) ^ 2 := by ring
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have h9x : Real.sqrt (4 * ((9 / 4 : ℝ) * ∑ i, (x i - x' i) ^ 2)) =
            3 * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
          have h1 : 4 * ((9 / 4 : ℝ) * ∑ i, (x i - x' i) ^ 2) =
              (3 : ℝ) ^ 2 * ∑ i, (x i - x' i) ^ 2 := by ring
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [h9y, h9x] at cs1 cs2
        have h18 : (∑ ℓ ∈ L_surv,
              (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
            18 * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
          linarith
        have hm := mul_le_mul_of_nonneg_left h18
          (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
        exact hs1.trans (hm.trans_eq (by ring))
      -- Combine Wilson and kernel mixed differences (Jacobian cancels identically)
      have hU_match : ∀ yv xv,
          blockFibreGroupField L Nc Nf V_bg
              (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del (k + 1)) H_del yv +
                embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ n H_del k) H_del xv) =
            U_fn (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del (k + 1) yv)
              (embedFreeHoleShellToRegShell_orp2b L hNf z₀ n H_del k xv) := fun yv xv ↦ by
        dsimp only [U_fn]; rw [hY_emb yv, hX_emb xv]
      have hA_eq : (A y' x - A y x) - (A y' x' - A y x') =
          (-β * ∑ p ∈ P_surv,
            ((matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X) p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn Y X) p)) -
              (matrixPlaq L (plaquetteHolonomy4D (U_fn Y' X') p) -
                matrixPlaq L (plaquetteHolonomy4D (U_fn Y X') p)))) +
          (∑ ℓ ∈ L_surv,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X) ℓ
                  (carrierOnto L (Vc ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X) ℓ
                  (carrierOnto L (Vc ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y' X') ℓ
                  (carrierOnto L (Vc ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_fn Y X') ℓ
                  (carrierOnto L (Vc ℓ))))))) := by
        dsimp only [A, freeHoleLayerCoupling_orp2b, Y, Y', X, X', P_surv, L_surv]
        rw [hU_match y' x, hU_match y x, hU_match y' x', hU_match y x']
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        ring
      rw [hA_eq]
      refine (abs_add_le _ _).trans ((add_le_add hwil_part hker_part).trans_eq ?_)
      unfold annulusCleanCrossConst; ring

private lemma boxProbExpect_add_const_orp2b {D : ℕ} {a b : ℝ} (hlt : a < b)
    (c : ℝ) {H φ : (Fin D → ℝ) → ℝ} (hH : Continuous H) (hφ : Continuous φ) :
    boxProbExpect D a b (fun x ↦ c + H x) φ = boxProbExpect D a b H φ := by
  have hle : a ≤ b := hlt.le
  unfold boxProbExpect
  have hnum : (fun x ↦ φ x * Real.exp (-(c + H x))) =
      fun x ↦ Real.exp (-c) * (φ x * Real.exp (-H x)) := by
    funext x; rw [neg_add, Real.exp_add]; ring
  have hden : (fun x ↦ Real.exp (-(c + H x))) =
      fun x ↦ Real.exp (-c) * Real.exp (-H x) := by
    funext x; rw [neg_add, Real.exp_add]
  have hexp_neg_c : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  rw [hnum, hden,
    boxIterIntegral_const_mul' hle D (Real.exp (-c))
      (f := fun x ↦ φ x * Real.exp (-H x))
      (Continuous.mul (f := φ) (g := fun x ↦ Real.exp (-H x)) hφ
        (hexp_neg_c.comp hH)),
    boxIterIntegral_const_mul' hle D (Real.exp (-c))
      (f := fun x ↦ Real.exp (-H x)) (hexp_neg_c.comp hH)]
  exact mul_div_mul_left _ _ (Real.exp_pos (-c)).ne'

private lemma exists_nat_quartic_geom_small_orp2b {q K ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ n : ℕ, K * q ^ n * ((2 * n + 5 : ℕ) : ℝ) ^ 4 ≤ ε := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨1, ?_⟩
    rw [zero_pow (by decide), mul_zero, zero_mul]; exact hε.le
  · set η : ℝ := (1 - q) / 5
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hq_exp : ∀ n : ℕ, q ^ n * (1 + η * (n : ℝ)) ^ 5 ≤ 1 := fun n ↦ by
      have h1 : q ≤ Real.exp (q - 1) := by linarith [Real.add_one_le_exp (q - 1)]
      have hqn : q ^ n ≤ Real.exp ((n : ℝ) * (q - 1)) :=
        (pow_le_pow_left₀ hq_pos.le h1 n).trans_eq (Real.exp_nat_mul (q - 1) n).symm
      have h2 : (1 + η * (n : ℝ)) ^ 5 ≤ Real.exp (5 * (η * (n : ℝ))) := by
        have h1e : 1 + η * (n : ℝ) ≤ Real.exp (η * (n : ℝ)) := by
          linarith [Real.add_one_le_exp (η * (n : ℝ))]
        exact (pow_le_pow_left₀ (by positivity) h1e 5).trans_eq
          (by rw [← Real.exp_nat_mul]; push_cast; ring)
      calc q ^ n * (1 + η * (n : ℝ)) ^ 5
          ≤ Real.exp ((n : ℝ) * (q - 1)) * Real.exp (5 * (η * (n : ℝ))) :=
            mul_le_mul hqn h2 (by positivity) (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have h0 : (n : ℝ) * (q - 1) + 5 * (η * (n : ℝ)) = 0 := by dsimp [η]; ring
            rw [h0, Real.exp_zero]
    set C_pol : ℝ := (2 / η + 5) ^ 4
    have hCpol_pos : 0 < C_pol := by dsimp [C_pol]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((K * C_pol) / (ε * η))
    refine ⟨n, ?_⟩
    have hpol_le : ((2 * n + 5 : ℕ) : ℝ) ^ 4 ≤ C_pol * (1 + η * (n : ℝ)) ^ 4 := by
      dsimp [C_pol]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4
      push_cast
      have hdiv : (2 : ℝ) / η * (η * (n : ℝ)) = 2 * (n : ℝ) := by field_simp [hη_pos.ne']
      have h5n_nn : 0 ≤ 5 * (η * (n : ℝ)) := by positivity
      have h2η_nn : 0 ≤ 2 / η := by positivity
      have hexp_mul : (2 / η + 5) * (1 + η * (n : ℝ)) =
          2 / η + (2 / η * (η * (n : ℝ))) + 5 + 5 * (η * (n : ℝ)) := by ring
      linarith [hexp_mul, hdiv, h5n_nn, h2η_nn]
    have hpow5 : (1 + η * (n : ℝ)) ^ 4 * (1 + η * (n : ℝ)) = (1 + η * (n : ℝ)) ^ 5 := by ring
    have h1n_pos : 0 < 1 + η * (n : ℝ) := by positivity
    have hqn_le : q ^ n * (1 + η * (n : ℝ)) ^ 4 ≤ 1 / (1 + η * (n : ℝ)) := by
      rw [le_div_iff₀ h1n_pos, mul_assoc, hpow5]
      exact hq_exp n
    calc K * q ^ n * ((2 * n + 5 : ℕ) : ℝ) ^ 4
        ≤ K * q ^ n * (C_pol * (1 + η * (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hpol_le (by positivity)
      _ = K * C_pol * (q ^ n * (1 + η * (n : ℝ)) ^ 4) := by ring
      _ ≤ K * C_pol * (1 / (1 + η * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hqn_le (by positivity)
      _ ≤ ε := by
          rw [mul_one_div, div_le_iff₀ h1n_pos]
          have hgt : K * C_pol < (n : ℝ) * (ε * η) := (div_lt_iff₀ (mul_pos hε hη_pos)).mp hn
          nlinarith

set_option maxHeartbeats 1600000 in
-- Outer-straddle mixed-difference and inner-layer equality for freeHoleShiftedBg vs canonicalBg
private lemma freeHoleOuterPot_subRegion_crossLip_le_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ H_del : Finset (Site4D Nc)) (z₀ : Site4D Nc) (n : ℕ)
    (hball : concentricBlockBall4D z₀ (n + 2) \ H_del ⊆ Λ)
    {a β r_sf : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hrsf_nn : 0 ≤ r_sf)
    (hcollar_cap : 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ cleanCollarPathRadius L)
    (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
    (hW_in : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ Λ → ¬ linkTouchesRegion hNf H_del w.1 →
        W_bg w = canonicalCoarseBg hNf Vc w)
    (y_r : Fin (freeHoleBlockFibreDim L hNf
      (Λ \ (concentricBlockBall4D z₀ (n + 1) \ H_del)) H_del) → ℝ)
    (hy_r : ∀ j, y_r j ∈ Set.Icc (-r_sf) r_sf) :
    let Λ_sub := concentricBlockBall4D z₀ (n + 1) \ H_del
    let W₁ := freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r
    let W₀ := canonicalCoarseBg hNf Vc
    freeHoleInnerPot_orp2b L hNf z₀ (n + 1) H_del a β W₁ Vc =
      freeHoleInnerPot_orp2b L hNf z₀ (n + 1) H_del a β W₀ Vc ∧
    (∀ k < n + 1,
      freeHoleLayerCoupling_orp2b L hNf z₀ (n + 1) H_del a β W₁ Vc k =
        freeHoleLayerCoupling_orp2b L hNf z₀ (n + 1) H_del a β W₀ Vc k) ∧
    (∀ x y : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      let B₁ := freeHoleOuterPot_orp2b L hNf z₀ (n + 1) H_del a β W₁ Vc
      let B₀ := freeHoleOuterPot_orp2b L hNf z₀ (n + 1) H_del a β W₀ Vc
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        (annulusCleanCrossConst L a β *
          Real.sqrt (((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf) *
        Real.sqrt (∑ i, (x i - y i) ^ 2)) := by
  intro Λ_sub W₁ W₀
  let m := blockFibreLieDim L
  have hW1_inner : ∀ e : Link4D Nf,
      siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 1 → ¬ linkTouchesRegion hNf H_del e →
      nonTreeBgToGroupField L W₁ e = nonTreeBgToGroupField L W₀ e := fun e hdist hnot_t ↦ by
    rw [nonTreeBgToGroupField_freeHoleShiftedBg_eq_orp2b]
    have hnotH : fineBlock4D hNf e.1 ∉ H_del := fun hH ↦ hnot_t (Or.inl hH)
    have hin_sub : fineBlock4D hNf e.1 ∈ Λ_sub :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩, hnotH⟩
    have hnot_rem : ¬ (fineBlock4D hNf e.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del e) :=
      fun hr ↦ (Finset.mem_sdiff.mp hr.1).2 hin_sub
    rw [((embedFreeHoleToGlobalVec_laws_orp L hNf (Λ \ Λ_sub) H_del).2.2.2.2.2
      (nonTreeBgToGroupField L W_bg) y_r e hnot_rem).2]
    have hin_Λ : fineBlock4D hNf e.1 ∈ Λ := hball
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hnotH⟩)
    unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only; rw [hW_in ⟨e, hnt⟩ hin_Λ hnot_t]
    · rw [dite_eq_right hnt, dite_eq_right hnt]
  have hU_inner_eq : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf),
      siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 1 → ¬ linkTouchesRegion hNf H_del e →
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v e =
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀) v e := fun v e hd ht ↦ by
    unfold blockFibreGroupField; rw [hW1_inner e hd ht]
  have hplaq_inner_eq : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf),
      p ∈ (plaqTouchesRegion hNf H_del)ᶜ → plaquetteMaxShellDist hNf z₀ p ≤ n + 1 →
      plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v) p =
        plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀) v) p :=
    fun v p hp_not hmx ↦ by
      have hp' := Finset.mem_compl.mp hp_not
      have ht0 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.1) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩)
      have ht1 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.1, p.2.1.2) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩)
      have ht2 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.2, p.2.1.1) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
          rcases ht with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2).symm] at h
            exact Or.inr (Or.inr (Or.inr h))⟩)
      have ht3 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.2) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr (Or.inl h)))⟩)
      unfold plaquetteMaxShellDist at hmx
      unfold plaquetteHolonomy4D; dsimp only
      rw [hU_inner_eq v (p.1, p.2.1.1) (by dsimp only; omega) ht0,
        hU_inner_eq v (shiftSite4D p.1 p.2.1.1, p.2.1.2) (by dsimp only; omega) ht1,
        hU_inner_eq v (shiftSite4D p.1 p.2.1.2, p.2.1.1) (by dsimp only; omega) ht2,
        hU_inner_eq v (p.1, p.2.1.2) (by dsimp only; omega) ht3]
  have hker_inner_eq : ∀ (v : Fin (blockFibreDim L Nc Nf) → ℝ) (ℓ : Link4D Nc),
      ℓ ∈ (regActiveCoarseLinks Nc H_del)ᶜ → coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 →
      stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v) ℓ (carrierOnto L (Vc ℓ)) =
        stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀) v) ℓ (carrierOnto L (Vc ℓ)) :=
    fun v ℓ hℓ_not hmx ↦ by
      have hc := Finset.mem_compl.mp hℓ_not
      have h1_notH : ℓ.1 ∉ H_del := fun h ↦
        hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
      have h2_notH : shiftSite4D ℓ.1 ℓ.2 ∉ H_del := fun h ↦
        hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
      exact stapledLinkKer_congr_ends (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e he1 he2 ↦ hU_inner_eq v e
          (by unfold coarseLinkMaxShellDist at hmx
              rcases he1 with h | h <;> [rw [h]; rw [h]] <;> omega)
          (by rintro (ht | ht)
              · rcases he1 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]
              · rcases he2 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]))
        _
  have hJ_eq : freeHoleInnerPot_orp2b L hNf z₀ (n + 1) H_del a β W₁ Vc =
      freeHoleInnerPot_orp2b L hNf z₀ (n + 1) H_del a β W₀ Vc := by
    funext y_n; unfold freeHoleInnerPot_orp2b; dsimp only
    let v_n := embedFreeHoleToGlobalVec L hNf
      (freeHoleShell4D_orp2b z₀ (n + 1) H_del (n + 1)) H_del y_n
    have hp : (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
          (fun p ↦ plaquetteMaxShellDist hNf z₀ p = 0),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L W₁) v_n) p)) =
        ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
          (fun p ↦ plaquetteMaxShellDist hNf z₀ p = 0),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L W₀) v_n) p) :=
      Finset.sum_congr rfl fun p hp' ↦ congrArg (matrixPlaq L)
        (hplaq_inner_eq v_n p (Finset.mem_filter.mp hp').1 (by
          have := (Finset.mem_filter.mp hp').2; omega))
    have hl : (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
          (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v_n) ℓ
          (carrierOnto L (Vc ℓ)))) =
        ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
          (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀) v_n) ℓ
          (carrierOnto L (Vc ℓ))) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
        (hker_inner_eq v_n ℓ (Finset.mem_filter.mp hℓ).1 (by
          have := (Finset.mem_filter.mp hℓ).2; omega))
    dsimp only [v_n] at hp hl
    rw [hp, hl]
  have hA_eq : ∀ k < n + 1,
      freeHoleLayerCoupling_orp2b L hNf z₀ (n + 1) H_del a β W₁ Vc k =
        freeHoleLayerCoupling_orp2b L hNf z₀ (n + 1) H_del a β W₀ Vc k := fun k hk ↦ by
    funext yv xv; unfold freeHoleLayerCoupling_orp2b; dsimp only
    let v_yx := embedFreeHoleToGlobalVec L hNf
        (freeHoleShell4D_orp2b z₀ (n + 1) H_del (k + 1)) H_del yv +
      embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 1) H_del k) H_del xv
    have hp : (∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
          (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n + 1 - k),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L W₁) v_yx) p)) =
        ∑ p ∈ ((plaqTouchesRegion hNf H_del)ᶜ).filter
          (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n + 1 - k),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L W₀) v_yx) p) :=
      Finset.sum_congr rfl fun p hp' ↦ congrArg (matrixPlaq L)
        (hplaq_inner_eq v_yx p (Finset.mem_filter.mp hp').1 (by
          have := (Finset.mem_filter.mp hp').2; omega))
    have hl : (∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
          (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n + 1 - k),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁) v_yx) ℓ
          (carrierOnto L (Vc ℓ)))) =
        ∑ ℓ ∈ ((regActiveCoarseLinks Nc H_del)ᶜ).filter
          (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n + 1 - k),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀) v_yx) ℓ
          (carrierOnto L (Vc ℓ))) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
        (hker_inner_eq v_yx ℓ (Finset.mem_filter.mp hℓ).1 (by
          have := (Finset.mem_filter.mp hℓ).2; omega))
    dsimp only [v_yx] at hp hl
    rw [hp, hl]
  refine ⟨hJ_eq, hA_eq, fun x y hx hy ↦ ?_⟩
  intro B₁ B₀
  let S_ext := freeHoleShell4D_orp2b z₀ (n + 2) H_del 0
  have hS_ext : S_ext ⊆ Λ \ Λ_sub := fun w hw ↦ by
    obtain ⟨hsh, hnotH⟩ := Finset.mem_sdiff.mp hw
    have hd : siteInfDist z₀ w = n + 2 := by simpa [annulusBlockShell4D] using hsh
    refine Finset.mem_sdiff.mpr ⟨hball (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩, hnotH⟩), fun hs ↦ ?_⟩
    have hd1 : siteInfDist z₀ w ≤ n + 1 := (Finset.mem_filter.mp (Finset.sdiff_subset hs)).2
    omega
  let y_shell : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0) → ℝ := fun idx ↦
    let p := (freeHoleCoordPairEquiv_orp2b L hNf S_ext H_del).symm idx
    y_r (freeHoleCoordPairEquiv_orp2b L hNf (Λ \ Λ_sub) H_del
      (⟨p.1.1, hS_ext p.1.2.1, p.1.2.2⟩, p.2))
  have hsh_eq : freeHoleShell4D_orp2b z₀ (n + 1) H_del 0 =
      freeHoleShell4D_orp2b z₀ (n + 2) H_del 1 := by
    ext w
    unfold freeHoleShell4D_orp2b annulusBlockShell4D
    have h0 : 0 ≤ n + 1 := Nat.zero_le _
    have h1 : 1 ≤ n + 2 := by omega
    simp only [h0, h1, ↓reduceIte, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_left' (by omega)
  let cast_sh : (Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ) →
      (Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 1) → ℝ) :=
    fun v j ↦ v (Fin.cast (congrArg (fun S ↦ freeHoleBlockFibreDim L hNf S H_del) hsh_eq.symm) j)
  have hemb_cast : ∀ v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ,
      embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh v) =
        embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v := by
    intro v; dsimp only [cast_sh]; cases hsh_eq; rfl
  let A_ext := freeHoleLayerCoupling_orp2b L hNf z₀ (n + 2) H_del a β W₀ Vc 0
  have hU_match : ∀ (v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ)
      (e : Link4D Nf),
      siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 2 → ¬ linkTouchesRegion hNf H_del e →
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v) e =
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del
              (cast_sh v) +
            embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell) e ∧
      blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v) e =
        blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
          (embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del
              (cast_sh v) +
            embedFreeHoleToGlobalVec L hNf S_ext H_del 0) e := fun v e hdist hnot_t ↦ by
    rw [hemb_cast v]
    have h0_vec : embedFreeHoleToGlobalVec L hNf S_ext H_del 0 = 0 := by
      have := (embedFreeHoleToGlobalVec_laws_orp L hNf S_ext H_del).2.2.1 0 (0 : Fin _ → ℝ)
      simpa using this
    refine ⟨?_, by rw [h0_vec, add_zero]⟩
    rw [nonTreeBgToGroupField_freeHoleShiftedBg_eq_orp2b]
    have hnotH : fineBlock4D hNf e.1 ∉ H_del := fun hH ↦ hnot_t (Or.inl hH)
    have hin_Λ : fineBlock4D hNf e.1 ∈ Λ := hball
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩, hnotH⟩)
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hbg_e : nonTreeBgToGroupField L W_bg e = nonTreeBgToGroupField L W₀ e := by
        unfold nonTreeBgToGroupField extendTreeOne
        rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only; rw [hW_in ⟨e, hnt⟩ hin_Λ hnot_t]
      rcases le_or_gt (siteInfDist z₀ (fineBlock4D hNf e.1)) (n + 1) with hle1 | hgt1
      · have hin_sub : fineBlock4D hNf e.1 ∈ Λ_sub :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩, hnotH⟩
        have hnot_rem : ¬ (fineBlock4D hNf e.1 ∈ (Λ \ Λ_sub) ∧ ¬ linkTouchesRegion hNf H_del e) :=
          fun hr ↦ (Finset.mem_sdiff.mp hr.1).2 hin_sub
        have hnot_ext : ¬ (fineBlock4D hNf e.1 ∈ S_ext ∧ ¬ linkTouchesRegion hNf H_del e) :=
          fun hs ↦ hnot_rem ⟨hS_ext hs.1, hs.2⟩
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        simp only [dite_eq_left hnt]
        rw [hbg_e,
          coordBlockSlice_embedFreeHole_out_orp L hNf (Λ \ Λ_sub) H_del y_r ⟨e, hnt⟩ hnot_rem]
        have h0 : WithLp.toLp 2 (0 : Fin m → ℝ) = 0 := by ext r; rfl
        rw [h0, expEucl_zero, mul_one]; congr 2; ext r
        change _ = coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del v) _ r +
          coordBlockSlice (embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell) _ r
        rw [coordBlockSlice_embedFreeHole_out_orp L hNf S_ext H_del y_shell ⟨e, hnt⟩ hnot_ext]
        simp
      · have hdeq : siteInfDist z₀ (fineBlock4D hNf e.1) = n + 2 := by omega
        have hin_ext : fineBlock4D hNf e.1 ∈ S_ext :=
          Finset.mem_sdiff.mpr ⟨by simp [annulusBlockShell4D, hdeq], hnotH⟩
        have hin_rem : fineBlock4D hNf e.1 ∈ Λ \ Λ_sub := hS_ext hin_ext
        have hnot_sh0 : ¬ (fineBlock4D hNf e.1 ∈ freeHoleShell4D_orp2b z₀ (n + 1) H_del 0 ∧
            ¬ linkTouchesRegion hNf H_del e) := fun hs ↦ by
          have hd0 : siteInfDist z₀ (fineBlock4D hNf e.1) = n + 1 := by
            simpa [annulusBlockShell4D] using (Finset.sdiff_subset hs.1)
          omega
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        simp only [dite_eq_left hnt]
        rw [hbg_e,
          coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del v ⟨e, hnt⟩ hnot_sh0,
          coordBlockSlice_embedFreeHole_in_orp L hNf (Λ \ Λ_sub) H_del y_r ⟨e, hnt⟩
            ⟨hin_rem, hnot_t⟩]
        have h0 : WithLp.toLp 2 (0 : Fin m → ℝ) = 0 := by ext r; rfl
        rw [h0, expEucl_zero, mul_one]; congr 2; ext r
        change y_r (freeHoleCoordPairEquiv_orp2b L hNf (Λ \ Λ_sub) H_del
            (⟨⟨e, hnt⟩, hin_rem, hnot_t⟩, r)) =
          coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del v) _ r +
            coordBlockSlice (embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell) _ r
        rw [coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del v ⟨e, hnt⟩ hnot_sh0,
          coordBlockSlice_embedFreeHole_in_orp L hNf S_ext H_del y_shell ⟨e, hnt⟩
            ⟨hin_ext, hnot_t⟩,
          coordBlockSlice_freeHoleCoordPair_orp2b]
        dsimp only [y_shell]
        rw [(freeHoleCoordPairEquiv_orp2b L hNf S_ext H_del).symm_apply_apply]
        simp
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeBgToGroupField
        extendTreeOne
      simp [dite_eq_right hnt, expEucl_zero]
  have hB_diff_eq : (B₁ x - B₀ x) - (B₁ y - B₀ y) =
      (A_ext (cast_sh x) y_shell - A_ext (cast_sh y) y_shell) -
        (A_ext (cast_sh x) 0 - A_ext (cast_sh y) 0) := by
    dsimp only [B₁, B₀, A_ext]
    unfold freeHoleOuterPot_orp2b freeHoleLayerCoupling_orp2b
    let P_B := ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ plaquetteMinShellDist hNf z₀ p ≤ n + 1 ∧ n + 1 < plaquetteMaxShellDist hNf z₀ p)
    let P_A := ((plaqTouchesRegion hNf H_del)ᶜ).filter
      (fun p ↦ plaquetteMaxShellDist hNf z₀ p = n + 2 - 0)
    have hPB_sub : P_B ⊆ P_A := fun p hp ↦ by
      obtain ⟨hnot, hmn, hmx⟩ := Finset.mem_filter.mp hp
      have hsp := (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2
      exact Finset.mem_filter.mpr ⟨hnot, by omega⟩
    have hplaq_on_PB : ∀ (v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ),
        ∀ p ∈ P_B,
          plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
              (embedFreeHoleToGlobalVec L hNf
                (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v)) p =
            plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh v) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) p ∧
          plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v)) p =
            plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh v) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) p := fun v p hp ↦ by
      have hpA := hPB_sub hp
      have hp' := Finset.mem_compl.mp (Finset.mem_filter.mp hpA).1
      have hmx : plaquetteMaxShellDist hNf z₀ p = n + 2 := by
        simpa using (Finset.mem_filter.mp hpA).2
      have ht0 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.1) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩)
      have ht1 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.1, p.2.1.2) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩)
      have ht2 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.2, p.2.1.1) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
          rcases ht with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2).symm] at h
            exact Or.inr (Or.inr (Or.inr h))⟩)
      have ht3 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.2) := fun ht ↦ hp'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr (Or.inl h)))⟩)
      unfold plaquetteMaxShellDist at hmx
      have m0 := hU_match v (p.1, p.2.1.1) (by dsimp only; omega) ht0
      have m1 := hU_match v (shiftSite4D p.1 p.2.1.1, p.2.1.2) (by dsimp only; omega) ht1
      have m2 := hU_match v (shiftSite4D p.1 p.2.1.2, p.2.1.1) (by dsimp only; omega) ht2
      have m3 := hU_match v (p.1, p.2.1.2) (by dsimp only; omega) ht3
      unfold plaquetteHolonomy4D; dsimp only
      exact ⟨by rw [m0.1, m1.1, m2.1, m3.1], by rw [m0.2, m1.2, m2.2, m3.2]⟩
    have hplaq_off_PB : ∀ (ys : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0) → ℝ),
        ∀ p ∈ P_A, p ∉ P_B →
          plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del ys)) p =
            plaquetteHolonomy4D (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del ys)) p := fun ys p hpA hpnot ↦ by
      obtain ⟨hnot_p, hmx⟩ := Finset.mem_filter.mp hpA
      have hmn_gt : n + 1 < plaquetteMinShellDist hNf z₀ p := by
        by_contra hle; exact hpnot (Finset.mem_filter.mpr ⟨hnot_p, by omega, by omega⟩)
      have hlink_eq : ∀ (y' : Site4D Nf) (μ : Fin 4),
          n + 1 < siteInfDist z₀ (fineBlock4D hNf y') →
          blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del ys) (y', μ) =
            blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
              (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                embedFreeHoleToGlobalVec L hNf S_ext H_del ys) (y', μ) := fun y' μ hgt ↦ by
        have hnot1 : ¬ (fineBlock4D hNf y' ∈ freeHoleShell4D_orp2b z₀ (n + 2) H_del 1 ∧
            ¬ linkTouchesRegion hNf H_del (y', μ)) := fun hs ↦ by
          have hd : siteInfDist z₀ (fineBlock4D hNf y') = n + 1 := by
            have h1 : 1 ≤ n + 2 := by omega
            have hm := Finset.sdiff_subset hs.1
            unfold annulusBlockShell4D at hm
            simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            omega
          omega
        by_cases he : (y', μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left he, dite_eq_left he]; congr 3; funext r
          change coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del (cast_sh x)) _ r + _ =
            coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del (cast_sh y)) _ r + _
          rw [coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del (cast_sh x) ⟨(y', μ), he⟩ hnot1,
            coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del (cast_sh y) ⟨(y', μ), he⟩ hnot1]
        · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
          rw [dite_eq_right he, dite_eq_right he]
      unfold plaquetteMinShellDist at hmn_gt
      unfold plaquetteHolonomy4D; dsimp only
      rw [hlink_eq p.1 p.2.1.1 (by omega), hlink_eq _ p.2.1.2 (by omega),
        hlink_eq _ p.2.1.1 (by omega), hlink_eq p.1 p.2.1.2 (by omega)]
    let L_B := ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ coarseLinkMinShellDist z₀ ℓ ≤ n + 1 ∧ n + 1 < coarseLinkMaxShellDist z₀ ℓ)
    let L_A := ((regActiveCoarseLinks Nc H_del)ᶜ).filter
      (fun ℓ ↦ coarseLinkMaxShellDist z₀ ℓ = n + 2 - 0)
    have hLB_sub : L_B ⊆ L_A := fun ℓ hℓ ↦ by
      obtain ⟨hnot, hmn, hmx⟩ := Finset.mem_filter.mp hℓ
      have hsp := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2
      exact Finset.mem_filter.mpr ⟨hnot, by omega⟩
    have hker_on_LB : ∀ (v : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) → ℝ),
        ∀ ℓ ∈ L_B,
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v)) ℓ (carrierOnto L (Vc ℓ)) =
            stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh v) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) ℓ (carrierOnto L (Vc ℓ)) ∧
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del v)) ℓ (carrierOnto L (Vc ℓ)) =
            stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh v) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) ℓ (carrierOnto L (Vc ℓ)) :=
      fun v ℓ hℓ ↦ by
        obtain ⟨hnot_ℓ, hmx⟩ := Finset.mem_filter.mp (hLB_sub hℓ)
        have hc := Finset.mem_compl.mp hnot_ℓ
        have h1_notH : ℓ.1 ∉ H_del := fun h ↦
          hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
        have h2_notH : shiftSite4D ℓ.1 ℓ.2 ∉ H_del := fun h ↦
          hc (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
        have hd : ∀ e : Link4D Nf,
            (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 2 := fun e he ↦ by
          unfold coarseLinkMaxShellDist at hmx
          rcases he with h | h <;> [rw [h]; rw [h]] <;> omega
        have ht : ∀ e : Link4D Nf,
            (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
            (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
              fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2) →
            ¬ linkTouchesRegion hNf H_del e := fun e he1 he2 htr ↦ by
          rcases htr with h | h
          · rcases he1 with h' | h' <;> rw [h'] at h <;> [exact h1_notH h; exact h2_notH h]
          · rcases he2 with h' | h' <;> rw [h'] at h <;> [exact h1_notH h; exact h2_notH h]
        exact ⟨stapledLinkKer_congr_ends (carrierRange L) hNf (matrixPlaq L) a ℓ
            (fun e he1 he2 ↦ (hU_match v e (hd e he1) (ht e he1 he2)).1) _,
          stapledLinkKer_congr_ends (carrierRange L) hNf (matrixPlaq L) a ℓ
            (fun e he1 he2 ↦ (hU_match v e (hd e he1) (ht e he1 he2)).2) _⟩
    have hker_off_LB : ∀ (ys : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0) → ℝ),
        ∀ ℓ ∈ L_A, ℓ ∉ L_B →
          stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del ys)) ℓ (carrierOnto L (Vc ℓ)) =
            stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del ys)) ℓ (carrierOnto L (Vc ℓ)) :=
      fun ys ℓ hℓA hℓnot ↦ by
        obtain ⟨hnot_ℓ, hmx⟩ := Finset.mem_filter.mp hℓA
        have hmn_gt : n + 1 < coarseLinkMinShellDist z₀ ℓ := by
          by_contra hle; exact hℓnot (Finset.mem_filter.mpr ⟨hnot_ℓ, by omega, by omega⟩)
        refine (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ (fun e he ↦ ?_)
          _).2.2
        have hnot1 : ¬ (fineBlock4D hNf e.1 ∈ freeHoleShell4D_orp2b z₀ (n + 2) H_del 1 ∧
            ¬ linkTouchesRegion hNf H_del e) := fun hs ↦ by
          have hd : siteInfDist z₀ (fineBlock4D hNf e.1) = n + 1 := by
            have h1 : 1 ≤ n + 2 := by omega
            have hm := Finset.sdiff_subset hs.1
            unfold annulusBlockShell4D at hm
            simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            omega
          unfold coarseLinkMinShellDist at hmn_gt
          rcases he with h | h <;> rw [h] at hd <;> omega
        by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left hnt, dite_eq_left hnt]; congr 3; funext r
          change coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del (cast_sh x)) _ r + _ =
            coordBlockSlice (embedFreeHoleToGlobalVec L hNf _ H_del (cast_sh y)) _ r + _
          rw [coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del (cast_sh x) ⟨e, hnt⟩ hnot1,
            coordBlockSlice_embedFreeHole_out_orp L hNf _ H_del (cast_sh y) ⟨e, hnt⟩ hnot1]
        · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
          rw [dite_eq_right hnt, dite_eq_right hnt]
    have hP_sum :
        (∑ p ∈ P_B, ((matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del x)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del x)) p)) -
          (matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del y)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del y)) p)))) =
        ∑ p ∈ P_A, ((matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) p)) -
          (matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) p) -
            matrixPlaq L (plaquetteHolonomy4D
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) p))) := by
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
        (Finset.sum_subset hPB_sub fun p hpA hpnot ↦ ?_)
      · rw [(hplaq_on_PB x p hp).1, (hplaq_on_PB x p hp).2,
          (hplaq_on_PB y p hp).1, (hplaq_on_PB y p hp).2]
        ring
      · rw [hplaq_off_PB y_shell p hpA hpnot, hplaq_off_PB 0 p hpA hpnot]; ring
    have hL_sum :
        (∑ ℓ ∈ L_B, ((Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del x)) ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del x)) ℓ (carrierOnto L (Vc ℓ)))) -
          (Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₁)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del y)) ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                  (freeHoleShell4D_orp2b z₀ (n + 1) H_del 0) H_del y)) ℓ
              (carrierOnto L (Vc ℓ)))))) =
        ∑ ℓ ∈ L_A, ((Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del y_shell)) ℓ (carrierOnto L (Vc ℓ)))) -
          (Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh x) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) ℓ (carrierOnto L (Vc ℓ))) -
            Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
              (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W₀)
                (embedFreeHoleToGlobalVec L hNf
                    (freeHoleShell4D_orp2b z₀ (n + 2) H_del 1) H_del (cast_sh y) +
                  embedFreeHoleToGlobalVec L hNf S_ext H_del 0)) ℓ (carrierOnto L (Vc ℓ))))) := by
      refine (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_).trans
        (Finset.sum_subset hLB_sub fun ℓ hℓA hℓnot ↦ ?_)
      · rw [(hker_on_LB x ℓ hℓ).1, (hker_on_LB x ℓ hℓ).2,
          (hker_on_LB y ℓ hℓ).1, (hker_on_LB y ℓ hℓ).2]
        ring
      · rw [hker_off_LB y_shell ℓ hℓA hℓnot, hker_off_LB 0 ℓ hℓA hℓnot]; ring
    change ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) - ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) -
        (((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _) - ((-β * ∑ p ∈ P_B, _) - ∑ ℓ ∈ L_B, _)) =
      (((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _) - ((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _)) -
        (((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _) - ((-β * ∑ p ∈ P_A, _) - ∑ ℓ ∈ L_A, _ - _))
    have halg1 : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ),
        ((-β * a1 - b1) - (-β * a2 - b2)) - ((-β * a3 - b3) - (-β * a4 - b4)) =
          -β * ((a1 - a2) - (a3 - a4)) - ((b1 - b2) - (b3 - b4)) := by intros; ring
    have halg2 : ∀ (c1 c2 c3 c4 d1 d2 d3 d4 j1 j0 : ℝ),
        ((-β * c1 - d1 - j1) - (-β * c2 - d2 - j1)) -
          ((-β * c3 - d3 - j0) - (-β * c4 - d4 - j0)) =
          -β * ((c1 - c2) - (c3 - c4)) - ((d1 - d2) - (d3 - d4)) := by intros; ring
    rw [halg1, halg2]
    simp only [← Finset.sum_sub_distrib]
    rw [hP_sum, hL_sum]
  have hcx_box : ∀ j, cast_sh x j ∈ Set.Icc (-r_sf) r_sf := fun _ ↦ hx _
  have hcy_box : ∀ j, cast_sh y j ∈ Set.Icc (-r_sf) r_sf := fun _ ↦ hy _
  have hys_box : ∀ i, y_shell i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦ hy_r _
  have h0_box : ∀ i : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0),
      (0 : Fin _ → ℝ) i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦
    ⟨by change -r_sf ≤ 0; linarith, hrsf_nn⟩
  have hcross := freeHoleLayerCoupling_canonicalBg_crossLip_le_orp2b L hNf z₀ (n + 2) H_del
    ha hβ hcollar_cap W₀ Vc (fun _ _ _ ↦ rfl) (Nat.zero_lt_succ (n + 1))
    (cast_sh y) (cast_sh x) hcy_box hcx_box y_shell 0 hys_box h0_box
  dsimp only at hcross
  have hnorm_cast : (∑ j, (cast_sh x j - cast_sh y j) ^ 2) = ∑ i, (x i - y i) ^ 2 := by
    let ec : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 1) ≃
        Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 1) H_del 0) :=
      finCongr (congrArg (fun S ↦ freeHoleBlockFibreDim L hNf S H_del) hsh_eq.symm)
    exact ec.sum_comp (fun i ↦ (x i - y i) ^ 2)
  have hnorm_ys : (∑ i, (y_shell i - (0 : Fin _ → ℝ) i) ^ 2) = ∑ i, (y_shell i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by change (y_shell i - 0) ^ 2 = _; ring
  rw [hnorm_cast, hnorm_ys] at hcross
  have hys_ub : Real.sqrt (∑ i, (y_shell i) ^ 2) ≤
      Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf := by
    have hcard_S : S_ext.card ≤ (2 * (n + 2) + 1) ^ 4 :=
      (Finset.card_le_card (Finset.sdiff_subset.trans (fun w hw ↦ by
        have hd : siteInfDist z₀ w = n + 2 := by simpa [annulusBlockShell4D] using hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩))).trans
        (card_concentricBlockBall4D_le_orp2b z₀ (n + 2))
    have hdim_le : (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0 : ℝ) ≤
        ((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4 := by
      have hcard_f :
          Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf S_ext H_del) ≤ 49 * S_ext.card := by
        let f_in : FreeHoleNonTreeIn4D Nc Nf hNf S_ext H_del → NonTreeIn4D Nc Nf hNf S_ext :=
          fun u ↦ ⟨u.1, u.2.1⟩
        have hinj : Function.Injective f_in := fun u₁ u₂ h ↦
          Subtype.ext (by exact congrArg (fun v : NonTreeIn4D Nc Nf hNf S_ext ↦ v.1) h)
        exact (Fintype.card_le_of_injective f_in hinj).trans_eq
          (card_nonTreeIn4D_eq_fortyNine_mul hNf S_ext)
      have h25 : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
      rw [h25] at hcard_S
      have hnat : freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0 ≤
          (49 * m) * (2 * n + 5) ^ 4 := by
        calc Fintype.card (FreeHoleNonTreeIn4D Nc Nf hNf S_ext H_del) * m
            ≤ (49 * S_ext.card) * m := Nat.mul_le_mul_right m hcard_f
          _ = (49 * m) * S_ext.card := by ring
          _ ≤ (49 * m) * (2 * n + 5) ^ 4 := Nat.mul_le_mul_left (49 * m) hcard_S
      exact_mod_cast hnat
    have hsum_sq : (∑ i, (y_shell i) ^ 2) ≤
        (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf ^ 2 := by
      calc (∑ i, (y_shell i) ^ 2)
          ≤ ∑ _i : Fin (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0), r_sf ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ sq_le_sq' (hys_box i).1 (hys_box i).2
        _ = (freeHoleShellDim4D_orp2b L hNf z₀ (n + 2) H_del 0 : ℝ) * r_sf ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf ^ 2 :=
            mul_le_mul_of_nonneg_right hdim_le (sq_nonneg _)
    calc Real.sqrt (∑ i, (y_shell i) ^ 2)
        ≤ Real.sqrt ((((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf ^ 2) :=
          Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrsf_nn]
  have hℓ_nn : 0 ≤ annulusCleanCrossConst L a β := by
    unfold annulusCleanCrossConst; have := (cleanStapledKerCrossConst_pos L).le; positivity
  calc |(B₁ x - B₀ x) - (B₁ y - B₀ y)|
      ≤ annulusCleanCrossConst L a β * Real.sqrt (∑ i, (x i - y i) ^ 2) *
          Real.sqrt (∑ i, (y_shell i) ^ 2) := by rw [hB_diff_eq]; dsimp only [A_ext]; exact hcross
    _ ≤ annulusCleanCrossConst L a β * Real.sqrt (∑ i, (x i - y i) ^ 2) *
          (Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf) :=
        mul_le_mul_of_nonneg_left hys_ub (mul_nonneg hℓ_nn (Real.sqrt_nonneg _))
    _ = (annulusCleanCrossConst L a β *
          Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n + 5 : ℕ) : ℝ) ^ 4) * r_sf) *
          Real.sqrt (∑ i, (x i - y i) ^ 2) := by ring

private lemma continuous_freeHoleLayeredPots_orp2b
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z_u : Site4D Nc) (n : ℕ) (H_del : Finset (Site4D Nc))
    (a β : ℝ) (W : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G) :
    let D_sh := freeHoleShellDim4D_orp2b L hNf z_u (n + 1) H_del
    Continuous (freeHoleOuterPot_orp2b L hNf z_u (n + 1) H_del a β W Vc) ∧
    Continuous (freeHoleInnerPot_orp2b L hNf z_u (n + 1) H_del a β W Vc) ∧
    ∀ k < n + 1, Continuous (fun p : (Fin (D_sh (k + 1)) → ℝ) × (Fin (D_sh k) → ℝ) ↦
      freeHoleLayerCoupling_orp2b L hNf z_u (n + 1) H_del a β W Vc k p.1 p.2) := by
  intro D_sh
  let m := blockFibreLieDim L
  let Hc := carrierRange L
  let hCl := isClosed_carrierRange L
  let V_g := nonTreeBgToGroupField L W
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_g) :=
    continuous_pi fun e ↦ by
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_eq_left he]
        exact continuous_const.mul ((continuous_expEucl Hc hCl).comp
          ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_eq_right he]; exact continuous_const
  have hker_c : ∀ ℓ : Link4D Nc,
      Continuous (fun v : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        Real.log (stapledLinkKer Hc (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_g v) ℓ (carrierOnto L (Vc ℓ)))) := fun ℓ ↦
    Continuous.log
      ((continuous_stapledLinkKer_left Hc (continuous_matrixPlaq L) a ℓ
        (carrierOnto L (Vc ℓ))).comp hgrp_c)
      (fun _ ↦ (stapledLinkKer_pos Hc (continuous_matrixPlaq L) a _ ℓ
        (carrierOnto L (Vc ℓ))).ne')
  refine ⟨?_, ?_, fun k _ ↦ ?_⟩
  · unfold freeHoleOuterPot_orp2b
    have hemb := (embedFreeHoleToGlobalVec_laws_orp L hNf
      (freeHoleShell4D_orp2b z_u (n + 1) H_del 0) H_del).1
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp ((continuous_plaquetteHolonomy4D Hc p).comp
        (hgrp_c.comp hemb)))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_c ℓ).comp hemb))
  · unfold freeHoleInnerPot_orp2b freeHoleShellJacSum_orp2b
    have hemb := (embedFreeHoleToGlobalVec_laws_orp L hNf
      (freeHoleShell4D_orp2b z_u (n + 1) H_del (n + 1)) H_del).1
    have hj_c : Continuous (fun y_n : Fin (D_sh (n + 1)) → ℝ ↦
        ∑ idx, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie Hc hCl (WithLp.toLp 2 (coordBlockSlice y_n idx)))))) :=
      continuous_finsetSum _ fun idx _ ↦ Continuous.log
        (continuous_const.max ((continuous_jacEucl Hc hCl).comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))))
        (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num) _) (le_max_left _ _)).ne')
    exact (((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp ((continuous_plaquetteHolonomy4D Hc p).comp
        (hgrp_c.comp hemb)))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_c ℓ).comp hemb)).sub hj_c)
  · unfold freeHoleLayerCoupling_orp2b freeHoleShellJacSum_orp2b
    let P_k := (Fin (D_sh (k + 1)) → ℝ) × (Fin (D_sh k) → ℝ)
    have hfst : Continuous (Prod.fst : P_k → Fin (D_sh (k + 1)) → ℝ) := continuous_fst
    have hsnd : Continuous (Prod.snd : P_k → Fin (D_sh k) → ℝ) := continuous_snd
    have he1 := (embedFreeHoleToGlobalVec_laws_orp L hNf
      (freeHoleShell4D_orp2b z_u (n + 1) H_del (k + 1)) H_del).1.comp hfst
    have he2 := (embedFreeHoleToGlobalVec_laws_orp L hNf
      (freeHoleShell4D_orp2b z_u (n + 1) H_del k) H_del).1.comp hsnd
    have hemb2 : Continuous (fun p : P_k ↦
        embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z_u (n + 1) H_del (k + 1)) H_del p.1 +
        embedFreeHoleToGlobalVec L hNf (freeHoleShell4D_orp2b z_u (n + 1) H_del k) H_del p.2) :=
      continuous_pi fun j ↦ continuous_add.comp
        (((continuous_apply j).comp he1).prodMk ((continuous_apply j).comp he2))
    have hj_c : Continuous (fun p : P_k ↦
        ∑ idx, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie Hc hCl (WithLp.toLp 2 (coordBlockSlice p.2 idx)))))) :=
      continuous_finsetSum _ fun idx _ ↦ Continuous.log
        (continuous_const.max ((continuous_jacEucl Hc hCl).comp
          ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun _ ↦ (continuous_apply _).comp hsnd))))
        (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num) _) (le_max_left _ _)).ne')
    exact (((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp ((continuous_plaquetteHolonomy4D Hc p).comp
        (hgrp_c.comp hemb2)))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_c ℓ).comp hemb2)).sub hj_c)

private lemma boxProbExpect_reindex_eq_of_add_const_orp2b
    {D₁ D₂ : ℕ} {r_sf : ℝ} (hlt : -r_sf < r_sf) (e_b : Fin D₁ ≃ Fin D₂)
    {H : (Fin D₁ → ℝ) → ℝ} (hH_c : Continuous H)
    (φ₁ : (Fin D₁ → ℝ) → ℝ) (φ₂ : (Fin D₂ → ℝ) → ℝ) (hφ₂_c : Continuous φ₂)
    (hφ_eq : ∀ x : Fin D₁ → ℝ, φ₂ (fun j ↦ x (e_b.symm j)) = φ₁ x)
    (c_ext : ℝ) (L_fn : (Fin D₂ → ℝ) → ℝ)
    (hdecomp : ∀ z : Fin D₂ → ℝ, H (fun i ↦ z (e_b i)) = c_ext + L_fn z) :
    boxProbExpect D₁ (-r_sf) r_sf H φ₁ = boxProbExpect D₂ (-r_sf) r_sf L_fn φ₂ := by
  have hemb_c : Continuous (fun (z : Fin D₂ → ℝ) (i : Fin D₁) ↦ z (e_b i)) :=
    continuous_pi fun i ↦ continuous_apply (e_b i)
  have hre := boxProbExpect_reindex hlt.le e_b
    (W := fun z ↦ H (fun i ↦ z (e_b i)))
    (φ := φ₂)
    (hH_c.comp hemb_c) hφ₂_c
  have hH_comp : (fun x : Fin D₁ → ℝ ↦ H (fun i ↦ x (e_b.symm (e_b i)))) = H := by
    funext x; refine congrArg H (funext fun i ↦ congrArg x (e_b.symm_apply_apply i))
  rw [hH_comp, funext hφ_eq] at hre
  rw [hre, funext hdecomp]
  have hL_c : Continuous L_fn := by
    have heq : L_fn = fun z ↦ H (fun i ↦ z (e_b i)) - c_ext := by
      funext z; rw [hdecomp z]; exact (add_sub_cancel_left _ _).symm
    rw [heq]; exact (hH_c.comp hemb_c).sub continuous_const
  exact boxProbExpect_add_const_orp2b hlt c_ext hL_c hφ₂_c

set_option maxHeartbeats 3200000 in
-- Public theorem ORP2: region-size-free and hole-size-free pairDeficit mean bound on a free hole
/-- **`ORP2` (`puncturedFreeHole_chart_pairDeficit_mean_le`).**
    Local chart thermal pair-deficit bound on the non-touching non-tree variables
    `FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del` of any punctured coarse block region `Λ` around
    `canonicalCoarseBg hNf Vc` under `freeHoleStapledChartNegLogDensity`: for any target fading
    allowance `ε_fade > 0`, there is a `(|Λ|, |H_del|, β)`-free buffer radius `n_buf : ℕ` such
    that every link `u` whose punctured `(n_buf + 3)`-ball around `fineBlock4D hNf u.1.1.1` lies in
    `Λ` has `boxProbExpect` of `pairDeficit` bounded by
    `C_eq * (1 + Real.log β) / β + C_bg * T_c + ε_fade`. -/
theorem puncturedFreeHole_chart_pairDeficit_mean_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_ext_max T_c_max : ℝ),
      0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_sf ≤ 1 ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 400 ∧
      0 < r_ext_max ∧ 0 < T_c_max ∧
      ∀ {ε_fade : ℝ}, 0 < ε_fade →
        ∃ (n_buf : ℕ) (C_eq C_bg : ℝ), 0 < C_eq ∧ 0 < C_bg ∧
          ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
            (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
            (Λ H_del : Finset (Site4D Nc))
            (W_bg : NonTreeLink4D Nc Nf → G) (Vc : Link4D Nc → G)
            {r_ext T_c β : ℝ},
            0 ≤ r_ext → r_ext ≤ r_ext_max →
            0 ≤ T_c → T_c ≤ T_c_max → 1 ≤ β →
            (∀ P_c : Plaquette4D Nc, P_c.1 ∈ regCollarBlocks Nc 1 Λ →
              pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c) →
            (∀ w : NonTreeLink4D Nc Nf,
              fineBlock4D hNf w.1.1 ∈ Λ → ¬ linkTouchesRegion hNf H_del w.1 →
                W_bg w = canonicalCoarseBg hNf Vc w) →
            (∀ w : NonTreeLink4D Nc Nf,
              fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ → ¬ linkTouchesRegion hNf H_del w.1 →
                frobNorm ((carrierOnto L (W_bg w)).1.1 -
                  (carrierOnto L (canonicalCoarseBg hNf Vc w)).1.1) ≤ 2 * r_ext) →
            Continuous (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg Vc) ∧
            ∀ u : FreeHoleNonTreeIn4D Nc Nf hNf Λ H_del,
              concentricBlockBall4D (fineBlock4D hNf u.1.1.1) (n_buf + 3) \ H_del ⊆ Λ →
              boxProbExpect (freeHoleBlockFibreDim L hNf Λ H_del) (-r_sf) r_sf
                  (freeHoleStapledChartNegLogDensity L hNf Λ H_del (a_ker * β) β W_bg Vc)
                  (fun x_f ↦ pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc u.1)
                    (liftFromCarrier L (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg)
                      (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1))) ≤
                C_eq * (1 + Real.log β) / β + C_bg * T_c + ε_fade := by
  obtain ⟨r_0_sc, hr0sc_pos, hr0sc_chart, _, hsc_thm⟩ :=
    freeHoleStapledChartNegLogDensity_midpoint_strong_convex_orp L
  obtain ⟨r_0_c, C_eq_vol, C_bg_vol, hr0c_pos, _, hCvol_pos, hfixed_thm⟩ :=
    freeHoleChart_canonicalBg_fixedVol_coord_sq_le_orp2b L ha_pos ha_max
  let d := L.repDim
  let m := blockFibreLieDim L
  let Hc := carrierRange L
  let hCl := isClosed_carrierRange L
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos L)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hcc_pos : 0 < cleanCollarPathRadius L := by
    let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
      (Classical.choose (exists_ball_subset_exp_lieTangent Hc hCl) / 2)
    have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
    have hr_b := cleanCollarChartRadius_pos L
    have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent Hc hCl)).1
    have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
    rw [hdef]; positivity
  set cap_sc : ℝ := sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ))
  have hcap_pos : 0 < cap_sc := div_pos hc_a_pos (by positivity)
  set r_m_0 : ℝ := min (min r_0_sc r_0_c) (min (1 / 400) (min (cap_sc / 40)
    (cleanCollarPathRadius L / 20)))
  have hrm0_pos : 0 < r_m_0 :=
    lt_min (lt_min hr0sc_pos hr0c_pos) (lt_min (by norm_num)
      (lt_min (div_pos hcap_pos (by norm_num)) (div_pos hcc_pos (by norm_num))))
  set r_sf : ℝ := r_m_0 / Real.sqrt (m : ℝ)
  have hrsf_pos : 0 < r_sf := div_pos hrm0_pos hsm_pos
  have hrm_eq : Real.sqrt (m : ℝ) * r_sf = r_m_0 := mul_div_cancel₀ r_m_0 hsm_pos.ne'
  have hm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (blockFibreLieDim_pos L)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm1
  have hrm_lt_chart : Real.sqrt (m : ℝ) * r_sf < haarChartRadius Hc hCl := by
    rw [hrm_eq]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr0sc_chart
  have hrm_400 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 400 := by
    rw [hrm_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrsf_le1 : r_sf ≤ 1 := by
    have : r_sf ≤ r_m_0 := div_le_self hrm0_pos.le hm_ge1
    have : r_m_0 ≤ 1 / 400 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  set r_ext_max : ℝ := cap_sc / 40
  have hrext_pos : 0 < r_ext_max := div_pos hcap_pos (by norm_num)
  set T_c_max : ℝ := (cap_sc / 4) ^ 2
  have hTcmax_pos : 0 < T_c_max := pow_pos (div_pos hcap_pos (by norm_num)) 2
  set c_κ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
  have hcκ_pos : 0 < c_κ := by dsimp [c_κ]; positivity
  set C_ℓ : ℝ := 54 * Real.sqrt (d : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  have hCℓ_pos : 0 < C_ℓ := by dsimp [C_ℓ]; have := cleanStapledKerCrossConst_pos L; positivity
  obtain ⟨hq_nn, hq_lt1, hq_bound⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  set q := annulusCleanContractionRatio L a_ker
  refine ⟨r_sf, r_ext_max, T_c_max, hrsf_pos, hrm_lt_chart, hrsf_le1, hrm_400,
    hrext_pos, hTcmax_pos, fun {ε_fade} hε_fade ↦ ?_⟩
  set K_fade : ℝ := (9 * (m : ℝ) / 4) * ((C_ℓ / c_κ) ^ 2) ^ 2 *
    (((49 * m : ℕ) : ℝ) * r_sf ^ 2)
  have hKf_pos : 0 < K_fade := by
    dsimp [K_fade]
    have : (0 : ℝ) < ((49 * m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by decide) (blockFibreLieDim_pos L))
    positivity
  obtain ⟨n_buf, hn_buf⟩ := exists_nat_quartic_geom_small_orp2b hq_nn hq_lt1 hKf_pos hε_fade
  let N_b : ℕ := (2 * (n_buf + 1) + 1) ^ 4
  set C_eq_max : ℝ := ∑ k ∈ Finset.range (N_b + 1), C_eq_vol k
  set C_bg_max : ℝ := ∑ k ∈ Finset.range (N_b + 1), C_bg_vol k
  have hCeqm_pos : 0 < C_eq_max := lt_of_lt_of_le (hCvol_pos 0).1
    (Finset.single_le_sum (fun k _ ↦ (hCvol_pos k).1.le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hCbgm_pos : 0 < C_bg_max := lt_of_lt_of_le (hCvol_pos 0).2
    (Finset.single_le_sum (fun k _ ↦ (hCvol_pos k).2.le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  set C_eq : ℝ := (9 * (m : ℝ) / 8) * (1 / c_κ + 2 * C_eq_max)
  set C_bg : ℝ := (9 * (m : ℝ) / 4) * C_bg_max
  refine ⟨n_buf, C_eq, C_bg, by dsimp [C_eq]; positivity, by dsimp [C_bg]; positivity, ?_⟩
  intro Nc Nf _ _ hNf Λ H_del W_bg Vc r_ext T_c β
    hrext_nn hrext_le hTc_nn hTc_le hβ1 hVc hW_in hW_col
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlt : -r_sf < r_sf := by linarith
  set a := a_ker * β
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ_pos.le
  set W_0 := canonicalCoarseBg hNf Vc
  set V_0 := nonTreeBgToGroupField L W_0
  set V_bg := nonTreeBgToGroupField L W_bg
  have hrm_sc : Real.sqrt (m : ℝ) * r_sf ≤ r_0_sc := by
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrm_c : Real.sqrt (m : ℝ) * r_sf ≤ r_0_c := by
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrm_cap : Real.sqrt (m : ℝ) * r_sf ≤ cap_sc / 40 := by
    rw [hrm_eq]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcc_cap : 15 * Real.sqrt (m : ℝ) * r_sf ≤ cleanCollarPathRadius L := by
    rw [mul_assoc, hrm_eq]
    have h20 : r_m_0 ≤ cleanCollarPathRadius L / 20 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hsqrt_Tc : Real.sqrt T_c ≤ cap_sc / 4 := by
    have h1 := Real.sqrt_le_sqrt hTc_le
    rwa [Real.sqrt_sq (div_nonneg hcap_pos.le (by norm_num))] at h1
  -- Plaquette and stapled-path bounds for V_bg on Λ
  have hstep1 : ∀ (y : Site4D Nf) (μ : Fin 4),
      siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y μ)) ≤ 1 := fun y μ ↦ by
    let q := (blockSiteEquiv hNf).symm y
    have hy : y = blockSite4D (Nf := Nf) q.1 q.2 := ((blockSiteEquiv hNf).apply_symm_apply y).symm
    rw [hy, fineBlock4D_blockSite4D]
    cases hq : q.2 μ
    · rw [shiftSite4D_blockSite4D_false_orp q.1 hq, fineBlock4D_blockSite4D, siteInfDist_self]
      omega
    · rw [shiftSite4D_blockSite4D_true_orp hNf q.1 hq, fineBlock4D_blockSite4D]
      exact siteInfDist_shiftSite4D_le_one q.1 μ
  obtain ⟨_, hplaq_ref, _⟩ := canonicalCoarseRefField_stapledPath_and_plaq_orp L hNf Vc
  have hplaq_0_on : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_0 p).1.1 - 1) ≤ 2 * Real.sqrt T_c := fun p hp_col ↦ by
    have hhol : plaquetteHolonomy4D V_0 p =
        carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p) := by
      unfold plaquetteHolonomy4D
      simp only [V_0, W_0, ← carrierOnto_canonicalCoarseRefField_eq_orp L hNf Vc, map_mul, map_inv]
    rw [hhol]
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
      (carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p))
    have hpd : (d : ℝ) - matrixPlaq L
        (carrierOnto L (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p)) ≤ T_c := by
      rw [← wilsonPlaq_eq_matrixPlaq L]
      have h1 : pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p) ≤ T_c :=
        (hplaq_ref p).trans (hVc _ hp_col)
      unfold pairDeficit at h1; rw [inv_one, one_mul] at h1; exact h1
    have hsq : frobNorm ((carrierOnto L
        (plaquetteHolonomy4D (canonicalCoarseRefField hNf Vc) p)).1.1 - 1) ^ 2 ≤
        (2 * Real.sqrt T_c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hTc_nn]; linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hlink_Vbg_col : ∀ e : Link4D Nf,
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → ¬ linkTouchesRegion hNf H_del e →
      frobNorm ((V_bg e).1.1 - (V_0 e).1.1) ≤ 2 * r_ext := fun e hcol2 hnot_t ↦ by
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · dsimp only [V_bg, V_0]; unfold nonTreeBgToGroupField extendTreeOne
      rw [dite_eq_left hnt, dite_eq_left hnt]
      exact hW_col ⟨e, hnt⟩ hcol2 hnot_t
    · dsimp only [V_bg, V_0]; unfold nonTreeBgToGroupField extendTreeOne
      rw [dite_eq_right hnt, dite_eq_right hnt, sub_self, frobNorm_zero]; positivity
  have hplaq_Vbg : ∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤
        2 * (4 * r_ext + Real.sqrt T_c) := fun p hp_not hp_col ↦ by
    obtain ⟨_, z_Λ, hz_Λ, hdz⟩ := Finset.mem_filter.mp hp_col
    have hp' := Finset.mem_compl.mp hp_not
    have hcol2_0 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_Λ, hz_Λ, by omega⟩
    have hcol2_1 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ regCollarBlocks Nc 2 Λ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_Λ, hz_Λ, by
        have hs := hstep1 p.1 p.2.1.1
        rw [siteInfDist_symm] at hs
        exact (siteInfDist_triangle _ (fineBlock4D hNf p.1) z_Λ).trans (by omega)⟩
    have hcol2_2 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ regCollarBlocks Nc 2 Λ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z_Λ, hz_Λ, by
        have hs := hstep1 p.1 p.2.1.2
        rw [siteInfDist_symm] at hs
        exact (siteInfDist_triangle _ (fineBlock4D hNf p.1) z_Λ).trans (by omega)⟩
    have ht0 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.1) := fun ht ↦ hp'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩)
    have ht1 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.1, p.2.1.2) := fun ht ↦ hp'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        ht.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩)
    have ht2 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.2, p.2.1.1) := fun ht ↦ hp'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
        rcases ht with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2).symm] at h
          exact Or.inr (Or.inr (Or.inr h))⟩)
    have ht3 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.2) := fun ht ↦ hp'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr (Or.inl h)))⟩)
    have hd_hol : frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - (plaquetteHolonomy4D V_0 p).1.1) ≤
        8 * r_ext := by
      unfold plaquetteHolonomy4D; dsimp only
      have m1 := carrier_mul_diff_frobNorm_le_orp2b L
        (V_bg (p.1, p.2.1.1) * V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        (V_0 (p.1, p.2.1.1) * V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (V_0 (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        ((V_bg (p.1, p.2.1.2))⁻¹) ((V_0 (p.1, p.2.1.2))⁻¹)
      have m2 := carrier_mul_diff_frobNorm_le_orp2b L
        (V_bg (p.1, p.2.1.1) * V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (V_0 (p.1, p.2.1.1) * V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        ((V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        ((V_0 (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
      have m3 := carrier_mul_diff_frobNorm_le_orp2b L
        (V_bg (p.1, p.2.1.1)) (V_0 (p.1, p.2.1.1))
        (V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      have hinv : ∀ e : Link4D Nf,
          frobNorm (((V_bg e)⁻¹.1.1) - ((V_0 e)⁻¹.1.1)) = frobNorm ((V_bg e).1.1 - (V_0 e).1.1) :=
        fun e ↦ carrierRange_inv_frobNorm_diff_eq_orp2b L (V_bg e) (V_0 e)
      rw [hinv] at m1 m2
      have hb0 := hlink_Vbg_col _ hcol2_0 ht0
      have hb1 := hlink_Vbg_col _ hcol2_1 ht1
      have hb2 := hlink_Vbg_col _ hcol2_2 ht2
      have hb3 := hlink_Vbg_col _ hcol2_0 ht3
      exact (m1.trans (add_le_add (m2.trans (add_le_add (m3.trans (add_le_add hb0 hb1)) hb2))
        hb3)).trans_eq (by ring)
    have hsp : (plaquetteHolonomy4D V_bg p).1.1 - 1 =
        ((plaquetteHolonomy4D V_bg p).1.1 - (plaquetteHolonomy4D V_0 p).1.1) +
        ((plaquetteHolonomy4D V_0 p).1.1 - 1) :=
      (sub_add_sub_cancel (plaquetteHolonomy4D V_bg p).1.1
        (plaquetteHolonomy4D V_0 p).1.1 1).symm
    rw [hsp]
    exact (frobNorm_add_le _ _).trans (by linarith only [hd_hol, hplaq_0_on p hp_col])
  have hstap_diff_10 : ∀ {Ua Ub : Link4D Nf → Hc} {ℓ : Link4D Nc} {B_l : ℝ}, 0 ≤ B_l →
      (∀ e : Link4D Nf,
        (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
        (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
          fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((Ua e).1.1 - (Ub e).1.1) ≤ B_l) →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((stapledPathHolonomy Ua ℓ η σ).1.1 - (stapledPathHolonomy Ub ℓ η σ).1.1) ≤
          10 * B_l := fun {Ua Ub ℓ B_l} hBl hlink η hη σ ↦ by
    have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    have hfwd_blk : ∀ (w : Site4D Nc),
        (w = ℓ.1 ∨ w = shiftSite4D ℓ.1 ℓ.2) →
        frobNorm ((fwdTransPath Ua (dblSite4D w) η σ).1.1 -
          (fwdTransPath Ub (dblSite4D w) η σ).1.1) ≤ 4 * B_l := fun w hw ↦ by
      let ζ0 : Fin 4 → Bool := fun _ ↦ false
      let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
      let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
      let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
      have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
        have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ1, ζ0, hne]
      have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
        have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ2, ζ1, ζ0, hne21, hne20]
      have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
        have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
        have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
        simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
      let y0 := dblSite4D (Nf := Nf) w
      let y1 := condStepSite y0 (σ 0) (η (σ 0))
      let y2 := condStepSite y1 (σ 1) (η (σ 1))
      let y3 := condStepSite y2 (σ 2) (η (σ 2))
      have hy0 : y0 = blockSite4D (Nf := Nf) w ζ0 := (blockSite4D_zeroParity w).symm
      have hy1 : y1 = blockSite4D (Nf := Nf) w ζ1 := by
        dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_orp w (fun _ ↦ rfl)
      have hy2 : y2 = blockSite4D (Nf := Nf) w ζ2 := by
        dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_orp w h1_ν
      have hy3 : y3 = blockSite4D (Nf := Nf) w ζ3 := by
        dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_orp w h2_ν
      have hcs : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool), (b = true → ζ ν = false) →
          frobNorm ((condStepHol Ua (blockSite4D w ζ) ν b).1.1 -
            (condStepHol Ub (blockSite4D w ζ) ν b).1.1) ≤ B_l := fun ζ ν b hb ↦ by
        cases hbv : b
        · simp only [condStepHol, Bool.cond_false, sub_self, frobNorm_zero]; exact hBl
        · simp only [condStepHol]
          refine hlink (blockSite4D w ζ, ν) (by rw [fineBlock4D_blockSite4D]; exact hw) ?_
          rw [shiftSite4D_blockSite4D_false_orp w (hb hbv), fineBlock4D_blockSite4D]; exact hw
      unfold fwdTransPath; dsimp only
      have m1 := carrier_mul_diff_frobNorm_le_orp2b L
        (condStepHol Ua y0 (σ 0) (η (σ 0)) * condStepHol Ua y1 (σ 1) (η (σ 1)) *
          condStepHol Ua y2 (σ 2) (η (σ 2)))
        (condStepHol Ub y0 (σ 0) (η (σ 0)) * condStepHol Ub y1 (σ 1) (η (σ 1)) *
          condStepHol Ub y2 (σ 2) (η (σ 2)))
        (condStepHol Ua y3 (σ 3) (η (σ 3))) (condStepHol Ub y3 (σ 3) (η (σ 3)))
      have m2 := carrier_mul_diff_frobNorm_le_orp2b L
        (condStepHol Ua y0 (σ 0) (η (σ 0)) * condStepHol Ua y1 (σ 1) (η (σ 1)))
        (condStepHol Ub y0 (σ 0) (η (σ 0)) * condStepHol Ub y1 (σ 1) (η (σ 1)))
        (condStepHol Ua y2 (σ 2) (η (σ 2))) (condStepHol Ub y2 (σ 2) (η (σ 2)))
      have m3 := carrier_mul_diff_frobNorm_le_orp2b L
        (condStepHol Ua y0 (σ 0) (η (σ 0))) (condStepHol Ub y0 (σ 0) (η (σ 0)))
        (condStepHol Ua y1 (σ 1) (η (σ 1))) (condStepHol Ub y1 (σ 1) (η (σ 1)))
      have c0 : frobNorm ((condStepHol Ua y0 (σ 0) (η (σ 0))).1.1 -
          (condStepHol Ub y0 (σ 0) (η (σ 0))).1.1) ≤ B_l := by
        rw [hy0]; exact hcs ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
      have c1 : frobNorm ((condStepHol Ua y1 (σ 1) (η (σ 1))).1.1 -
          (condStepHol Ub y1 (σ 1) (η (σ 1))).1.1) ≤ B_l := by
        rw [hy1]; exact hcs ζ1 (σ 1) (η (σ 1)) h1_ν
      have c2 : frobNorm ((condStepHol Ua y2 (σ 2) (η (σ 2))).1.1 -
          (condStepHol Ub y2 (σ 2) (η (σ 2))).1.1) ≤ B_l := by
        rw [hy2]; exact hcs ζ2 (σ 2) (η (σ 2)) h2_ν
      have c3 : frobNorm ((condStepHol Ua y3 (σ 3) (η (σ 3))).1.1 -
          (condStepHol Ub y3 (σ 3) (η (σ 3))).1.1) ≤ B_l := by
        rw [hy3]; exact hcs ζ3 (σ 3) (η (σ 3)) h3_ν
      dsimp only [y0, y1, y2, y3] at m1 m2 m3 c0 c1 c2 c3
      linarith
    have hlts : frobNorm ((longTwoStep Ua (blockSite4D ℓ.1 η) ℓ.2).1.1 -
        (longTwoStep Ub (blockSite4D ℓ.1 η) ℓ.2).1.1) ≤ 2 * B_l := by
      unfold longTwoStep
      have b1 : frobNorm ((Ua (blockSite4D ℓ.1 η, ℓ.2)).1.1 -
          (Ub (blockSite4D ℓ.1 η, ℓ.2)).1.1) ≤ B_l :=
        hlink _ (Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 η))
          (by rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hημ, fineBlock4D_blockSite4D]
              exact Or.inl rfl)
      have b2 : frobNorm ((Ua (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1 -
          (Ub (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1) ≤ B_l := by
        rw [shiftSite4D_blockSite4D_false_orp ℓ.1 hημ]
        exact hlink _ (Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 _))
          (by rw [shiftSite4D_blockSite4D_true_orp hNf ℓ.1 (Function.update_self ℓ.2 true η),
                fineBlock4D_blockSite4D]
              exact Or.inr rfl)
      exact (carrier_mul_diff_frobNorm_le_orp2b L
        (Ua _) (Ub _) (Ua _) (Ub _)).trans (by linarith)
    unfold stapledPathHolonomy
    have p1 := carrier_mul_diff_frobNorm_le_orp2b L
      (fwdTransPath Ua (dblSite4D ℓ.1) η σ * longTwoStep Ua (blockSite4D ℓ.1 η) ℓ.2)
      (fwdTransPath Ub (dblSite4D ℓ.1) η σ * longTwoStep Ub (blockSite4D ℓ.1 η) ℓ.2)
      ((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
      ((fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹)
    have p2 := carrier_mul_diff_frobNorm_le_orp2b L
      (fwdTransPath Ua (dblSite4D ℓ.1) η σ) (fwdTransPath Ub (dblSite4D ℓ.1) η σ)
      (longTwoStep Ua (blockSite4D ℓ.1 η) ℓ.2) (longTwoStep Ub (blockSite4D ℓ.1 η) ℓ.2)
    have hinv_f : frobNorm ((((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1) -
        (((fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹).1.1)) =
        frobNorm ((fwdTransPath Ua (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1 -
          (fwdTransPath Ub (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ).1.1) :=
      carrierRange_inv_frobNorm_diff_eq_orp2b L _ _
    rw [hinv_f] at p1
    linarith only [p1, p2, hfwd_blk ℓ.1 (Or.inl rfl), hlts,
      hfwd_blk (shiftSite4D ℓ.1 ℓ.2) (Or.inr rfl)]
  have halign_Vbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ \ regActiveCoarseLinks Nc H_del,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * (10 * r_ext) := fun ℓ hℓ η hη σ ↦ by
    obtain ⟨hℓ_Λ, hℓ_notH⟩ := Finset.mem_sdiff.mp hℓ
    have h1_notH : ℓ.1 ∉ H_del := fun h ↦
      hℓ_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
    have h2_notH : shiftSite4D ℓ.1 ℓ.2 ∉ H_del := fun h ↦
      hℓ_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
    have hends_col2 : ℓ.1 ∈ regCollarBlocks Nc 2 Λ ∧
        shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 2 Λ := by
      rcases (Finset.mem_filter.mp hℓ_Λ).2 with h1 | h2
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.1, h1, by simp [siteInfDist_self]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.1, h1, by
            rw [siteInfDist_symm]
            exact (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2).trans (by omega)⟩⟩
      · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSite4D ℓ.1 ℓ.2, h2, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h2, by simp [siteInfDist_self]⟩⟩
        exact (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2).trans (by omega)
    have hS0 : stapledPathHolonomy V_0 ℓ η σ = carrierOnto L (Vc ℓ) :=
      (canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1
    have hdiff := hstap_diff_10 (Ua := V_bg) (Ub := V_0) (ℓ := ℓ) (mul_nonneg zero_le_two hrext_nn)
      (fun e he1 he2 ↦ hlink_Vbg_col e
        (by rcases he1 with h | h <;> [rw [h]; rw [h]] <;> [exact hends_col2.1; exact hends_col2.2])
        (by rintro (ht | ht)
            · rcases he1 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]
            · rcases he2 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]))
      η hη σ
    rw [hS0] at hdiff
    have hSb_im : ((stapledPathHolonomy V_bg ℓ η σ)⁻¹).1.1 *
        (stapledPathHolonomy V_bg ℓ η σ).1.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (stapledPathHolonomy V_bg ℓ η σ).1)
    have heq : (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1 =
        ((stapledPathHolonomy V_bg ℓ η σ)⁻¹.1.1) *
          ((carrierOnto L (Vc ℓ)).1.1 - (stapledPathHolonomy V_bg ℓ η σ).1.1) := by
      change ((stapledPathHolonomy V_bg ℓ η σ)⁻¹).1.1 * (carrierOnto L (Vc ℓ)).1.1 - 1 = _
      rw [Matrix.mul_sub, hSb_im]
    rw [heq, frobNorm_unitary_mul_left, ← neg_sub (stapledPathHolonomy V_bg ℓ η σ).1.1,
      frobNorm_neg]
    linarith only [hdiff]
  have hcap_Vbg : 2 * Real.sqrt (m : ℝ) * r_sf + (4 * r_ext + Real.sqrt T_c) + 10 * r_ext ≤
      cap_sc := by
    have hre_cap : r_ext ≤ cap_sc / 40 := hrext_le
    linarith only [hre_cap, hrm_cap, hsqrt_Tc, hcap_pos]
  obtain ⟨hκ_pos, hHΛ_c, hHΛ_mc⟩ := hsc_thm hNf Λ H_del W_bg Vc ha_pos ha_max hβ_pos.le
    hrsf_pos.le (by positivity) (by positivity) hrm_sc hplaq_Vbg halign_Vbg hcap_Vbg
  refine ⟨hHΛ_c, fun u hu_ball ↦ ?_⟩
  set D_Λ := freeHoleBlockFibreDim L hNf Λ H_del
  set H_Λ := freeHoleStapledChartNegLogDensity L hNf Λ H_del a β W_bg Vc
  set κ := kappaStapledChart L a_ker β
  have hκ_ge : c_κ * β ≤ κ := by
    have hkr := (killingRatio_pos L).le
    dsimp [κ, c_κ]; unfold kappaStapledChart; linarith
  let z_u := fineBlock4D hNf u.1.1.1
  let Λ_sub := concentricBlockBall4D z_u (n_buf + 1) \ H_del
  have hsub : Λ_sub ⊆ Λ := fun w hw ↦ hu_ball (Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
      have hd := (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2
      dsimp only [z_u] at hd ⊢; omega⟩,
     (Finset.mem_sdiff.mp hw).2⟩)
  have hball2 : concentricBlockBall4D z_u (n_buf + 2) \ H_del ⊆ Λ := fun w hw ↦ hu_ball
    (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
      have hd := (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2
      dsimp only [z_u] at hd ⊢; omega⟩,
     (Finset.mem_sdiff.mp hw).2⟩)
  have hcol1_sub : regCollarBlocks Nc 1 Λ_sub ⊆ regCollarBlocks Nc 1 Λ := fun w hw ↦ by
    obtain ⟨_, z', hz', hdz⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, z', hsub hz', hdz⟩
  have hzu_sub : z_u ∈ Λ_sub := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z_u, by simp [siteInfDist_self]⟩,
     fun hH ↦ u.2.2 (Or.inl hH)⟩
  have hzu_top : z_u ∈ freeHoleShell4D_orp2b z_u (n_buf + 1) H_del (n_buf + 1) :=
    Finset.mem_sdiff.mpr ⟨by simp [annulusBlockShell4D, siteInfDist_self],
      fun hH ↦ u.2.2 (Or.inl hH)⟩
  set δ_fade : ℝ := (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_buf) *
    Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4) * r_sf
  -- Fixed-volume bound on Λ_sub around canonicalCoarseBg W_0
  have hcap_0 : 2 * Real.sqrt (m : ℝ) * r_sf + Real.sqrt T_c ≤ cap_sc := by
    linarith only [hrm_cap, hsqrt_Tc, hcap_pos]
  obtain ⟨hH0_sub_c, hH0_sub_sq⟩ := hfixed_thm hNf Λ_sub H_del Vc hrsf_pos hrsf_le1 hrm_c
    hTc_nn hβ1 hcap_0 (fun P_c hPc ↦ hVc P_c (hcol1_sub hPc))
  have hcard_sub_le : Λ_sub.card ≤ N_b :=
    (Finset.card_le_card Finset.sdiff_subset).trans
      (card_concentricBlockBall4D_le_orp2b z_u (n_buf + 1))
  have hCeq_le : C_eq_vol Λ_sub.card ≤ C_eq_max := Finset.single_le_sum
    (fun k _ ↦ (hCvol_pos k).1.le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_sub_le))
  have hCbg_le : C_bg_vol Λ_sub.card ≤ C_bg_max := Finset.single_le_sum
    (fun k _ ↦ (hCvol_pos k).2.le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_sub_le))
  obtain ⟨_, _, hH0_sub_mc⟩ := hsc_thm hNf Λ_sub H_del W_0 Vc ha_pos ha_max hβ_pos.le
    hrsf_pos.le (Real.sqrt_nonneg _) le_rfl hrm_sc
    (fun p _ hp ↦ hplaq_0_on p (hcol1_sub hp))
    (fun ℓ _ η hη σ ↦ by
      rw [(canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1, inv_mul_cancel]
      have h1 : ((1 : Hc).1.1 : Matrix (Fin d) (Fin d) ℂ) - 1 = 0 := sub_self 1
      rw [h1, frobNorm_zero]; norm_num)
    (by rwa [add_zero])
  -- Coordinate-by-coordinate second moment bound for r : Fin m on u
  have hcoord_r : ∀ r : Fin m,
      boxProbExpect D_Λ (-r_sf) r_sf H_Λ
        (fun x_f ↦ (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2) ≤
      (1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β + 2 * C_bg_max * T_c +
        2 * δ_fade ^ 2 := fun r ↦ by
    set j_Λ := freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r)
    set j_sub := freeHoleCoordPairEquiv_orp2b L hNf Λ_sub H_del (⟨u.1, hzu_sub, u.2.2⟩, r)
    let D_sh := freeHoleShellDim4D_orp2b L hNf z_u (n_buf + 1) H_del
    let e_b := freeHoleBallEquivFlatDim_orp2b L hNf z_u (n_buf + 1) H_del
    set j_in : Fin (D_sh (n_buf + 1)) :=
      freeHoleCoordPairEquiv_orp2b L hNf (freeHoleShell4D_orp2b z_u (n_buf + 1) H_del (n_buf + 1))
        H_del (⟨u.1, hzu_top, u.2.2⟩, r)
    have he_b_eq : e_b j_sub = Fin.castAdd (flatDim D_sh n_buf) j_in := by
      dsimp only [e_b, Λ_sub, freeHoleBallEquivFlatDim_orp2b, j_sub, j_in]
      rw [Equiv.trans_apply,
        (freeHoleCoordPairEquiv_orp2b L hNf (concentricBlockBall4D z_u (n_buf + 1) \ H_del)
          H_del).symm_apply_apply]
      dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        freeHoleOuterPairToFlatEquiv_orp2b]
      change finSumFinEquiv
        (((freeHoleCoordPairEquiv_orp2b L hNf
            (freeHoleShell4D_orp2b z_u (n_buf + 1) H_del (n_buf + 1)) H_del).sumCongr _)
          (Equiv.sumProdDistrib _ _ _
            (freeHoleUnionSplitEquiv_orp2b hNf _ _ H_del
              ⟨u.1, (freeHoleOuterShells4D_top_orp2b z_u (n_buf + 1) H_del).symm ▸ hzu_sub,
                u.2.2⟩, r))) = _
      unfold freeHoleUnionSplitEquiv_orp2b; dsimp only [Equiv.coe_fn_mk]
      rw [dite_eq_left hzu_top]; rfl
    have hhead_j : ∀ x_s : Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ,
        flatHead D_sh (n_buf + 1) (fun k ↦ x_s (e_b.symm k)) j_in = x_s j_sub := fun x_s ↦ by
      change x_s (e_b.symm (Fin.castAdd (flatDim D_sh n_buf) j_in)) = x_s j_sub
      rw [← he_b_eq, e_b.symm_apply_apply]
    have hxj_lip : ∀ x y : Fin D_Λ → ℝ,
        (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, y k ∈ Set.Icc (-r_sf) r_sf) →
        |x j_Λ - y j_Λ| ≤ (1 : ℝ) * Real.sqrt (∑ k : Fin D_Λ, (x k - y k) ^ 2) := fun x y _ _ ↦ by
      rw [one_mul, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k : Fin D_Λ ↦ (x k - y k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j_Λ))
    have hvar := boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos zero_le_one
      hHΛ_c (continuous_apply j_Λ) hHΛ_mc hxj_lip
    rw [one_pow] at hvar
    set H_0_sub := freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β W_0 Vc
    set μ₀ : ℝ := boxProbExpect (freeHoleBlockFibreDim L hNf Λ_sub H_del) (-r_sf) r_sf
      H_0_sub (fun x_s ↦ x_s j_sub)
    have hμ₀_sq : μ₀ ^ 2 ≤ C_eq_max * (1 + Real.log β) / β + C_bg_max * T_c := by
      have hvar0 := boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos zero_le_one
        hH0_sub_c (continuous_apply j_sub) hH0_sub_mc (fun x y _ _ ↦ by
          rw [one_mul, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ (x k - y k) ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j_sub)))
      have hsq0 := hH0_sub_sq j_sub
      have h0_le : μ₀ ^ 2 ≤ boxProbExpect (freeHoleBlockFibreDim L hNf Λ_sub H_del) (-r_sf) r_sf
          H_0_sub (fun x_s ↦ (x_s j_sub) ^ 2) := by
        have hlin_c : Continuous (fun x_s : Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ ↦
            (2 * μ₀) * x_s j_sub) := continuous_const.mul (continuous_apply j_sub)
        have hcst_c : Continuous (fun _ : Fin (freeHoleBlockFibreDim L hNf Λ_sub H_del) → ℝ ↦
            -μ₀ ^ 2) := continuous_const
        have hm := boxProbExpect_mono (φ := fun x_s ↦ (2 * μ₀) * x_s j_sub + (-μ₀ ^ 2))
          (ψ := fun x_s ↦ (x_s j_sub) ^ 2) hlt hH0_sub_c
          (Continuous.add (f := fun x_s ↦ (2 * μ₀) * x_s j_sub) (g := fun _ ↦ -μ₀ ^ 2)
            hlin_c hcst_c)
          ((continuous_apply j_sub).pow 2)
          (fun x_s _ ↦ by
            nlinarith only [sq_nonneg (x_s j_sub - μ₀)])
        rw [boxProbExpect_add hH0_sub_c hlin_c hcst_c,
          boxProbExpect_const_mul hH0_sub_c (continuous_apply j_sub) (2 * μ₀),
          boxProbExpect_const hlt hH0_sub_c] at hm
        dsimp only [μ₀] at hm
        have hsq_id : 2 * boxProbExpect _ (-r_sf) r_sf H_0_sub (fun x_s ↦ x_s j_sub) *
              boxProbExpect _ (-r_sf) r_sf H_0_sub (fun x_s ↦ x_s j_sub) +
            -(boxProbExpect _ (-r_sf) r_sf H_0_sub (fun x_s ↦ x_s j_sub)) ^ 2 =
            (boxProbExpect _ (-r_sf) r_sf H_0_sub (fun x_s ↦ x_s j_sub)) ^ 2 := by ring
        rwa [hsq_id] at hm
      have hlog_nn : 0 ≤ (1 + Real.log β) / β :=
        div_nonneg (by have hrl := Real.log_nonneg hβ1; linarith only [hrl]) hβ_pos.le
      have h1 := mul_le_mul_of_nonneg_right hCeq_le hlog_nn
      have h2 := mul_le_mul_of_nonneg_right hCbg_le hTc_nn
      have hrw1 : C_eq_vol Λ_sub.card * (1 + Real.log β) / β =
          C_eq_vol Λ_sub.card * ((1 + Real.log β) / β) := mul_div_assoc _ _ _
      have hrw2 : C_eq_max * (1 + Real.log β) / β =
          C_eq_max * ((1 + Real.log β) / β) := mul_div_assoc _ _ _
      linarith only [h0_le, hsq0, h1, h2, hrw1, hrw2]
    -- Conditional fading bound on Λ_sub for sgn ∈ {1, -1}
    have hcond_pm : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∀ y_r : Fin (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) → ℝ,
          (∀ k, y_r k ∈ Set.Icc (-r_sf) r_sf) →
          Continuous (freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β
            (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc) ∧
          boxProbExpect (freeHoleBlockFibreDim L hNf Λ_sub H_del) (-r_sf) r_sf
            (freeHoleStapledChartNegLogDensity L hNf Λ_sub H_del a β
              (freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r) Vc)
            (fun x_s ↦ sgn * x_s j_sub) ≤ |μ₀| + δ_fade := fun sgn hsgn y_r hy_r ↦ by
      let W₁ := freeHoleShiftedBg_orp2b L hNf (Λ \ Λ_sub) H_del W_bg y_r
      set V₁ := nonTreeBgToGroupField L W₁
      -- Convexity of H₁ on Λ_sub (every link in regCollarBlocks Nc 2 Λ_sub \ H_del is in Λ!)
      have hlink_V1 : ∀ e : Link4D Nf,
          siteInfDist z_u (fineBlock4D hNf e.1) ≤ n_buf + 3 → ¬ linkTouchesRegion hNf H_del e →
          frobNorm ((V₁ e).1.1 - (V_0 e).1.1) ≤ (3 / 2 : ℝ) * (Real.sqrt (m : ℝ) * r_sf) :=
        fun e hdist hnot_t ↦ by
          dsimp only [V₁, W₁]; rw [nonTreeBgToGroupField_freeHoleShiftedBg_eq_orp2b]
          have hnotH : fineBlock4D hNf e.1 ∉ H_del := fun hH ↦ hnot_t (Or.inl hH)
          have hin_Λ : fineBlock4D hNf e.1 ∈ Λ := hu_ball
            (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩, hnotH⟩)
          by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · have hbg_e : nonTreeBgToGroupField L W_bg e = V_0 e := by
              dsimp only [V_0]; unfold nonTreeBgToGroupField extendTreeOne
              rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only; rw [hW_in ⟨e, hnt⟩ hin_Λ hnot_t]
            unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
            rw [dite_eq_left hnt, hbg_e]
            set v_r := embedFreeHoleToGlobalVec L hNf (Λ \ Λ_sub) H_del y_r
            have hm_u : ((V_0 e * expEucl Hc hCl (WithLp.toLp 2 (coordBlockSlice v_r
                  (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩)))).1.1 - (V_0 e).1.1) =
                (V_0 e).1.1 * ((expEucl Hc hCl (WithLp.toLp 2 (coordBlockSlice v_r
                  (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩)))).1.1 - 1) := by
              change (V_0 e).1.1 * _ - (V_0 e).1.1 = _; rw [Matrix.mul_sub, Matrix.mul_one]
            rw [hm_u, frobNorm_unitary_mul_left]
            have hbox_r := (embedFreeHoleToGlobalVec_laws_orp L hNf (Λ \ Λ_sub) H_del).2.2.2.1
              hrsf_pos.le y_r hy_r
            have hn_le : ‖WithLp.toLp 2 (coordBlockSlice v_r
                (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩))‖ ≤ Real.sqrt (m : ℝ) * r_sf := by
              have hsq : ‖WithLp.toLp 2 (coordBlockSlice v_r
                  (nonTreeIndexEquiv Nc Nf ⟨e, hnt⟩))‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
                refine (Finset.sum_le_sum fun r' _ ↦
                  sq_le_sq' (hbox_r _).1 (hbox_r _).2).trans_eq ?_
                simp [Finset.sum_const, nsmul_eq_mul, m]
              exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
            exact (expEucl_sub_one_le _ _ (hn_le.trans (hrm_400.trans (by norm_num)))).trans
              (mul_le_mul_of_nonneg_left hn_le (by positivity))
          · dsimp only [V_0]; unfold blockFibreGroupField blockFibreEuclField extendTreeZero
              nonTreeBgToGroupField extendTreeOne
            simp only [hnt, ↓reduceDIte, expEucl_zero, mul_one, sub_self, frobNorm_zero]
            positivity
      have hplaq_V1 : ∀ p ∈ (plaqTouchesRegion hNf H_del)ᶜ,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ_sub →
          frobNorm ((plaquetteHolonomy4D V₁ p).1.1 - 1) ≤
            2 * (3 * (Real.sqrt (m : ℝ) * r_sf) + Real.sqrt T_c) := fun p hp_not hp_col ↦ by
        obtain ⟨_, z', hz', hdz⟩ := Finset.mem_filter.mp hp_col
        rw [siteInfDist_symm] at hdz
        have hz'_d : siteInfDist z_u z' ≤ n_buf + 1 :=
          (Finset.mem_filter.mp (Finset.sdiff_subset hz')).2
        have hd0 : siteInfDist z_u (fineBlock4D hNf p.1) ≤ n_buf + 2 :=
          (siteInfDist_triangle z_u z' _).trans (by omega)
        have hd1 : siteInfDist z_u (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ n_buf + 3 :=
          (siteInfDist_triangle z_u (fineBlock4D hNf p.1) _).trans
            (by have := hstep1 p.1 p.2.1.1; omega)
        have hd2 : siteInfDist z_u (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ n_buf + 3 :=
          (siteInfDist_triangle z_u (fineBlock4D hNf p.1) _).trans
            (by have := hstep1 p.1 p.2.1.2; omega)
        have hp' := Finset.mem_compl.mp hp_not
        have ht0 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.1) := fun ht ↦ hp'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩)
        have ht1 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.1, p.2.1.2) := fun ht ↦ hp'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            ht.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩)
        have ht2 : ¬ linkTouchesRegion hNf H_del (shiftSite4D p.1 p.2.1.2, p.2.1.1) := fun ht ↦ hp'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
            rcases ht with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2).symm] at h
              exact Or.inr (Or.inr (Or.inr h))⟩)
        have ht3 : ¬ linkTouchesRegion hNf H_del (p.1, p.2.1.2) := fun ht ↦ hp'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            ht.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr (Or.inl h)))⟩)
        have hd_hol : frobNorm ((plaquetteHolonomy4D V₁ p).1.1 - (plaquetteHolonomy4D V_0 p).1.1) ≤
            6 * (Real.sqrt (m : ℝ) * r_sf) := by
          unfold plaquetteHolonomy4D; dsimp only
          have m1 := carrier_mul_diff_frobNorm_le_orp2b L
            (V₁ (p.1, p.2.1.1) * V₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
              (V₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
            (V_0 (p.1, p.2.1.1) * V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
              (V_0 (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
            ((V₁ (p.1, p.2.1.2))⁻¹) ((V_0 (p.1, p.2.1.2))⁻¹)
          have m2 := carrier_mul_diff_frobNorm_le_orp2b L
            (V₁ (p.1, p.2.1.1) * V₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
            (V_0 (p.1, p.2.1.1) * V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2))
            ((V₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
            ((V_0 (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
          have m3 := carrier_mul_diff_frobNorm_le_orp2b L
            (V₁ (p.1, p.2.1.1)) (V_0 (p.1, p.2.1.1))
            (V₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
            (V_0 (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          have hinv : ∀ e : Link4D Nf,
              frobNorm (((V₁ e)⁻¹.1.1) - ((V_0 e)⁻¹.1.1)) = frobNorm ((V₁ e).1.1 - (V_0 e).1.1) :=
            fun e ↦ carrierRange_inv_frobNorm_diff_eq_orp2b L (V₁ e) (V_0 e)
          rw [hinv] at m1 m2
          have hl0 := hlink_V1 (p.1, p.2.1.1) (by dsimp only; omega) ht0
          have hl1 := hlink_V1 (shiftSite4D p.1 p.2.1.1, p.2.1.2) hd1 ht1
          have hl2 := hlink_V1 (shiftSite4D p.1 p.2.1.2, p.2.1.1) hd2 ht2
          have hl3 := hlink_V1 (p.1, p.2.1.2) (by dsimp only; omega) ht3
          exact (m1.trans (add_le_add (m2.trans (add_le_add (m3.trans (add_le_add hl0 hl1)) hl2))
            hl3)).trans_eq (by ring)
        have hsp : (plaquetteHolonomy4D V₁ p).1.1 - 1 =
            ((plaquetteHolonomy4D V₁ p).1.1 - (plaquetteHolonomy4D V_0 p).1.1) +
            ((plaquetteHolonomy4D V_0 p).1.1 - 1) :=
          (sub_add_sub_cancel (plaquetteHolonomy4D V₁ p).1.1
            (plaquetteHolonomy4D V_0 p).1.1 1).symm
        rw [hsp]
        exact (frobNorm_add_le _ _).trans
          (by linarith only [hd_hol, hplaq_0_on p (hcol1_sub hp_col)])
      have halign_V1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ_sub \ regActiveCoarseLinks Nc H_del,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy V₁ ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1) ≤
              2 * ((15 / 2 : ℝ) * (Real.sqrt (m : ℝ) * r_sf)) := fun ℓ hℓ η hη σ ↦ by
        obtain ⟨hℓ_s, hℓ_notH⟩ := Finset.mem_sdiff.mp hℓ
        have h1_notH : ℓ.1 ∉ H_del := fun h ↦
          hℓ_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h⟩)
        have h2_notH : shiftSite4D ℓ.1 ℓ.2 ∉ H_del := fun h ↦
          hℓ_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inr h⟩)
        have hends_d : siteInfDist z_u ℓ.1 ≤ n_buf + 3 ∧
            siteInfDist z_u (shiftSite4D ℓ.1 ℓ.2) ≤ n_buf + 3 := by
          rcases (Finset.mem_filter.mp hℓ_s).2 with h1 | h2
          · have hd1 : siteInfDist z_u ℓ.1 ≤ n_buf + 1 :=
              (Finset.mem_filter.mp (Finset.sdiff_subset h1)).2
            exact ⟨by omega, (siteInfDist_triangle z_u ℓ.1 _).trans
              (add_le_add hd1 (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2)) |>.trans (by omega)⟩
          · have hd2 : siteInfDist z_u (shiftSite4D ℓ.1 ℓ.2) ≤ n_buf + 1 :=
              (Finset.mem_filter.mp (Finset.sdiff_subset h2)).2
            refine ⟨(siteInfDist_triangle z_u (shiftSite4D ℓ.1 ℓ.2) ℓ.1).trans ?_, by omega⟩
            rw [siteInfDist_symm (shiftSite4D ℓ.1 ℓ.2) ℓ.1]
            exact (add_le_add hd2 (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2)).trans (by omega)
        have hS0 : stapledPathHolonomy V_0 ℓ η σ = carrierOnto L (Vc ℓ) :=
          (canonicalCoarseBg_stapledPathHolonomy_eq L hNf Vc ℓ hη σ).1
        have hdiff := hstap_diff_10 (Ua := V₁) (Ub := V_0) (ℓ := ℓ) (by positivity)
          (fun e he1 he2 ↦ hlink_V1 e
            (by rcases he1 with h | h <;> [rw [h]; rw [h]] <;> [exact hends_d.1; exact hends_d.2])
            (by rintro (ht | ht)
                · rcases he1 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]
                · rcases he2 with h | h <;> rw [h] at ht <;> [exact h1_notH ht; exact h2_notH ht]))
          η hη σ
        rw [hS0] at hdiff
        have hS1_im : ((stapledPathHolonomy V₁ ℓ η σ)⁻¹).1.1 *
            (stapledPathHolonomy V₁ ℓ η σ).1.1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel (stapledPathHolonomy V₁ ℓ η σ).1)
        have heq : (((stapledPathHolonomy V₁ ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1 =
            ((stapledPathHolonomy V₁ ℓ η σ)⁻¹.1.1) *
              ((carrierOnto L (Vc ℓ)).1.1 - (stapledPathHolonomy V₁ ℓ η σ).1.1) := by
          change ((stapledPathHolonomy V₁ ℓ η σ)⁻¹).1.1 * (carrierOnto L (Vc ℓ)).1.1 - 1 = _
          rw [Matrix.mul_sub, hS1_im]
        rw [heq, frobNorm_unitary_mul_left, ← neg_sub (stapledPathHolonomy V₁ ℓ η σ).1.1,
          frobNorm_neg]
        linarith only [hdiff]
      have hcap_V1 : 2 * Real.sqrt (m : ℝ) * r_sf +
          (3 * (Real.sqrt (m : ℝ) * r_sf) + Real.sqrt T_c) +
          (15 / 2 : ℝ) * (Real.sqrt (m : ℝ) * r_sf) ≤ cap_sc := by
        linarith only [hrm_cap, hsqrt_Tc, hcap_pos]
      obtain ⟨_, hH1_sub_c, hH1_sub_mc⟩ := hsc_thm hNf Λ_sub H_del W₁ Vc ha_pos ha_max hβ_pos.le
        hrsf_pos.le (by positivity) (by positivity) hrm_sc hplaq_V1 halign_V1 hcap_V1
      refine ⟨hH1_sub_c, ?_⟩
      -- Apply flat-layered fading between W₁ and W_0 on Λ_sub
      obtain ⟨hJ1_eq, hA1_eq, hB_lip⟩ := freeHoleOuterPot_subRegion_crossLip_le_orp2b L hNf Λ H_del
        z_u n_buf hball2 ha_nn hβ_pos.le hrsf_pos.le hcc_cap W_bg Vc hW_in y_r hy_r
      let A₀ := freeHoleLayerCoupling_orp2b L hNf z_u (n_buf + 1) H_del a β W_0 Vc
      let J₀ := freeHoleInnerPot_orp2b L hNf z_u (n_buf + 1) H_del a β W_0 Vc
      let B₁ := freeHoleOuterPot_orp2b L hNf z_u (n_buf + 1) H_del a β W₁ Vc
      let B₀ := freeHoleOuterPot_orp2b L hNf z_u (n_buf + 1) H_del a β W_0 Vc
      obtain ⟨hB0_c, hJ0_c, hA0_c⟩ :=
        continuous_freeHoleLayeredPots_orp2b L hNf z_u n_buf H_del a β W_0 Vc
      have hB1_c : Continuous B₁ :=
        (continuous_freeHoleLayeredPots_orp2b L hNf z_u n_buf H_del a β W₁ Vc).1
      have hlay1_eq : ∀ z : Fin (flatDim D_sh (n_buf + 1)) → ℝ,
          flatLayeredDensity D_sh
              (freeHoleLayerCoupling_orp2b L hNf z_u (n_buf + 1) H_del a β W₁ Vc)
              (fun _ ↦ B₁) (n_buf + 1) 0 z =
            flatLayeredDensity D_sh A₀ (fun _ ↦ B₁) (n_buf + 1) 0 z := fun z ↦ by
        rw [flatLayeredDensity_eq_sum_layers_orp2b, flatLayeredDensity_eq_sum_layers_orp2b]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
        dsimp only [A₀]
        rw [hA1_eq k (Finset.mem_range.mp hk)]
      have hflat0 : FlatChainConvex D_sh (-r_sf) r_sf κ A₀ (fun _ ↦ B₀) 0 (n_buf + 1) J₀ := by
        intro z₁ z₂ hz₁ hz₂
        have h1 := hH0_sub_mc (fun i ↦ z₁ (e_b i)) (fun i ↦ z₂ (e_b i))
          (fun i ↦ hz₁ (e_b i)) (fun i ↦ hz₂ (e_b i))
        have hmid_e : (fun i ↦ (z₁ (e_b i) + z₂ (e_b i)) / 2) =
            fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e_b i)) := rfl
        rw [hmid_e] at h1
        dsimp only [H_0_sub, Λ_sub, e_b] at h1
        rw [freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W_0 Vc (fun j ↦ (z₁ j + z₂ j) / 2),
          freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W_0 Vc z₁,
          freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W_0 Vc z₂] at h1
        have hnorm_e : (∑ i, (z₁ (e_b i) - z₂ (e_b i)) ^ 2) = ∑ j, (z₁ j - z₂ j) ^ 2 :=
          Equiv.sum_comp e_b (fun j ↦ (z₁ j - z₂ j) ^ 2)
        rw [hnorm_e] at h1; dsimp only [J₀, A₀, B₀] at h1 ⊢; linarith only [h1]
      have hflat1 : FlatChainConvex D_sh (-r_sf) r_sf κ A₀ (fun _ ↦ B₁) 0 (n_buf + 1) J₀ := by
        intro z₁ z₂ hz₁ hz₂
        have h1 := hH1_sub_mc (fun i ↦ z₁ (e_b i)) (fun i ↦ z₂ (e_b i))
          (fun i ↦ hz₁ (e_b i)) (fun i ↦ hz₂ (e_b i))
        have hmid_e : (fun i ↦ (z₁ (e_b i) + z₂ (e_b i)) / 2) =
            fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e_b i)) := rfl
        rw [hmid_e] at h1
        dsimp only [Λ_sub, e_b] at h1
        rw [freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W₁ Vc (fun j ↦ (z₁ j + z₂ j) / 2),
          freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W₁ Vc z₁,
          freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u (n_buf + 1) H_del
            a β W₁ Vc z₂] at h1
        rw [hJ1_eq, hlay1_eq, hlay1_eq, hlay1_eq] at h1
        have hnorm_e : (∑ i, (z₁ (e_b i) - z₂ (e_b i)) ^ 2) = ∑ j, (z₁ j - z₂ j) ^ 2 :=
          Equiv.sum_comp e_b (fun j ↦ (z₁ j - z₂ j) ^ 2)
        rw [hnorm_e] at h1; dsimp only [J₀, A₀, B₁] at h1 ⊢; linarith only [h1]
      set ℓ_c := annulusCleanCrossConst L a β
      have hℓ_nn : 0 ≤ ℓ_c := by
        dsimp [ℓ_c]; unfold annulusCleanCrossConst
        have := (cleanStapledKerCrossConst_pos L).le; positivity
      set lam := ℓ_c * Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4) * r_sf
      have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
      have hX : ∀ k < n_buf + 1, ∀ y y' : Fin (D_sh (k + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          ∀ x x' : Fin (D_sh k) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |(A₀ k y' x - A₀ k y x) - (A₀ k y' x' - A₀ k y x')| ≤
            ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
        fun k hk y y' hy hy' x x' hx hx' ↦
          freeHoleLayerCoupling_canonicalBg_crossLip_le_orp2b L hNf z_u (n_buf + 1) H_del
            ha_nn hβ_pos.le hcc_cap W_0 Vc (fun _ _ _ ↦ rfl) hk y y' hy hy' x x' hx hx'
      let G_in : (Fin (D_sh (n_buf + 1)) → ℝ) → ℝ := fun x_in ↦ sgn * x_in j_in
      have hG_c : Continuous G_in := continuous_const.mul (continuous_apply j_in)
      have hG_lip : ∀ x y : Fin (D_sh (n_buf + 1)) → ℝ,
          (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, y k ∈ Set.Icc (-r_sf) r_sf) →
          |G_in x - G_in y| ≤ (1 : ℝ) * Real.sqrt (∑ k, (x k - y k) ^ 2) := fun x y _ _ ↦ by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hrw : G_in x - G_in y = sgn * (x j_in - y j_in) := by dsimp [G_in]; ring
        rw [hrw, abs_mul, hs1, one_mul, one_mul, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ (x k - y k) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j_in))
      have hresp := boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
        hlt hκ_pos hℓ_nn hlam_nn zero_le_one n_buf hA0_c hX hB0_c hB1_c hB_lip hflat0 hflat1
        hJ0_c hG_c hG_lip
      rw [one_mul] at hresp
      -- Connect flat-layered boxProbExpect to Λ_sub boxProbExpect for W₁ and W_0
      have hrw1 := boxProbExpect_reindex_eq_of_add_const_orp2b hlt e_b hH1_sub_c
        (fun x_s ↦ sgn * x_s j_sub)
        (fun z ↦ G_in (flatHead D_sh (n_buf + 1) z))
        (hG_c.comp (continuous_flatHead D_sh (n_buf + 1)))
        (fun x_s ↦ by dsimp only [G_in]; rw [hhead_j x_s])
        (freeHoleExtConst_orp2b L hNf z_u (n_buf + 1) H_del a β W₁ Vc)
        (fun z ↦ J₀ (flatHead D_sh (n_buf + 1) z) +
          flatLayeredDensity D_sh A₀ (fun _ ↦ B₁) (n_buf + 1) 0 z)
        (fun z ↦ by
          have hd := freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u
            (n_buf + 1) H_del a β W₁ Vc z
          dsimp only at hd; rw [hJ1_eq, hlay1_eq] at hd
          dsimp only [J₀, A₀, B₁] at hd ⊢; linarith only [hd])
      have hrw0 := boxProbExpect_reindex_eq_of_add_const_orp2b hlt e_b hH0_sub_c
        (fun x_s ↦ sgn * x_s j_sub)
        (fun z ↦ G_in (flatHead D_sh (n_buf + 1) z))
        (hG_c.comp (continuous_flatHead D_sh (n_buf + 1)))
        (fun x_s ↦ by dsimp only [G_in]; rw [hhead_j x_s])
        (freeHoleExtConst_orp2b L hNf z_u (n_buf + 1) H_del a β W_0 Vc)
        (fun z ↦ J₀ (flatHead D_sh (n_buf + 1) z) +
          flatLayeredDensity D_sh A₀ (fun _ ↦ B₀) (n_buf + 1) 0 z)
        (fun z ↦ by
          have hd := freeHoleStapledChartNegLogDensity_ball_eq_flatLayered_orp2b L hNf z_u
            (n_buf + 1) H_del a β W_0 Vc z
          dsimp only [J₀, A₀, B₀] at hd ⊢; linarith only [hd])
      rw [← hrw1, ← hrw0] at hresp
      have h0_sgn : boxProbExpect (freeHoleBlockFibreDim L hNf Λ_sub H_del) (-r_sf) r_sf
          H_0_sub (fun x_s ↦ sgn * x_s j_sub) ≤ |μ₀| := by
        rw [boxProbExpect_const_mul hH0_sub_c (continuous_apply j_sub) sgn]
        change sgn * μ₀ ≤ |μ₀|
        rcases hsgn with rfl | rfl
        · rw [one_mul]; exact le_abs_self μ₀
        · rw [neg_one_mul]; exact neg_le_abs μ₀
      have hslope_le : chainSlopeConst κ ℓ_c lam n_buf / κ ≤ δ_fade := by
        unfold chainSlopeConst
        have hℓ_ub : ℓ_c ≤ C_ℓ * β := by
          dsimp [ℓ_c, C_ℓ, a, d]; unfold annulusCleanCrossConst; linarith
        have h2 : ℓ_c / κ ≤ C_ℓ / c_κ := by
          rw [div_le_div_iff₀ hκ_pos hcκ_pos]
          have h1 := mul_le_mul_of_nonneg_right hℓ_ub hcκ_pos.le
          have h3 := mul_le_mul_of_nonneg_left hκ_ge hCℓ_pos.le
          linarith only [h1, h3]
        have h3 : (ℓ_c / κ) ^ 2 ≤ (C_ℓ / c_κ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hℓ_nn hκ_pos.le) h2 2
        have h4 : Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_buf) ≤ Real.sqrt (q ^ n_buf) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (hq_bound hβ_pos.le) n_buf)
        calc ℓ_c * lam / κ * Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_buf) / κ
            = (ℓ_c / κ) ^ 2 * Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n_buf) *
                (Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4) * r_sf) := by
                dsimp [lam]; field_simp [hκ_pos.ne']
          _ ≤ (C_ℓ / c_κ) ^ 2 * Real.sqrt (q ^ n_buf) *
                (Real.sqrt (((49 * m : ℕ) : ℝ) * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4) * r_sf) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (sq_nonneg _)) (by positivity)
          _ = δ_fade := by dsimp [δ_fade]; ring
      have hr2 := (abs_le.mp hresp).2
      linarith only [hr2, h0_sgn, hslope_le]
    -- Apply Fubini marginal reduction from Λ_sub to Λ for sgn = 1 and sgn = -1
    have hmarg_pos := freeHoleStapledChart_subRegion_marginal_expect_le_orp2b
      (φ := fun x_s ↦ (1 : ℝ) * x_s j_sub) L hNf hsub H_del hrsf_pos W_bg Vc hHΛ_c
      (continuous_const.mul (continuous_apply j_sub)) (hcond_pm 1 (Or.inl rfl))
    have hmarg_neg := freeHoleStapledChart_subRegion_marginal_expect_le_orp2b
      (φ := fun x_s ↦ (-1 : ℝ) * x_s j_sub) L hNf hsub H_del hrsf_pos W_bg Vc hHΛ_c
      (continuous_const.mul (continuous_apply j_sub)) (hcond_pm (-1) (Or.inr rfl))
    dsimp only at hmarg_pos hmarg_neg
    let e_sub := freeHoleSubRegionCoordEquiv_orp2b L hNf hsub H_del
    have hproj_eq : e_sub.symm (Fin.castAdd
        (freeHoleBlockFibreDim L hNf (Λ \ Λ_sub) H_del) j_sub) = j_Λ := by
      apply e_sub.injective
      rw [e_sub.apply_symm_apply]
      exact (freeHoleSubRegionCoordEquiv_apply_inl_orp2b L hNf hsub H_del u hzu_sub r).symm
    have hfn_pos : (fun x_f : Fin D_Λ → ℝ ↦ (1 : ℝ) *
          x_f (e_sub.symm (Fin.castAdd _ j_sub))) = fun x_f ↦ x_f j_Λ := by
      funext x_f; rw [hproj_eq, one_mul]
    have hfn_neg : (fun x_f : Fin D_Λ → ℝ ↦ (-1 : ℝ) *
          x_f (e_sub.symm (Fin.castAdd _ j_sub))) = fun x_f ↦ (-1 : ℝ) * x_f j_Λ := by
      funext x_f; rw [hproj_eq]
    change boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_f ↦ (1 : ℝ) *
      x_f (e_sub.symm (Fin.castAdd _ j_sub))) ≤ _ at hmarg_pos
    change boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_f ↦ (-1 : ℝ) *
      x_f (e_sub.symm (Fin.castAdd _ j_sub))) ≤ _ at hmarg_neg
    rw [hfn_pos] at hmarg_pos
    rw [hfn_neg, boxProbExpect_const_mul hHΛ_c (continuous_apply j_Λ) (-1),
      neg_one_mul] at hmarg_neg
    have hmean_abs : |boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_f ↦ x_f j_Λ)| ≤
        |μ₀| + δ_fade := abs_le.mpr ⟨by linarith only [hmarg_neg], hmarg_pos⟩
    have hmean_sq : (boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_f ↦ x_f j_Λ)) ^ 2 ≤
        2 * μ₀ ^ 2 + 2 * δ_fade ^ 2 := by
      rw [← sq_abs (boxProbExpect D_Λ (-r_sf) r_sf H_Λ (fun x_f ↦ x_f j_Λ))]
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
      have h2ab : (|μ₀| + δ_fade) ^ 2 ≤ 2 * μ₀ ^ 2 + 2 * δ_fade ^ 2 := by
        have h1 : |μ₀| ^ 2 = μ₀ ^ 2 := sq_abs μ₀
        nlinarith only [sq_nonneg (|μ₀| - δ_fade), h1]
      linarith only [hsq1, h2ab]
    have h1k_le : 1 / κ ≤ (1 / c_κ) * (1 + Real.log β) / β := by
      have h1 : 1 / κ ≤ 1 / (c_κ * β) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hcκ_pos hβ_pos) hκ_ge
      have hrw : 1 / (c_κ * β) = (1 / c_κ) * 1 / β := by field_simp [hcκ_pos.ne', hβ_pos.ne']
      rw [hrw] at h1
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (by have hrl := Real.log_nonneg hβ1; linarith only [hrl]) (by positivity))
        hβ_pos.le)
    have hrw_1k : (1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β =
        (1 / c_κ) * (1 + Real.log β) / β + 2 * (C_eq_max * (1 + Real.log β) / β) := by ring
    have hrw_m0 : C_eq_max * (1 + Real.log β) / β =
        C_eq_max * ((1 + Real.log β) / β) := mul_div_assoc _ _ _
    have hrw_m1 : (1 / c_κ) * (1 + Real.log β) / β =
        (1 / c_κ) * ((1 + Real.log β) / β) := mul_div_assoc _ _ _
    linarith only [hvar, hmean_sq, hμ₀_sq, h1k_le, hrw_1k, hrw_m0, hrw_m1]
  -- Convert coordinate second moments on u to pairDeficit bound on [-r_sf, r_sf]^{D_Λ}
  let g_def : (Fin D_Λ → ℝ) → ℝ := fun x_f ↦
    pairDeficit L.carrier.rep (W_0 u.1)
      (liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
        (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1))
  have hV_u : V_bg u.1.1 = carrierOnto L (W_0 u.1) := by
    dsimp only [V_bg]; unfold nonTreeBgToGroupField extendTreeOne
    rw [dite_eq_left u.1.2]; dsimp only; rw [hW_in u.1 u.2.1 u.2.2]
  have hslice_u : ∀ x_f : Fin D_Λ → ℝ,
      blockFibreEuclField L Nc Nf (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1 =
        WithLp.toLp 2 (fun r : Fin m ↦
          x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) := fun x_f ↦ by
    ext r; unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    rw [dite_eq_left u.1.2, coordBlockSlice_embedFreeHole_in_orp L hNf Λ H_del x_f u.1 u.2]
    rfl
  have hg_id : ∀ x_f : Fin D_Λ → ℝ,
      g_def x_f = (1 / 2 : ℝ) * frobNorm ((expEucl Hc hCl
        (WithLp.toLp 2 (fun r : Fin m ↦
          x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))))).1.1 - 1) ^ 2 := fun x_f ↦ by
    dsimp only [g_def, pairDeficit]
    have hch : charPlaq G L.carrier.rep ((W_0 u.1)⁻¹ *
        liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1)) =
      L.carrier.wilsonPlaq ((W_0 u.1)⁻¹ *
        liftFromCarrier L (blockFibreGroupField L Nc Nf V_bg
          (embedFreeHoleToGlobalVec L hNf Λ H_del x_f) u.1.1)) := rfl
    rw [hch, wilsonPlaq_eq_matrixPlaq L, map_mul, map_inv, (liftFromCarrier_laws L).2]
    unfold blockFibreGroupField; rw [hV_u, hslice_u x_f, inv_mul_cancel_left]
    have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
      (expEucl Hc hCl (WithLp.toLp 2 (fun r : Fin m ↦
        x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r)))))
    linarith only [h2]
  have hg_c : Continuous g_def := by
    have hfn : g_def = fun x_f ↦ (d : ℝ) -
        matrixPlaq L (expEucl Hc hCl (WithLp.toLp 2 (fun r : Fin m ↦
          x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))))) := by
      funext x_f; rw [hg_id x_f]
      have h2 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L
        (expEucl Hc hCl (WithLp.toLp 2 (fun r : Fin m ↦
          x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r)))))
      linarith only [h2]
    rw [hfn]
    exact continuous_const.sub ((continuous_matrixPlaq L).comp
      ((continuous_expEucl Hc hCl).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))))
  have hg_box_le : ∀ x_f : Fin D_Λ → ℝ, (∀ j, x_f j ∈ Set.Icc (-r_sf) r_sf) →
      g_def x_f ≤ (9 / 8 : ℝ) * ∑ r : Fin m,
        (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2 := fun x_f hx_f ↦ by
    rw [hg_id x_f]
    set v_u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun r : Fin m ↦
      x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r)))
    have hv_sq : ‖v_u‖ ^ 2 = ∑ r : Fin m,
        (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq v_u
    have hv_ub : ‖v_u‖ ≤ 1 / 10 := by
      have hsq : ‖v_u‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [hv_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        refine (Finset.sum_le_sum fun r _ ↦ sq_le_sq' (hx_f _).1 (hx_f _).2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (hrm_400.trans (by norm_num))
    have hexp := expEucl_sub_one_le Hc hCl hv_ub
    have hexp_sq := pow_le_pow_left₀ (frobNorm_nonneg _) hexp 2
    rw [mul_pow, hv_sq] at hexp_sq
    linarith only [hexp_sq]
  have hsum_c : Continuous (fun x_f : Fin D_Λ → ℝ ↦
      ∑ r : Fin m, (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2) :=
    continuous_finsetSum _ fun r _ ↦ (continuous_apply _).pow 2
  have hmono := boxProbExpect_mono hlt hHΛ_c hg_c
    (Continuous.mul (f := fun _ : Fin D_Λ → ℝ ↦ (9 / 8 : ℝ))
      (g := fun x_f ↦ ∑ r : Fin m, (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2)
      continuous_const hsum_c) hg_box_le
  change boxProbExpect D_Λ (-r_sf) r_sf H_Λ g_def ≤
    boxProbExpect D_Λ (-r_sf) r_sf H_Λ
      (fun x_f ↦ (9 / 8 : ℝ) *
        ∑ r : Fin m, (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2) at hmono
  rw [boxProbExpect_const_mul hHΛ_c hsum_c (9 / 8 : ℝ),
    boxProbExpect_finsetSum_orp2b hrsf_pos hHΛ_c Finset.univ
      (g := fun (r : Fin m) (x_f : Fin D_Λ → ℝ) ↦
        (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2)
      (fun r _ ↦ (continuous_apply _).pow 2)] at hmono
  have hsum_bd : (∑ r : Fin m, boxProbExpect D_Λ (-r_sf) r_sf H_Λ
        (fun x_f ↦ (x_f (freeHoleCoordPairEquiv_orp2b L hNf Λ H_del (u, r))) ^ 2)) ≤
      (m : ℝ) * ((1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β + 2 * C_bg_max * T_c +
        2 * δ_fade ^ 2) := by
    calc (∑ r : Fin m, _)
        ≤ ∑ _r : Fin m, ((1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β +
            2 * C_bg_max * T_c + 2 * δ_fade ^ 2) := Finset.sum_le_sum fun r _ ↦ hcoord_r r
      _ = (m : ℝ) * ((1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β + 2 * C_bg_max * T_c +
            2 * δ_fade ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfade_sq_bd : (9 / 4 : ℝ) * (m : ℝ) * δ_fade ^ 2 ≤ ε_fade := by
    have hδ_sq : δ_fade ^ 2 = ((C_ℓ / c_κ) ^ 2) ^ 2 * q ^ n_buf *
        (((49 * m : ℕ) : ℝ) * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4) * r_sf ^ 2 := by
      dsimp only [δ_fade]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg hq_nn n_buf),
        Real.sq_sqrt (by positivity)]
    have heq : (9 / 4 : ℝ) * (m : ℝ) * δ_fade ^ 2 =
        K_fade * q ^ n_buf * ((2 * n_buf + 5 : ℕ) : ℝ) ^ 4 := by
      rw [hδ_sq]; dsimp only [K_fade]; ring
    rw [heq]; exact hn_buf
  have hm_bd := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 9 / 8)
  change boxProbExpect D_Λ (-r_sf) r_sf H_Λ g_def ≤ _
  have halg : (9 / 8 : ℝ) * ((m : ℝ) * ((1 / c_κ + 2 * C_eq_max) * (1 + Real.log β) / β +
      2 * C_bg_max * T_c + 2 * δ_fade ^ 2)) =
      C_eq * (1 + Real.log β) / β + C_bg * T_c + (9 / 4 : ℝ) * (m : ℝ) * δ_fade ^ 2 := by
    dsimp only [C_eq, C_bg]; ring
  linarith only [hmono, hm_bd, halg, hfade_sq_bd]

end

end Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
