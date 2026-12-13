/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
import Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D
import Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Odd-Seam Twisted Stapled Block Step and Forward Two-Loop Last-Cold Transmutation

Staked prior to authoring in STAKES.md (2026-12-08) after deterministic C micro-PoC testing across
all three periodic-box beds (short-axis slab, long-axis box, and abelian circle foil) together with
single-piece intra-block and coarse-seam gauge-change checks.

## Main declarations

* Section 1 (Odd-seam central twist, unfrustrated canonical lift vs even-seam wire cancellation,
  single-piece and general coarse gauge invariance, and unit-Jacobian spanning-tree reduction):
  `oddUnitSite4D`, `oddSeamTwist`, `twBoltzmann_oddSeamTwist_shiftConfig`,
  `twPartition_oddSeamTwist_eq_Zt`, `canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette`,
  `su2CoarseTwistEater`, `su2EvenSeamFineEater`,
  `su2_evenSeam_frustrates_stapledLinkAct_zero_while_oddSeam_aligns`,
  `twCoarseBoltzmann4D`, `twDecoration`, `twPolymerRem`,
  `twCoarseBoltzmann4D_gauge_inv`, `twCoarseBoltzmann4D_singleSite_gauge_inv`,
  `twCoarseBoltzmann4D_eq_nonTree_integral`.
* Section 2 (Exact twisted block-step partition identity, degenerate checks, Duhamel tilted-Gibbs
  shift integral with bulk constant cancellation, abelian circle foil refutation, and above-window
  dyadic step weld):
  `Zt_eq_integral_twCoarseBoltzmann4D`, `twCoarseBoltzmann4D_degenerate_checks`,
  `tiltedTwPartition4D`, `tiltedTwExpect4D`, `twPolymerRem_bulk_cancels`,
  `log_periodicTwistRatio_double_div_eq_tilted_integral`,
  `log_periodicTwistRatio_sameCoupling_eq_tilted_add_excessIntegral`,
  `u1AspectTwistRatio_lt_shifted_cube4`,
  `su2_hstep_above_proved_window_of_cold_stapled_tilted_step`.
* Section 3 (Two-sided sublevel characterization of last-cold two-loop asymptotics, fixed-bar
  quadratic-doubling log-slope deficit, and forward Caswell-Jones RG invariant transmutation):
  `fixedBar_68sq_loglog_lt_fifth_and_lt_log_two`,
  `hasymp_lastCold_iff_twoSided_cold_and_hot_thresholds`,
  `twoLoopRGInvariant`, `exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps`,
  `hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps`,
  `clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps`.
GRADE AT ENTRY (2026-12-08, the desk; root 936).

WHAT IT BINDS. The twisted Boltzmann weight twBoltzmann and its partition function
twPartition with the centre twist of the library (timeTwist, Zt, periodicTwistRatio), the
stapled block kernel stapledBlockKer and its pushforward of the fine weight, the tilted
expectation tiltedExpect4D of the coarse lattice, swapDefect4D and the last cold coupling
lastColdOf on the dyadic sides (dyadicLastColdSchedule), and the finish-line structures
GroundedYangMills4D and ClayCompleteYangMills4D.

WHAT IT PROVES.
(1) Section 1 (oddUnitSite4D, oddSeamTwist, twBoltzmann_oddSeamTwist_shiftConfig,
    twPartition_oddSeamTwist_eq_Zt,
    canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette, su2CoarseTwistEater,
    su2EvenSeamFineEater, su2_evenSeam_frustrates_stapledLinkAct_zero_while_oddSeam_aligns,
    twCoarseBoltzmann4D, twDecoration, twPolymerRem, twCoarseBoltzmann4D_gauge_inv,
    twCoarseBoltzmann4D_singleSite_gauge_inv, twCoarseBoltzmann4D_eq_nonTree_integral): the
    twist moved to the seam of the odd sites by the shift (1, 1, 1, 1): its Boltzmann weight
    at the shifted field is the weight of timeTwist 0 z, and its partition function is Zt.
    At the canonical fine field of a coarse field every one of the 192 stapled paths of a
    coarse link is the coarse link, and the twisted plaquette of the fine field at the block
    site (X, xi) and the plane (a, b) is the twisted coarse plaquette when xi a and xi b are
    true and 1 otherwise. For SU(2) and the twist -1 in the plane (0, 1): the canonical fine
    field of the coarse twist eater has every odd-seam twisted plaquette equal to 1 and the
    stapled action 2 a at every coarse link, while the fine twist eater on the even seam has
    every even-seam twisted plaquette equal to 1 and the stapled action 0 at the coarse link
    ((0, 0, 0, 0), 0) for every value of the coarse link. The coarse twisted weight
    twCoarseBoltzmann4D (the integral of kernel times odd-seam twisted weight), its
    decoration and its remainder are unchanged by every coarse gauge transformation, and by
    one at a single site, for a class function and a central twist; the weight is an integral
    over the non-tree links.
(2) Section 2 (Zt_eq_integral_twCoarseBoltzmann4D, twCoarseBoltzmann4D_degenerate_checks,
    tiltedTwPartition4D, tiltedTwExpect4D, twPolymerRem_bulk_cancels,
    log_periodicTwistRatio_double_div_eq_tilted_integral,
    log_periodicTwistRatio_sameCoupling_eq_tilted_add_excessIntegral,
    u1AspectTwistRatio_lt_shifted_cube4,
    su2_hstep_above_proved_window_of_cold_stapled_tilted_step): the integral of the coarse
    twisted weight over the coarse field is Zt of the fine lattice; at the twist 1 the twisted
    objects are the untwisted ones, at the sharpness 0 the coarse twisted weight is Zt, at
    sharpness and couplings 0 the remainder is 0; a constant added to both remainders cancels
    in the difference of the tilted means; log(r(beta, Nf) / r(b, Nc)) is the integral over
    t in [0, 1] of the difference of the twisted and the untwisted tilted means of the
    remainders, and at one coupling the same plus the integral of the excess action from b to
    beta; for U(1) the aspect twist ratio of the cube of side 2 L at b + dbeta is strictly
    below that of the cube of side L at b, for every dbeta > 0; the step statement for SU(2)
    of the strength below.
(3) Section 3 (fixedBar_68sq_loglog_lt_fifth_and_lt_log_two,
    hasymp_lastCold_iff_twoSided_cold_and_hot_thresholds, twoLoopRGInvariant,
    exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps,
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps,
    clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps): with a' = 1/80 and
    a = 68 a'^2, 0 < log(log(1/a) / log(1/a')) < 1/5 < log 2; the two-loop asymptotics of the
    last cold schedule at a scale Lambda is EQUIVALENT to: for every eps, eventually in m, a
    cold coupling above beta_ref m - eps and no cold coupling above beta_ref m + eps; for a
    sequence beta_lat whose forward steps are within err m of the two-loop increment
    c1 log 2 + (51/121) c1^2 log 2 / beta_lat m, err summable and beta_lat eventually above
    c1: the two-loop invariant converges, beta_lat tends to infinity, and there is EXACTLY ONE
    Lambda > 0 at which the two-loop asymptotics holds.

HOW IT MEETS THE OTHER ROOTS. Section 1 and 2 are the twisted side of the block step for the
ratio of twisted to untwisted partition functions, with a seam on which the canonical lift
is not frustrated; the tilted identity is the form in which a step of the last cold coupling
(row hstep of (UNB)) is asked at the cold points. Section 3 is on Wall 1' (the asymptotics of
the last cold schedule, the hypothesis hasymp of root 626's join): it gives an equivalent
two-sided form and derives the asymptotics, with its scale, from forward two-loop steps.

ITS STRENGTH. su2_hstep_above_proved_window_of_cold_stapled_tilted_step proves, with no
hypothesis, a base side M0 with lastColdOf (2^k M0) >= 241/2000 for every k; UnboundedCold
and the step with the bar 1/75 are derived from a hypothesis: for every B > 241/2000 there
are delta > 0 and sharpnesses aSeq with, frequently in k, either lastColdOf (2^k M0) >= B or,
for every t in [0, 1], twice the tilted mean of the half-box remainder minus the tilted mean
of the full-box remainder at the cold point b_k and the shift delta at most 0.
hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps derives UnboundedCold and
the unique scale from three hypotheses on the last cold schedule L_seq: c1 <= L_seq at an
anchor index, C_rem <= (1/2) c1 log 2 L_seq(anchor)^2, and for every m beyond the anchor
|L_seq (m + 1) - L_seq m - c1 log 2 - (51/121) c1^2 log 2 / L_seq m| <= C_rem / L_seq(m)^2.
clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps derives the three finish-line
structures from those three and two more: root 626's bundle CoverSpanningCutSetLayer2AHyp on
every cold two-loop schedule, and Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp. The
identities of Sections 1 and 2 and the equivalence of Section 3 have no hypothesis beyond
their domains.

THE DOMAIN OF ITS THEOREMS. The shift and seam identities: every group, every 4D lattice;
the canonical lift on doubled lattices; the gauge statements for class functions and central
twists on compact second countable groups; the SU(2) statements for its fundamental carrier.
Section 3: compact connected simple Lie groups with a faithful carrier, a positive
confinement scale, a positive base side; the weld for simply connected groups with the
carrier of the group's own dimension, plaquette function and Killing ratio.

THE CONTROL WORKS: the false claim (for U(1) the aspect twist ratio of the cube of side 2 at
the coupling 1 is at most that of the cube of side 4 at 1 + 1/10; the module proves the
strict reverse inequality) is rejected with a type mismatch at the claim, LEAN_RC=1.

Every one of the twenty-nine names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

noncomputable section

/-! ## Section 1. Odd-seam central twist and unfrustrated stapled block pushforward -/

/-- Unit diagonal translation (1, 1, 1, 1) moving even block origins to odd block interiors. -/
def oddUnitSite4D {Nf : Fin 4 → ℕ} : Site4D Nf :=
  fun _ ↦ 1

/-- Central plaquette twist placed on the odd seam p.1 0 = 1 and p.1 nu = 1 in (0, nu) planes,
    avoiding all 192 intra-block stapled ribbons. -/
def oddSeamTwist {C : Type*} [One C] {Nf : Fin 4 → ℕ}
    (z : Fin 4 → C) (p : Plaquette4D Nf) : C :=
  if p.2.1.1 = 0 ∧ p.1 0 = 1 ∧ p.1 p.2.1.2 = 1 then z p.2.1.2 else 1

private lemma oddSeamTwist_apply {C : Type*} [One C] {Nf : Fin 4 → ℕ}
    (z : Fin 4 → C) (x : Site4D Nf) (a b : Fin 4) (hab : a < b) :
    oddSeamTwist z ((x, ⟨(a, b), hab⟩) : Plaquette4D Nf) =
      if a = 0 ∧ x 0 = 1 ∧ x b = 1 then z b else 1 := rfl

private lemma oddSeamTwist_one {G : Type*} [One G] {Nf : Fin 4 → ℕ} (p : Plaquette4D Nf) :
    oddSeamTwist (1 : Fin 4 → G) p = 1 := by
  unfold oddSeamTwist
  split_ifs <;> rfl

private lemma oddSeamTwist_mem_center {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G) (p : Plaquette4D Nf) :
    oddSeamTwist z p ∈ Subgroup.center G := by
  unfold oddSeamTwist
  split_ifs
  · exact hz _
  · exact Subgroup.one_mem _

private lemma oddSeamTwist_add_oddUnit {C : Type*} [One C] {Nf : Fin 4 → ℕ}
    (z : Fin 4 → C) (y : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    oddSeamTwist z (y + oddUnitSite4D, pq) = timeTwist 0 z (y, pq) := by
  have h0 : ((y + oddUnitSite4D : Site4D Nf) 0) = 1 ↔ y 0 = 0 := by
    change y 0 + 1 = 1 ↔ y 0 = 0
    exact ⟨fun h ↦ add_right_cancel (h.trans (zero_add (1 : ZMod (Nf 0))).symm),
      fun h ↦ by rw [h, zero_add]⟩
  have hb : ((y + oddUnitSite4D : Site4D Nf) pq.1.2) = 1 ↔ y pq.1.2 = 0 := by
    change y pq.1.2 + 1 = 1 ↔ y pq.1.2 = 0
    exact ⟨fun h ↦ add_right_cancel (h.trans (zero_add (1 : ZMod (Nf pq.1.2))).symm),
      fun h ↦ by rw [h, zero_add]⟩
  unfold oddSeamTwist timeTwist
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨ha, hy0, hyb⟩
    exact ⟨ha, h0.mp hy0, hb.mp hyb⟩
  · rintro ⟨ha, hy0, hyb⟩
    exact ⟨ha, h0.mpr hy0, hb.mpr hyb⟩

private lemma plaquetteHolonomy4D_shiftConfig_add {G : Type*} [Group G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (d : Site4D N) (U : Link4D N → G)
    (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (shiftConfig d U) (y + d, pq) = plaquetteHolonomy4D U (y, pq) := by
  unfold plaquetteHolonomy4D
  dsimp only
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    Peristrophe.shiftConfig_apply, Peristrophe.shiftConfig_apply,
    Peristrophe.shiftConfig_apply, Peristrophe.shiftConfig_apply]

/-- Shifting any fine gauge field by `oddUnitSite4D` carries even-origin twisted Boltzmann weights
    identically to `oddSeamTwist` Boltzmann weights. -/
theorem twBoltzmann_oddSeamTwist_shiftConfig
    {G : Type*} [Group G] [MeasurableSpace G] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (s : G → ℝ) (β : ℝ) (z : Fin 4 → G) (U : Link4D Nf → G) :
    twBoltzmann s β (oddSeamTwist z) (shiftConfig oddUnitSite4D U) =
      twBoltzmann s β (timeTwist 0 z) U := by
  unfold twBoltzmann
  congr 1
  congr 1
  let ePlaq : Plaquette4D Nf ≃ Plaquette4D Nf :=
    Equiv.prodCongr (Equiv.addRight oddUnitSite4D) (Equiv.refl _)
  rw [← Equiv.sum_comp ePlaq
    (fun p : Plaquette4D Nf ↦
      s (oddSeamTwist z p * plaquetteHolonomy4D (shiftConfig oddUnitSite4D U) p))]
  refine Finset.sum_congr rfl fun ⟨y, pq⟩ _ ↦ ?_
  change s (oddSeamTwist z (y + oddUnitSite4D, pq) *
      plaquetteHolonomy4D (shiftConfig oddUnitSite4D U) (y + oddUnitSite4D, pq)) =
    s (timeTwist 0 z (y, pq) * plaquetteHolonomy4D U (y, pq))
  rw [oddSeamTwist_add_oddUnit, plaquetteHolonomy4D_shiftConfig_add]

/-- The `oddSeamTwist` partition function on Nf equals the 't Hooft partition function Zt. -/
theorem twPartition_oddSeamTwist_eq_Zt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (z : Fin 4 → G) :
    twPartition G s β Nf (oddSeamTwist z) = Zt G s β Nf z := by
  unfold Zt twPartition
  have hmp := Peristrophe.measurePreserving_shiftConfig
    (G := G) (N := Nf) (oddUnitSite4D (Nf := Nf))
  conv_lhs =>
    rw [← hmp.map_eq,
      (shiftConfig (G := G) (oddUnitSite4D (Nf := Nf))).measurableEmbedding.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun U ↦
    twBoltzmann_oddSeamTwist_shiftConfig s β z U)

private lemma not_mem_treeLinkFinset_of_true
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = true) :
    (blockSite4D (Nf := Nf) X ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  intro hmem
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
  have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
      (blockSiteEquiv hNf) (X, ξ) := congrArg Prod.fst ht
  have haxis : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
  have hpar : treeParentParity t.parity.1 = ξ :=
    congrArg Prod.snd ((blockSiteEquiv hNf).injective hsite)
  have hfalse : treeParentParity t.parity.1 μ = false := by
    rw [← haxis]
    simp [treeParentParity]
  rw [hpar, hξ] at hfalse
  exact Bool.false_ne_true hfalse.symm

private lemma canonicalFineField_blockSite4D_apply
    {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (X : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    canonicalFineField hNf V (blockSite4D (Nf := Nf) X ξ, μ) =
      bif ξ μ then V (X, μ) else 1 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) X ξ) = (X, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (X, ξ)
  unfold canonicalFineField extendTreeOne
  cases hξ : ξ μ
  · by_cases hnot : (blockSite4D (Nf := Nf) X ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnot]
      unfold canonicalCoarseBg
      dsimp only
      rw [hsymm]
      simp [hξ]
    · rw [dite_eq_right hnot]
      rfl
  · have hnot := not_mem_treeLinkFinset_of_true hNf X hξ
    rw [dite_eq_left hnot]
    unfold canonicalCoarseBg
    dsimp only
    rw [hsymm]
    simp [hξ]

private lemma blockSite4D_val_eq_osts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    (blockSite4D (Nf := Nf) X ξ μ).val = 2 * (X μ).val + boolStep (ξ μ) := by
  have hlt_x : (X μ).val < Nc μ := ZMod.val_lt (X μ)
  have hb_le : boolStep (ξ μ) ≤ 1 := by cases ξ μ <;> decide
  have hlt_f : 2 * (X μ).val + boolStep (ξ μ) < Nf μ := by have := hNf μ; omega
  have hcast : blockSite4D (Nf := Nf) X ξ μ =
      ((2 * (X μ).val + boolStep (ξ μ) : ℕ) : ZMod (Nf μ)) := by
    simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_f]

private lemma blockSite4D_eq_one_iff
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    blockSite4D (Nf := Nf) X ξ μ = 1 ↔ X μ = 0 ∧ ξ μ = true := by
  have hpos_c : 0 < Nc μ := NeZero.pos (Nc μ)
  have hgt1 : 1 < Nf μ := by have := hNf μ; omega
  let _ : Fact (1 < Nf μ) := ⟨hgt1⟩
  constructor
  · intro h1
    have hv := congrArg ZMod.val h1
    rw [blockSite4D_val_eq_osts hNf X ξ μ, ZMod.val_one] at hv
    cases hξ : ξ μ
    · simp only [hξ, boolStep, Bool.cond_false] at hv
      omega
    · simp only [hξ, boolStep, Bool.cond_true] at hv
      have hx0 : (X μ).val = 0 := by omega
      exact ⟨by rw [← ZMod.natCast_zmod_val (X μ), hx0, Nat.cast_zero], rfl⟩
  · rintro ⟨hX0, hξ⟩
    apply ZMod.val_injective
    rw [blockSite4D_val_eq_osts hNf X ξ μ, hX0, ZMod.val_zero, hξ, boolStep, ZMod.val_one]
    norm_num

private lemma shiftSite4D_blockSite4D_osts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) X ξ) ν =
      if ξ ν = true then
        blockSite4D (Nf := Nf) (shiftSite4D X ν) (Function.update ξ ν false)
      else
        blockSite4D (Nf := Nf) X (Function.update ξ ν true) := by
  funext ρ
  by_cases hρ : ρ = ν
  · subst hρ
    cases hξ : ξ ρ
    · simp [hξ, shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep]
    · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
          blockSite4D (Nf := Nf) y η ρ =
            ((2 * (y ρ).val + boolStep (η ρ) : ℕ) : ZMod (Nf ρ)) := fun y η ↦ by
        simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
      simp only [↓reduceIte, shiftSite4D, Function.update_self]
      rw [hL, hL]
      simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
      set s : ℕ := (X ρ).val + 1
      have hval_add : (X ρ + 1).val = s % Nc ρ := by
        rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
        · have hx10 : (X ρ + 1).val = 0 := by have := ZMod.val_lt (X ρ + 1); omega
          rw [hx10, h1, Nat.mod_one]
        · have hgt1 : 1 < Nc ρ := by have := NeZero.pos (Nc ρ); omega
          let _ : Fact (1 < Nc ρ) := ⟨hgt1⟩
          rw [ZMod.val_add, ZMod.val_one]
      rw [hval_add]
      have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
      have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (X ρ).val + 2 := by
        rw [hNf ρ]
        have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
            2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
        rw [h2, hdiv]
        dsimp [s]; ring
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hcast ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
  · cases hξ : ξ ν <;>
      simp [hξ, shiftSite4D, hρ, blockSite4D, dblSite4D, fineOffset]

private lemma condStepSite_blockSite4D_false_osts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) X ζ) ν b =
      blockSite4D (Nf := Nf) X (Function.update ζ ν b) := by
  cases b
  · simp only [condStepSite, Bool.cond_false]
    have hu : Function.update ζ ν false = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
    rw [hu]
  · simp only [condStepSite, Bool.cond_true]
    rw [shiftSite4D_blockSite4D_osts hNf X ζ ν]
    simp [hζ]

private lemma condStepHol_canonicalFineField_false
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (X : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4}
    (hζ : ζ ν = false) (b : Bool) :
    condStepHol (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ζ) ν b = 1 := by
  cases b
  · rfl
  · unfold condStepHol
    simp only [Bool.cond_true, canonicalFineField_blockSite4D_apply hNf V X ζ ν, hζ,
      Bool.cond_false]

/-- For every group G, doubled 4-torus Nf = 2 * Nc, twist vector z, and coarse configuration V,
    the canonical fine lift aligns all 192 stapled paths with V and evaluates under `oddSeamTwist`
    to 1 on all 15 non-exit parities and to the coarse twisted plaquette at the (true, true)
    corner. -/
theorem canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Fin 4 → G) (V : Link4D Nc → G) :
    (∀ (ℓ : Link4D Nc) {η : Fin 4 → Bool}, η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        stapledPathHolonomy (canonicalFineField hNf V) ℓ η σ = V ℓ) ∧
    (∀ (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      oddSeamTwist z (blockSite4D (Nf := Nf) X ξ, pq) *
          plaquetteHolonomy4D (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ξ, pq) =
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          timeTwist 0 z (X, pq) * plaquetteHolonomy4D V (X, pq)
        else 1) := by
  have hfwd_one : ∀ (X : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath (canonicalFineField hNf V) (dblSite4D (Nf := Nf) X) η σ = 1 := by
    intro X η σ
    have h10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have h21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have h20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have h32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have h31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have h30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2))
    have hf0 : ζ0 (σ 0) = false := rfl
    have hf1 : ζ1 (σ 1) = false := by simp [ζ1, ζ0, h10]
    have hf2 : ζ2 (σ 2) = false := by simp [ζ2, ζ1, ζ0, h21, h20]
    have hf3 : ζ3 (σ 3) = false := by simp [ζ3, ζ2, ζ1, ζ0, h32, h31, h30]
    have hy0 : dblSite4D (Nf := Nf) X = blockSite4D (Nf := Nf) X ζ0 :=
      (blockSite4D_zeroParity X).symm
    have hy1 : condStepSite (dblSite4D (Nf := Nf) X) (σ 0) (η (σ 0)) =
        blockSite4D (Nf := Nf) X ζ1 := by
      rw [hy0]; exact condStepSite_blockSite4D_false_osts hNf X hf0 (η (σ 0))
    have hy2 : condStepSite (blockSite4D (Nf := Nf) X ζ1) (σ 1) (η (σ 1)) =
        blockSite4D (Nf := Nf) X ζ2 :=
      condStepSite_blockSite4D_false_osts hNf X hf1 (η (σ 1))
    have hy3 : condStepSite (blockSite4D (Nf := Nf) X ζ2) (σ 2) (η (σ 2)) =
        blockSite4D (Nf := Nf) X ζ3 :=
      condStepSite_blockSite4D_false_osts hNf X hf2 (η (σ 2))
    unfold fwdTransPath
    dsimp only
    rw [hy1, hy2, hy3, hy0,
      condStepHol_canonicalFineField_false hNf V X hf0,
      condStepHol_canonicalFineField_false hNf V X hf1,
      condStepHol_canonicalFineField_false hNf V X hf2,
      condStepHol_canonicalFineField_false hNf V X hf3]
    group
  refine ⟨fun ℓ η hη σ ↦ ?_, fun X ξ ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
  · have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    unfold stapledPathHolonomy longTwoStep
    rw [hfwd_one ℓ.1 η σ, hfwd_one (shiftSite4D ℓ.1 ℓ.2) η σ,
      shiftSite4D_blockSite4D_osts hNf ℓ.1 η ℓ.2]
    simp only [hηf, Bool.false_eq_true, ↓reduceIte,
      canonicalFineField_blockSite4D_apply hNf V, Function.update_self, Bool.cond_false,
      Bool.cond_true]
    rcases ℓ with ⟨X, μ⟩
    group
  · have hab_ne : a ≠ b := ne_of_lt hab
    have hplaq : plaquetteHolonomy4D (canonicalFineField hNf V)
          (blockSite4D (Nf := Nf) X ξ, ⟨(a, b), hab⟩) =
        if ξ a = true ∧ ξ b = true then plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩) else 1 := by
      unfold plaquetteHolonomy4D
      dsimp only
      rw [shiftSite4D_blockSite4D_osts hNf X ξ a, shiftSite4D_blockSite4D_osts hNf X ξ b]
      cases hξa : ξ a <;> cases hξb : ξ b
      · simp [hξa, hξb, hab_ne, hab_ne.symm, canonicalFineField_blockSite4D_apply hNf V]
      · simp [hξa, hξb, hab_ne, hab_ne.symm, canonicalFineField_blockSite4D_apply hNf V]
      · simp [hξa, hξb, hab_ne, hab_ne.symm, canonicalFineField_blockSite4D_apply hNf V]
      · simp [hξa, hξb, hab_ne, hab_ne.symm, canonicalFineField_blockSite4D_apply hNf V]
    rw [hplaq]
    by_cases hboth : ξ a = true ∧ ξ b = true
    · simp only [hboth, and_self, ↓reduceIte]
      congr 1
      rw [oddSeamTwist_apply, timeTwist_apply]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨ha0, h0, hb1⟩
        subst ha0
        exact ⟨rfl, ((blockSite4D_eq_one_iff hNf X ξ 0).mp h0).1,
          ((blockSite4D_eq_one_iff hNf X ξ b).mp hb1).1⟩
      · rintro ⟨ha0, hX0, hXb⟩
        subst ha0
        exact ⟨rfl, (blockSite4D_eq_one_iff hNf X ξ 0).mpr ⟨hX0, hboth.1⟩,
          (blockSite4D_eq_one_iff hNf X ξ b).mpr ⟨hXb, hboth.2⟩⟩
    · simp only [hboth, ↓reduceIte, mul_one]
      rw [oddSeamTwist_apply]
      refine ite_eq_right ?_
      rintro ⟨ha0, h0, hb1⟩
      subst ha0
      exact hboth ⟨((blockSite4D_eq_one_iff hNf X ξ 0).mp h0).2,
        ((blockSite4D_eq_one_iff hNf X ξ b).mp hb1).2⟩

/-- Coarse 't Hooft quaternion twist-eater for the (0, 1) twist -1. -/
def su2CoarseTwistEater {N : Fin 4 → ℕ} : Link4D N → SU2Group :=
  fun e ↦
    if e.2 = 0 ∧ e.1 0 = 0 then ClayYangMillsDefs.su2DiagI
    else if e.2 = 1 ∧ e.1 1 = 0 then su2J
    else 1

/-- Fine 't Hooft quaternion twist-eater placed on the unshifted even seam (0, 0). -/
def su2EvenSeamFineEater {Nf : Fin 4 → ℕ} : Link4D Nf → SU2Group :=
  su2CoarseTwistEater (N := Nf)

private lemma su2DiagI_comm_su2J_eq_negOne :
    ClayYangMillsDefs.su2DiagI * su2J * (ClayYangMillsDefs.su2DiagI)⁻¹ * su2J⁻¹ = su2NegOne := by
  have hmat :
      (ClayYangMillsDefs.su2DiagI * su2J * (ClayYangMillsDefs.su2DiagI)⁻¹ * su2J⁻¹).1.1 =
        su2NegOne.1.1 := by
    have hI_inv : (ClayYangMillsDefs.su2DiagI)⁻¹.1.1 = star ClayYangMillsDefs.su2DiagI.1.1 := rfl
    have hJ_inv : su2J⁻¹.1.1 = star su2J.1.1 := rfl
    change ClayYangMillsDefs.su2DiagI.1.1 * su2J.1.1 *
        (ClayYangMillsDefs.su2DiagI)⁻¹.1.1 * su2J⁻¹.1.1 = su2NegOne.1.1
    rw [hI_inv, hJ_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ClayYangMillsDefs.su2DiagI, su2J, su2NegOne, su2OfPair,
        Matrix.star_eq_conjTranspose, matrix_conjTranspose_fin2]
  exact Subtype.ext (Subtype.ext hmat)

private lemma su2NegOne_mul_self : su2NegOne * su2NegOne = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change su2NegOne.1.1 * su2NegOne.1.1 = (1 : SU2Group).1.1
  rw [su2NegOne_val, su2_coe_one]
  norm_num

private lemma su2J_conj_su2DiagI :
    su2J * ClayYangMillsDefs.su2DiagI * su2J⁻¹ = su2NegOne * ClayYangMillsDefs.su2DiagI := by
  calc su2J * ClayYangMillsDefs.su2DiagI * su2J⁻¹
      = (ClayYangMillsDefs.su2DiagI * su2J * (ClayYangMillsDefs.su2DiagI)⁻¹ * su2J⁻¹)⁻¹ *
          ClayYangMillsDefs.su2DiagI := by group
    _ = su2NegOne⁻¹ * ClayYangMillsDefs.su2DiagI := by rw [su2DiagI_comm_su2J_eq_negOne]
    _ = su2NegOne * ClayYangMillsDefs.su2DiagI := by
        have hinv : su2NegOne⁻¹ = su2NegOne :=
          inv_eq_of_mul_eq_one_right su2NegOne_mul_self
        rw [hinv]

private lemma su2WilPlaq_negOne_mul (g : SU2Group) :
    su2GaugeCarrier.wilsonPlaq (su2NegOne * g) = -su2GaugeCarrier.wilsonPlaq g := by
  unfold CompactNonAbelianGaugeCarrier.wilsonPlaq su2GaugeCarrier ContUnitaryRep.char su2FundRep
  dsimp only
  change (Matrix.trace (su2NegOne.1.1 * g.1.1)).re = -(Matrix.trace g.1.1).re
  rw [su2NegOne_val, neg_one_mul, Matrix.trace_neg, Complex.neg_re]

private lemma su2WilPlaq_one : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
  unfold CompactNonAbelianGaugeCarrier.wilsonPlaq su2GaugeCarrier ContUnitaryRep.char su2FundRep
  dsimp only
  rw [su2_coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

private lemma su2CoarseTwistEater_zero {N : Fin 4 → ℕ} (x : Site4D N) :
    su2CoarseTwistEater (x, (0 : Fin 4)) =
      if x 0 = 0 then ClayYangMillsDefs.su2DiagI else 1 := by
  unfold su2CoarseTwistEater
  dsimp only
  by_cases hx : x 0 = 0 <;> simp [hx]

private lemma su2CoarseTwistEater_one {N : Fin 4 → ℕ} (x : Site4D N) :
    su2CoarseTwistEater (x, (1 : Fin 4)) =
      if x 1 = 0 then su2J else 1 := by
  unfold su2CoarseTwistEater
  dsimp only
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  by_cases hx : x 1 = 0 <;> simp [h10, hx]

private lemma su2CoarseTwistEater_other {N : Fin 4 → ℕ} (x : Site4D N) {μ : Fin 4}
    (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    su2CoarseTwistEater (x, μ) = 1 := by
  unfold su2CoarseTwistEater
  simp [h0, h1]

private lemma su2CoarseTwistEater_flat
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N) :
    timeTwist 0 (Function.update (1 : Fin 4 → SU2Group) 1 su2NegOne) p *
        plaquetteHolonomy4D (su2CoarseTwistEater (N := N)) p = 1 := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  rw [timeTwist_apply]
  unfold plaquetteHolonomy4D
  dsimp only
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1
      have h01 : (shiftSite4D x 0) 1 = x 1 := by simp [shiftSite4D]
      have h10 : (shiftSite4D x 1) 0 = x 0 := by simp [shiftSite4D]
      rw [su2CoarseTwistEater_zero, su2CoarseTwistEater_one, su2CoarseTwistEater_zero,
        su2CoarseTwistEater_one, h01, h10]
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
      · simp only [true_and, hx0, hx1, ↓reduceIte, Function.update_self,
          su2DiagI_comm_su2J_eq_negOne, su2NegOne_mul_self]
      · simp only [hx0, hx1, and_false, ↓reduceIte]; group
      · simp only [true_and, hx0, hx1, false_and, ↓reduceIte]; group
      · simp only [true_and, hx0, hx1, false_and, ↓reduceIte]; group
    · have hb0 : b ≠ 0 := (ne_of_lt hab).symm
      have htw : (if (0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x b = 0 then
          Function.update (1 : Fin 4 → SU2Group) 1 su2NegOne b else 1) = 1 := by
        rw [Function.update_of_ne hb1, Pi.one_apply, ite_self]
      have hxb0 : (shiftSite4D x b) 0 = x 0 := by
        unfold shiftSite4D; exact Function.update_of_ne hb0.symm _ _
      rw [htw, su2CoarseTwistEater_other _ hb0 hb1, su2CoarseTwistEater_other _ hb0 hb1,
        su2CoarseTwistEater_zero, su2CoarseTwistEater_zero, hxb0]
      group
  · have hb0 : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
    have hb1 : b ≠ 1 := by
      intro hb1; subst hb1
      have ha_lt1 : a.val < 1 := hab
      have ha_eq0 : a = 0 := Fin.ext (by omega)
      exact ha0 ha_eq0
    have htw : (if a = 0 ∧ x 0 = 0 ∧ x b = 0 then
        Function.update (1 : Fin 4 → SU2Group) 1 su2NegOne b else 1) = 1 :=
      ite_eq_right fun hc ↦ ha0 hc.1
    have hba : (shiftSite4D x b) a = x a := by
      unfold shiftSite4D; exact Function.update_of_ne (ne_of_lt hab) _ _
    have hlink_eq : su2CoarseTwistEater (shiftSite4D x b, a) = su2CoarseTwistEater (x, a) := by
      by_cases ha1 : a = 1
      · subst ha1
        rw [su2CoarseTwistEater_one, su2CoarseTwistEater_one, hba]
      · rw [su2CoarseTwistEater_other _ ha0 ha1, su2CoarseTwistEater_other _ ha0 ha1]
    rw [htw, su2CoarseTwistEater_other _ hb0 hb1, su2CoarseTwistEater_other _ hb0 hb1, hlink_eq]
    group

private lemma fwdTransPath_su2EvenSeam_at_zero1
    {Nf : Fin 4 → ℕ} {z : Site4D Nf} (hz1 : z 1 = 0)
    {η : Fin 4 → Bool} (hη0 : η 0 = false) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (su2EvenSeamFineEater (Nf := Nf)) z η σ =
      bif η 1 then su2J else 1 := by
  have hcond0 : ∀ (y : Site4D Nf),
      condStepHol (su2EvenSeamFineEater (Nf := Nf)) y 0 (η 0) = 1 ∧
      condStepSite y 0 (η 0) = y := fun y ↦ by
    simp [hη0, condStepHol, condStepSite]
  have hrest1 : ∀ (y : Site4D Nf) (ν : Fin 4), ν ≠ 1 →
      condStepHol (su2EvenSeamFineEater (Nf := Nf)) y ν (η ν) = 1 ∧
      (y 1 = 0 → (condStepSite y ν (η ν)) 1 = 0) := by
    intro y ν hν1
    by_cases hν0 : ν = 0
    · subst hν0
      exact ⟨(hcond0 y).1, fun hy1 ↦ by rw [(hcond0 y).2]; exact hy1⟩
    · unfold su2EvenSeamFineEater
      cases hην : η ν
      · refine ⟨rfl, fun hy1 ↦ hy1⟩
      · refine ⟨?_, fun hy1 ↦ ?_⟩
        · unfold condStepHol
          simp [su2CoarseTwistEater_other y hν0 hν1]
        · unfold condStepSite shiftSite4D
          simp [Function.update_of_ne (Ne.symm hν1), hy1]
  have hat1 : ∀ (y : Site4D Nf), y 1 = 0 →
      condStepHol (su2EvenSeamFineEater (Nf := Nf)) y 1 (η 1) =
        (bif η 1 then su2J else 1) := by
    intro y hy1
    unfold su2EvenSeamFineEater
    cases η 1
    · rfl
    · unfold condStepHol
      simp [su2CoarseTwistEater_one, hy1]
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 4, σ i1 = 1 := ⟨σ.symm 1, σ.apply_symm_apply 1⟩
  have hne : ∀ j : Fin 4, j ≠ i1 → σ j ≠ 1 :=
    fun j hj h ↦ hj (σ.injective (h.trans hi1.symm))
  have hi1_cases : i1 = 0 ∨ i1 = 1 ∨ i1 = 2 ∨ i1 = 3 := by
    fin_cases i1 <;> simp
  unfold fwdTransPath
  dsimp only
  rcases hi1_cases with rfl | rfl | rfl | rfl
  · rw [(hrest1 _ (σ 1) (hne 1 (by decide))).1,
      (hrest1 _ (σ 2) (hne 2 (by decide))).1,
      (hrest1 _ (σ 3) (hne 3 (by decide))).1,
      hi1, hat1 z hz1]
    group
  · obtain ⟨hc0, hy1⟩ := hrest1 z (σ 0) (hne 0 (by decide))
    rw [hc0,
      (hrest1 _ (σ 2) (hne 2 (by decide))).1,
      (hrest1 _ (σ 3) (hne 3 (by decide))).1,
      hi1, hat1 _ (hy1 hz1)]
    group
  · obtain ⟨hc0, hy1⟩ := hrest1 z (σ 0) (hne 0 (by decide))
    obtain ⟨hc1, hy2⟩ := hrest1 _ (σ 1) (hne 1 (by decide))
    rw [hc0, hc1,
      (hrest1 _ (σ 3) (hne 3 (by decide))).1,
      hi1, hat1 _ (hy2 (hy1 hz1))]
    group
  · obtain ⟨hc0, hy1⟩ := hrest1 z (σ 0) (hne 0 (by decide))
    obtain ⟨hc1, hy2⟩ := hrest1 _ (σ 1) (hne 1 (by decide))
    obtain ⟨hc2, hy3⟩ := hrest1 _ (σ 2) (hne 2 (by decide))
    rw [hc0, hc1, hc2, hi1, hat1 _ (hy3 (hy2 (hy1 hz1)))]
    group

/-- On any doubled 4-torus Nf = 2 * Nc, the odd-seam canonical lift of `su2CoarseTwistEater`
    has zero fine twisted plaquette deficit everywhere and achieves full 192-wire alignment
    (link action 2 * a) on every coarse link, whereas `su2EvenSeamFineEater` has zero fine twisted
    plaquette deficit under unshifted timeTwist 0 yet cancels pairwise across eta 1 = false vs
    eta 1 = true on seam link (0, 0) to zero link action for every v in SU(2). -/
theorem su2_evenSeam_frustrates_stapledLinkAct_zero_while_oddSeam_aligns
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) :
    let z₁ : Fin 4 → SU2Group := Function.update 1 1 su2NegOne
    let V_eat : Link4D Nc → SU2Group := su2CoarseTwistEater
    let U_odd : Link4D Nf → SU2Group := canonicalFineField hNf V_eat
    let U_even : Link4D Nf → SU2Group := su2EvenSeamFineEater
    (∀ p : Plaquette4D Nf, oddSeamTwist z₁ p * plaquetteHolonomy4D U_odd p = 1) ∧
    (∀ ℓ : Link4D Nc,
      stapledLinkAct su2GaugeCarrier.wilsonPlaq a U_odd ℓ (V_eat ℓ) = 2 * a) ∧
    (∀ p : Plaquette4D Nf, timeTwist 0 z₁ p * plaquetteHolonomy4D U_even p = 1) ∧
    (∀ v : SU2Group,
      stapledLinkAct su2GaugeCarrier.wilsonPlaq a U_even ((0 : Site4D Nc), (0 : Fin 4)) v = 0) := by
  intro z₁ V_eat U_odd U_even
  obtain ⟨hwire_odd, hplaq_odd⟩ :=
    canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette hNf z₁ V_eat
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  refine ⟨?_, ?_, su2CoarseTwistEater_flat, ?_⟩
  · intro ⟨y, pq⟩
    have hy : y = blockSite4D (Nf := Nf) ((blockSiteEquiv hNf).symm y).1
        ((blockSiteEquiv hNf).symm y).2 :=
      ((blockSiteEquiv hNf).apply_symm_apply y).symm
    rw [hy, hplaq_odd]
    split_ifs
    · exact su2CoarseTwistEater_flat _
    · rfl
  · intro ℓ
    rw [stapledLinkAct_def]
    have hsum : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          su2GaugeCarrier.wilsonPlaq ((stapledPathHolonomy U_odd ℓ η σ)⁻¹ * V_eat ℓ) =
        ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (2 : ℝ) := by
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hwire_odd ℓ hη σ, inv_mul_cancel, su2WilPlaq_one]
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D, nsmul_eq_mul]
    ring
  · intro v
    rw [stapledLinkAct_def]
    have hpath_even : ∀ {η : Fin 4 → Bool}, η ∈ faceOffsets4D (0 : Fin 4) →
        ∀ σ : Equiv.Perm (Fin 4),
          stapledPathHolonomy U_even ((0 : Site4D Nc), (0 : Fin 4)) η σ =
            bif η 1 then su2NegOne * ClayYangMillsDefs.su2DiagI
            else ClayYangMillsDefs.su2DiagI := by
      intro η hη σ
      have hη0 : η 0 = false := (Finset.mem_filter.mp hη).2
      have hz0_1 : (dblSite4D (Nf := Nf) (0 : Site4D Nc)) 1 = 0 := by simp [dblSite4D]
      have hz1_1 : (dblSite4D (Nf := Nf) (shiftSite4D (0 : Site4D Nc) 0)) 1 = 0 := by
        have hs : (shiftSite4D (0 : Site4D Nc) 0) 1 = 0 := by simp [shiftSite4D]
        simp [dblSite4D, hs]
      have hblk0 : (blockSite4D (Nf := Nf) (0 : Site4D Nc) η) 0 = 0 := by
        simp [blockSite4D, dblSite4D, fineOffset, hη0, boolStep]
      have hsh0_ne : (shiftSite4D (blockSite4D (Nf := Nf) (0 : Site4D Nc) η) 0) 0 ≠ 0 := by
        have hpos_c : 0 < Nc 0 := NeZero.pos (Nc 0)
        have hgt1 : 1 < Nf 0 := by have := hNf 0; omega
        let _ : Fact (1 < Nf 0) := ⟨hgt1⟩
        simp [shiftSite4D, hblk0]
      have hlong :
          longTwoStep U_even (blockSite4D (Nf := Nf) (0 : Site4D Nc) η) 0 =
            ClayYangMillsDefs.su2DiagI := by
        unfold longTwoStep U_even su2EvenSeamFineEater
        rw [su2CoarseTwistEater_zero, su2CoarseTwistEater_zero]
        simp [hblk0, hsh0_ne]
      unfold stapledPathHolonomy
      dsimp only
      rw [fwdTransPath_su2EvenSeam_at_zero1 hz0_1 hη0 σ,
        fwdTransPath_su2EvenSeam_at_zero1 hz1_1 hη0 σ, hlong]
      cases η 1
      · simp only [Bool.cond_false]; group
      · simp only [Bool.cond_true, su2J_conj_su2DiagI]
    let S_false : Finset (Fin 4 → Bool) := (faceOffsets4D 0).filter fun η ↦ η 1 = false
    let S_true : Finset (Fin 4 → Bool) := (faceOffsets4D 0).filter fun η ↦ η 1 = true
    have hunion : faceOffsets4D (0 : Fin 4) = S_false ∪ S_true := by
      ext η
      simp only [S_false, S_true, Finset.mem_union, Finset.mem_filter]
      cases η 1 <;> simp
    have hdisj : Disjoint S_false S_true := by
      rw [Finset.disjoint_left]
      intro η h1 h2
      have hf := (Finset.mem_filter.mp h1).2
      have ht := (Finset.mem_filter.mp h2).2
      exact Bool.false_ne_true (hf.symm.trans ht)
    have hcard_S : S_false.card = 4 ∧ S_true.card = 4 := by decide
    set c_val : ℝ := su2GaugeCarrier.wilsonPlaq ((ClayYangMillsDefs.su2DiagI)⁻¹ * v)
    have hneg_val :
        su2GaugeCarrier.wilsonPlaq ((su2NegOne * ClayYangMillsDefs.su2DiagI)⁻¹ * v) = -c_val := by
      have hinv_neg :
          (su2NegOne * ClayYangMillsDefs.su2DiagI)⁻¹ * v =
            su2NegOne * ((ClayYangMillsDefs.su2DiagI)⁻¹ * v) := by
        have hcomm :
            (ClayYangMillsDefs.su2DiagI)⁻¹ * su2NegOne =
              su2NegOne * (ClayYangMillsDefs.su2DiagI)⁻¹ :=
          Subgroup.mem_center_iff.mp ((su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)) _
        have hinv1 : su2NegOne⁻¹ = su2NegOne :=
          inv_eq_of_mul_eq_one_right su2NegOne_mul_self
        rw [mul_inv_rev, hinv1, mul_assoc, ← mul_assoc (ClayYangMillsDefs.su2DiagI)⁻¹, hcomm,
          mul_assoc]
      rw [hinv_neg, su2WilPlaq_negOne_mul]
    rw [hunion, Finset.sum_union hdisj]
    have hsf : ∑ η ∈ S_false, ∑ σ : Equiv.Perm (Fin 4),
          su2GaugeCarrier.wilsonPlaq
            ((stapledPathHolonomy U_even ((0 : Site4D Nc), (0 : Fin 4)) η σ)⁻¹ * v) =
        ∑ _η ∈ S_false, ∑ _σ : Equiv.Perm (Fin 4), c_val := by
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      have hmem := (Finset.mem_filter.mp hη).1
      have hf := (Finset.mem_filter.mp hη).2
      rw [hpath_even hmem σ, hf]
      rfl
    have hst : ∑ η ∈ S_true, ∑ σ : Equiv.Perm (Fin 4),
          su2GaugeCarrier.wilsonPlaq
            ((stapledPathHolonomy U_even ((0 : Site4D Nc), (0 : Fin 4)) η σ)⁻¹ * v) =
        ∑ _η ∈ S_true, ∑ _σ : Equiv.Perm (Fin 4), (-c_val) := by
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      have hmem := (Finset.mem_filter.mp hη).1
      have ht := (Finset.mem_filter.mp hη).2
      rw [hpath_even hmem σ, ht, Bool.cond_true, hneg_val]
    rw [hsf, hst]
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_S.1, hcard_S.2,
      nsmul_eq_mul]
    ring

section TwistedStapledPushforward

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Coarse twisted Boltzmann weight obtained by pushing `oddSeamTwist` Boltzmann weights forward
    along the 192-path covariant Markov kernel. -/
def twCoarseBoltzmann4D {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
      twBoltzmann s β (oddSeamTwist z) U ∂(linkHaar4D G Nf)

/-- Ratio of `twCoarseBoltzmann4D` to the target coarse twisted weight. -/
def twDecoration {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β b : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) : ℝ :=
  twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V /
    twBoltzmann s b (timeTwist 0 z) V

/-- Twisted coarse polymer remainder log(`twDecoration`). -/
def twPolymerRem {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β b : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) : ℝ :=
  Real.log (twDecoration G (Nf := Nf) (Nc := Nc) s a β b z V)

private lemma continuous_twCoarseBoltzmann4D
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (z : Fin 4 → G) :
    Continuous (twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z) := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        twBoltzmann s β (oddSeamTwist z) p.2 :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_twBoltzmann G hs β (oddSeamTwist z)).comp continuous_snd)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hjoint.continuousOn
  exact continuous_iff_continuousAt.mpr fun V₀ ↦
    continuousAt_of_dominated
      (F := fun (V : Link4D Nc → G) (U : Link4D Nf → G) ↦
        stapledBlockKer G s a U V * twBoltzmann s β (oddSeamTwist z) U)
      (bound := fun _ ↦ M)
      (Eventually.of_forall fun V ↦
        (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun V ↦
        Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
      (integrable_const M)
      (Eventually.of_forall fun U ↦
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma twCoarseBoltzmann4D_pos
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    0 < twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  let f : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β (oddSeamTwist z) U
  have hf_cont : Continuous f :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)).mul
      (continuous_twBoltzmann G hs β (oddSeamTwist z))
  have hf_pos : ∀ U, 0 < f U := fun U ↦
    mul_pos (stapledBlockKer_pos G hs a U V) (twBoltzmann_pos s β (oddSeamTwist z) U)
  obtain ⟨U_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hle : (∫ _ : Link4D Nf → G, f U_min ∂(linkHaar4D G Nf)) ≤
      ∫ U : Link4D Nf → G, f U ∂(linkHaar4D G Nf) :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun U ↦ hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le (hf_pos U_min) hle

private lemma exp_twPolymerRem
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (z : Fin 4 → G) :
    Continuous (twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z) ∧
    ∀ V : Link4D Nc → G,
      Real.exp (twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z V) =
        twDecoration G (Nf := Nf) (Nc := Nc) s a β b z V := by
  have hdec_pos : ∀ V : Link4D Nc → G,
      0 < twDecoration G (Nf := Nf) (Nc := Nc) s a β b z V := fun V ↦
    div_pos (twCoarseBoltzmann4D_pos G hs a β z V) (twBoltzmann_pos s b (timeTwist 0 z) V)
  have hdec_cont : Continuous (twDecoration G (Nf := Nf) (Nc := Nc) s a β b z) :=
    (continuous_twCoarseBoltzmann4D G hs a β z).div
      (continuous_twBoltzmann G hs b (timeTwist 0 z))
      (fun V ↦ (twBoltzmann_pos s b (timeTwist 0 z) V).ne')
  exact ⟨Continuous.log hdec_cont fun V ↦ (hdec_pos V).ne',
    fun V ↦ Real.exp_log (hdec_pos V)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma twBoltzmann_gauge_inv_of_central
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {ζ : Plaquette4D N → G} (hζ : ∀ p, ζ p ∈ Subgroup.center G)
    (g : Site4D N → G) (U : Link4D N → G) :
    twBoltzmann s β ζ (gaugeTransform4D g U) = twBoltzmann s β ζ U := by
  unfold twBoltzmann
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_gaugeTransform g U p]
  have hcomm : ζ p * (g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹) =
      g p.1 * (ζ p * plaquetteHolonomy4D U p) * (g p.1)⁻¹ := by
    have hc := Subgroup.mem_center_iff.mp (hζ p) (g p.1)
    calc ζ p * (g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹)
        = (ζ p * g p.1) * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by group
      _ = (g p.1 * ζ p) * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by rw [← hc]
      _ = g p.1 * (ζ p * plaquetteHolonomy4D U p) * (g p.1)⁻¹ := by group
  rw [hcomm, hs_conj]

omit [T2Space G] in
/-- Full coarse gauge invariance of `twCoarseBoltzmann4D`, `twDecoration`, and `twPolymerRem`
    for every central twist vector z. -/
theorem twCoarseBoltzmann4D_gauge_inv
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β b : ℝ) {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z (gaugeTransform4D g_c V) =
      twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V ∧
    twDecoration G (Nf := Nf) (Nc := Nc) s a β b z (gaugeTransform4D g_c V) =
      twDecoration G (Nf := Nf) (Nc := Nc) s a β b z V ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z (gaugeTransform4D g_c V) =
      twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z V := by
  set g : Site4D Nf → G := fineLiftGauge g_c
  have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
  have hcb : twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z (gaugeTransform4D g_c V) =
      twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V := by
    unfold twCoarseBoltzmann4D
    set me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
      measurePreserving_gaugeTransform4D G (N := Nf) g
    conv_lhs =>
      rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D g_c V) *
        twBoltzmann s β (oddSeamTwist z) (gaugeTransform4D g U) = _
    rw [← hgc, stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
      twBoltzmann_gauge_inv_of_central G hs_conj β (oddSeamTwist_mem_center hz) g U]
  have hdec : twDecoration G (Nf := Nf) (Nc := Nc) s a β b z (gaugeTransform4D g_c V) =
      twDecoration G (Nf := Nf) (Nc := Nc) s a β b z V := by
    unfold twDecoration
    rw [hcb, twBoltzmann_gauge_inv_of_central G hs_conj b (timeTwist_mem_center 0 hz) g_c V]
  exact ⟨hcb, hdec, congrArg Real.log hdec⟩

omit [T2Space G] in
/-- Single-piece coarse gauge-change theorem (including at the twist seam X0 = 0): rotating one
    coarse site X0 by h in G leaves `twCoarseBoltzmann4D` and `twPolymerRem` unchanged. -/
theorem twCoarseBoltzmann4D_singleSite_gauge_inv
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ u w : G, s (u * w * u⁻¹) = s w)
    (a β b : ℝ) {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G)
    (X₀ : Site4D Nc) (h : G) (V : Link4D Nc → G) :
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z
        (gaugeTransform4D (Function.update 1 X₀ h) V) =
      twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z
        (gaugeTransform4D (Function.update 1 X₀ h) V) =
      twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z V := by
  have hall := twCoarseBoltzmann4D_gauge_inv G hNf hs hs_conj a β b hz
    (Function.update 1 X₀ h) V
  exact ⟨hall.1, hall.2.2⟩

/-- Unit-Jacobian spanning-tree gauge reduction of `twCoarseBoltzmann4D` from 64 |Nc| fine links
    to the 49 |Nc| dynamical non-tree links. -/
theorem twCoarseBoltzmann4D_eq_nonTree_integral
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G) (V : Link4D Nc → G) :
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V =
      ∫ W : NonTreeLink4D Nc Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) V *
          twBoltzmann s β (oddSeamTwist z) (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf) := by
  unfold twCoarseBoltzmann4D
  refine integral_linkHaar4D_eq_nonTree_integral G hNf ?_ fun g hgc U ↦ ?_
  · exact ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_id.prodMk continuous_const)).mul
      (continuous_twBoltzmann G hs β (oddSeamTwist z))
  · rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hgc U V,
      twBoltzmann_gauge_inv_of_central G hs_conj β (oddSeamTwist_mem_center hz) g U]

end TwistedStapledPushforward

/-! ## Section 2. Twisted block-step partition, Duhamel tilt shift, circle foil, and dyadic step -/

section TwistedBlockStepAndConsumer

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Integrating `twCoarseBoltzmann4D` over the coarse torus Nc reproduces the fine 't Hooft
    twisted partition function Zt identically. -/
theorem Zt_eq_integral_twCoarseBoltzmann4D
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (z : Fin 4 → G) :
    (∫ V : Link4D Nc → G,
        twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V ∂(linkHaar4D G Nc)) =
      Zt G s β Nf z := by
  rw [← twPartition_oddSeamTwist_eq_Zt G s β Nf z]
  unfold twCoarseBoltzmann4D twPartition
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        twBoltzmann s β (oddSeamTwist z) p.2 :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_twBoltzmann G hs β (oddSeamTwist z)).comp continuous_snd)
  have hint : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        twBoltzmann s β (oddSeamTwist z) p.2)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ V : Link4D Nc → G,
      ∫ U : Link4D Nf → G,
        stapledBlockKer G s a U V * twBoltzmann s β (oddSeamTwist z) U ∂(linkHaar4D G Nf)
          ∂(linkHaar4D G Nc)) = _
  rw [← MeasureTheory.integral_prod _ hint, MeasureTheory.integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]

omit [T2Space G] [SecondCountableTopology G] in
/-- Degenerate checks at trivial twist z = 1, zero sharpness a = 0, and zero coupling
    beta = 0, b = 0. -/
theorem twCoarseBoltzmann4D_degenerate_checks
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β b : ℝ) (z : Fin 4 → G) (V : Link4D Nc → G) :
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β 1 V =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b 1 V =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V ∧
    twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s 0 β z V = Zt G s β Nf z ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s a 0 0 z V =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s 0 0 V ∧
    twPolymerRem G (Nf := Nf) (Nc := Nc) s 0 0 0 z V = 0 := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  have hodd1 : (oddSeamTwist (1 : Fin 4 → G) : Plaquette4D Nf → G) = 1 :=
    funext oddSeamTwist_one
  have htw1 : (timeTwist 0 (1 : Fin 4 → G) : Plaquette4D Nc → G) = 1 :=
    funext (timeTwist_one 0)
  have hcb1 : twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β 1 V =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
    unfold twCoarseBoltzmann4D coarseBoltzmann4D
    rw [hodd1]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [twBoltzmann_one])
  have hrem1 : twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b 1 V =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V := by
    unfold twPolymerRem twDecoration polymerRem decoration
    rw [hcb1, htw1, twBoltzmann_one]
  have ha0 : ∀ γ : ℝ,
      twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s 0 γ z V = Zt G s γ Nf z := by
    intro γ
    have hker0 : ∀ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V = 1 := fun U ↦ by
      unfold stapledBlockKer stapledLinkKer stapledLinkNorm
      refine Finset.prod_eq_one fun ℓ _ ↦ ?_
      have hact0 : ∀ w : G, stapledLinkAct s 0 U ℓ w = 0 := fun w ↦ by
        rw [stapledLinkAct_def]; simp
      have : IsProbabilityMeasure (probHaar G) := inferInstance
      simp_rw [hact0, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, div_one]
    rw [← twPartition_oddSeamTwist_eq_Zt G s γ Nf z]
    unfold twCoarseBoltzmann4D twPartition
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [hker0 U, one_mul])
  have hzero_eq : twPolymerRem G (Nf := Nf) (Nc := Nc) s a 0 0 z V =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s 0 0 V := by
    unfold twPolymerRem twDecoration polymerRem decoration twCoarseBoltzmann4D coarseBoltzmann4D
      twBoltzmann wilsonBoltzmann4D wilsonAction4D
    simp only [zero_mul, Real.exp_zero]
  have ha0_zero : twPolymerRem G (Nf := Nf) (Nc := Nc) s 0 0 0 z V = 0 := by
    unfold twPolymerRem twDecoration
    rw [ha0 0, (periodicTwistRatio_zero_and_trivialTwist G s Nf z 0).1]
    unfold twBoltzmann
    simp only [zero_mul, Real.exp_zero, div_one, Real.log_one]
  exact ⟨hcb1, hrem1, ha0 β, hzero_eq, ha0_zero⟩

/-- Coarse twisted partition function tilted by t * R(V) along t in [0, 1]. -/
def tiltedTwPartition4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (b : ℝ) (z : Fin 4 → G) (R : (Link4D Nc → G) → ℝ) (t : ℝ) : ℝ :=
  ∫ V : Link4D Nc → G,
    twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R V) ∂(linkHaar4D G Nc)

/-- Coarse twisted expectation tilted by t * R(V) along t in [0, 1]. -/
def tiltedTwExpect4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (b : ℝ) (z : Fin 4 → G) (R : (Link4D Nc → G) → ℝ) (t : ℝ)
    (F : (Link4D Nc → G) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → G,
      twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R V) * F V ∂(linkHaar4D G Nc)) /
    tiltedTwPartition4D G s b z R t

private lemma tiltedTwPartition4D_pos {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) (z : Fin 4 → G)
    {R : (Link4D Nc → G) → ℝ} (hR : Continuous R) (t : ℝ) :
    0 < tiltedTwPartition4D G s b z R t := by
  have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
  let f : (Link4D Nc → G) → ℝ := fun V ↦
    twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R V)
  have hf_cont : Continuous f :=
    (continuous_twBoltzmann G hs b (timeTwist 0 z)).mul
      (Real.continuous_exp.comp (continuous_const.mul hR))
  have hf_pos : ∀ V, 0 < f V := fun V ↦
    mul_pos (twBoltzmann_pos s b (timeTwist 0 z) V) (Real.exp_pos _)
  obtain ⟨V_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hle : (∫ _ : Link4D Nc → G, f V_min ∂(linkHaar4D G Nc)) ≤
      ∫ V : Link4D Nc → G, f V ∂(linkHaar4D G Nc) :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun V ↦ hmin (Set.mem_univ V))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le (hf_pos V_min) hle

private lemma hasDerivAt_log_tiltedTwPartition4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) (z : Fin 4 → G)
    {R : (Link4D Nc → G) → ℝ} (hR : Continuous R) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (tiltedTwPartition4D G s b z R t))
      (tiltedTwExpect4D G s b z R t₀ R) t₀ := by
  have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
  have hw_cont : Continuous (twBoltzmann s b (timeTwist (N := Nc) 0 z)) :=
    continuous_twBoltzmann G hs b (timeTwist (N := Nc) 0 z)
  obtain ⟨W₀, hW₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  obtain ⟨R₀, hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  set W_max : ℝ := max W₀ 0
  set R_max : ℝ := max R₀ 0
  have hW_bd : ∀ V : Link4D Nc → G, |twBoltzmann s b (timeTwist 0 z) V| ≤ W_max := fun V ↦ by
    have h1 := hW₀ V (Set.mem_univ V)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left W₀ 0)
  have hR_bd : ∀ V : Link4D Nc → G, |R V| ≤ R_max := fun V ↦ by
    have h1 := hR₀ V (Set.mem_univ V)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left R₀ 0)
  have hZ_deriv : HasDerivAt (tiltedTwPartition4D G s b z R)
      (∫ V : Link4D Nc → G,
        twBoltzmann s b (timeTwist 0 z) V * Real.exp (t₀ * R V) * R V ∂(linkHaar4D G Nc)) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G Nc)
      (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
        twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R V))
      (F' := fun (t : ℝ) (V : Link4D Nc → G) ↦
        twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R V) * R V)
      (x₀ := t₀) (bound := fun _ ↦ W_max * Real.exp ((|t₀| + 1) * R_max) * R_max)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun t ↦
        (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hR))).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G
        (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hR))))
      ((hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hR))).mul hR
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun V t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
        have hexp : Real.exp (t * R V) ≤ Real.exp ((|t₀| + 1) * R_max) := by
          apply Real.exp_le_exp.mpr
          calc t * R V ≤ |t * R V| := le_abs_self _
            _ = |t| * |R V| := abs_mul _ _
            _ ≤ (|t₀| + 1) * R_max :=
              mul_le_mul ht1 (hR_bd V) (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |twBoltzmann s b (timeTwist 0 z) V| * Real.exp (t * R V) ≤
            W_max * Real.exp ((|t₀| + 1) * R_max) :=
          mul_le_mul (hW_bd V) hexp (Real.exp_pos _).le (le_max_right W₀ 0)
        exact mul_le_mul h1 (hR_bd V) (abs_nonneg _) (by positivity))
      (integrable_const _)
      (Eventually.of_forall fun V t _ ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ * R V) (R V) t := by
          simpa using (hasDerivAt_id t).mul_const (R V)
        have h2 := h1.exp.const_mul (twBoltzmann s b (timeTwist 0 z) V)
        simpa [mul_assoc] using h2)).2
  exact hZ_deriv.log (tiltedTwPartition4D_pos G hs b z hR t₀).ne'

/-- Any configuration-independent bulk constant c_bulk added to both the twisted and untwisted
    coarse remainders on the same coarse torus Nc cancels identically from the tilted-Gibbs
    expectation difference at every t in R. -/
theorem twPolymerRem_bulk_cancels
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) (z : Fin 4 → G)
    {R₁ R₂ : (Link4D Nc → G) → ℝ} (hR₁ : Continuous R₁) (hR₂ : Continuous R₂)
    (c_bulk t : ℝ) :
    tiltedTwExpect4D G s b z (fun V ↦ R₁ V + c_bulk) t (fun V ↦ R₁ V + c_bulk) -
        tiltedExpect4D G s b (fun V ↦ R₂ V + c_bulk) t (fun V ↦ R₂ V + c_bulk) =
      tiltedTwExpect4D G s b z R₁ t R₁ - tiltedExpect4D G s b R₂ t R₂ := by
  have hec_ne : Real.exp (t * c_bulk) ≠ 0 := (Real.exp_pos _).ne'
  have htb : ∀ (R' : (Link4D Nc → G) → ℝ) (V : Link4D Nc → G),
      tiltedBoltzmann4D G s b R' t V = wilsonBoltzmann4D s b V * Real.exp (t * R' V) :=
    fun R' V ↦ by unfold tiltedBoltzmann4D wilsonBoltzmann4D; exact Real.exp_add _ _
  have htw_part : tiltedTwPartition4D G s b z (fun V ↦ R₁ V + c_bulk) t =
      Real.exp (t * c_bulk) * tiltedTwPartition4D G s b z R₁ t := by
    unfold tiltedTwPartition4D
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [mul_add, Real.exp_add]
    ring
  have hZ1_ne : tiltedTwPartition4D G s b z R₁ t ≠ 0 :=
    (tiltedTwPartition4D_pos G hs b z hR₁ t).ne'
  have htw_exp : tiltedTwExpect4D G s b z (fun V ↦ R₁ V + c_bulk) t (fun V ↦ R₁ V + c_bulk) =
      tiltedTwExpect4D G s b z R₁ t R₁ + c_bulk := by
    unfold tiltedTwExpect4D
    rw [htw_part]
    have hnum : (∫ V : Link4D Nc → G,
          twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * (R₁ V + c_bulk)) *
            (R₁ V + c_bulk) ∂(linkHaar4D G Nc)) =
        Real.exp (t * c_bulk) *
          ((∫ V : Link4D Nc → G,
              twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R₁ V) * R₁ V
                ∂(linkHaar4D G Nc)) +
            c_bulk * tiltedTwPartition4D G s b z R₁ t) := by
      have hw : Continuous fun V : Link4D Nc → G ↦
          twBoltzmann s b (timeTwist (N := Nc) 0 z) V * Real.exp (t * R₁ V) :=
        (continuous_twBoltzmann G hs b (timeTwist (N := Nc) 0 z)).mul
          (Real.continuous_exp.comp (continuous_const.mul hR₁))
      have hint1 : Integrable
          (fun V : Link4D Nc → G ↦
            twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R₁ V) * R₁ V)
          (linkHaar4D G Nc) :=
        integrable_continuous_linkHaar4D G (hw.mul hR₁)
      have hint2 : Integrable
          (fun V : Link4D Nc → G ↦
            c_bulk * (twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R₁ V)))
          (linkHaar4D G Nc) :=
        integrable_continuous_linkHaar4D G
          ((continuous_const : Continuous fun _ : Link4D Nc → G ↦ c_bulk).mul hw)
      have hrew : (fun V : Link4D Nc → G ↦
            twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * (R₁ V + c_bulk)) *
              (R₁ V + c_bulk)) =
          fun V ↦ Real.exp (t * c_bulk) *
            (twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R₁ V) * R₁ V +
              c_bulk * (twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * R₁ V))) := by
        funext V
        have hexp : Real.exp (t * (R₁ V + c_bulk)) =
            Real.exp (t * R₁ V) * Real.exp (t * c_bulk) := by
          rw [mul_add, Real.exp_add]
        rw [hexp]
        ring
      rw [hrew, integral_const_mul, integral_add hint1 hint2, integral_const_mul]
      rfl
    rw [hnum, mul_div_mul_left _ _ hec_ne, add_div, mul_div_cancel_right₀ _ hZ1_ne]
  have huntw_part : tiltedPartition4D G s b (fun V ↦ R₂ V + c_bulk) t =
      Real.exp (t * c_bulk) * tiltedPartition4D G s b R₂ t := by
    unfold tiltedPartition4D
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [htb, htb]
    have hexp : Real.exp (t * (R₂ V + c_bulk)) =
        Real.exp (t * R₂ V) * Real.exp (t * c_bulk) := by
      rw [mul_add, Real.exp_add]
    rw [hexp]
    ring
  have hZ2_ne : tiltedPartition4D G s b R₂ t ≠ 0 :=
    (tiltedPartition4D_pos G hs b hR₂ t).ne'
  have huntw_exp : tiltedExpect4D G s b (fun V ↦ R₂ V + c_bulk) t (fun V ↦ R₂ V + c_bulk) =
      tiltedExpect4D G s b R₂ t R₂ + c_bulk := by
    unfold tiltedExpect4D
    simp_rw [htb]
    rw [huntw_part]
    have hnum : (∫ V : Link4D Nc → G,
          wilsonBoltzmann4D s b V * Real.exp (t * (R₂ V + c_bulk)) *
            (R₂ V + c_bulk) ∂(linkHaar4D G Nc)) =
        Real.exp (t * c_bulk) *
          ((∫ V : Link4D Nc → G,
              wilsonBoltzmann4D s b V * Real.exp (t * R₂ V) * R₂ V
                ∂(linkHaar4D G Nc)) +
            c_bulk * tiltedPartition4D G s b R₂ t) := by
      have hw : Continuous fun V : Link4D Nc → G ↦
          wilsonBoltzmann4D s b V * Real.exp (t * R₂ V) :=
        (continuous_wilsonBoltzmann4D G hs b).mul
          (Real.continuous_exp.comp (continuous_const.mul hR₂))
      have hint1 : Integrable
          (fun V : Link4D Nc → G ↦ wilsonBoltzmann4D s b V * Real.exp (t * R₂ V) * R₂ V)
          (linkHaar4D G Nc) :=
        integrable_continuous_linkHaar4D G (hw.mul hR₂)
      have hint2 : Integrable
          (fun V : Link4D Nc → G ↦ c_bulk * (wilsonBoltzmann4D s b V * Real.exp (t * R₂ V)))
          (linkHaar4D G Nc) :=
        integrable_continuous_linkHaar4D G
          ((continuous_const : Continuous fun _ : Link4D Nc → G ↦ c_bulk).mul hw)
      have hrew : (fun V : Link4D Nc → G ↦
            wilsonBoltzmann4D s b V * Real.exp (t * (R₂ V + c_bulk)) *
              (R₂ V + c_bulk)) =
          fun V ↦ Real.exp (t * c_bulk) *
            (wilsonBoltzmann4D s b V * Real.exp (t * R₂ V) * R₂ V +
              c_bulk * (wilsonBoltzmann4D s b V * Real.exp (t * R₂ V))) := by
        funext V
        have hexp : Real.exp (t * (R₂ V + c_bulk)) =
            Real.exp (t * R₂ V) * Real.exp (t * c_bulk) := by
          rw [mul_add, Real.exp_add]
        rw [hexp]
        ring
      have hpart_eq : (∫ V : Link4D Nc → G,
            wilsonBoltzmann4D s b V * Real.exp (t * R₂ V) ∂(linkHaar4D G Nc)) =
          tiltedPartition4D G s b R₂ t := by
        unfold tiltedPartition4D
        exact integral_congr_ae (Eventually.of_forall fun V ↦ (htb R₂ V).symm)
      rw [hrew, integral_const_mul, integral_add hint1 hint2, integral_const_mul, hpart_eq]
    rw [hnum, mul_div_mul_left _ _ hec_ne, add_div, mul_div_cancel_right₀ _ hZ2_ne]
  rw [htw_exp, huntw_exp]
  ring

/-- Exact Duhamel tilted-Gibbs block-step identity for the 't Hooft periodic twist ratio between
    fine torus Nf at coupling beta and coarse torus Nc at coupling b. -/
theorem log_periodicTwistRatio_double_div_eq_tilted_integral
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (z : Fin 4 → G) :
    let twR := twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z
    let untwR := polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b
    Real.log (periodicTwistRatio G s β Nf z / periodicTwistRatio G s b Nc z) =
      ∫ t in (0 : ℝ)..1,
        (tiltedTwExpect4D G s b z twR t twR - tiltedExpect4D G s b untwR t untwR) := by
  intro twR untwR
  obtain ⟨htwR_cont, htwR_exp⟩ := exp_twPolymerRem G (Nf := Nf) (Nc := Nc) hs a β b z
  obtain ⟨huntwR_cont, huntwR_exp⟩ := exp_polymerRem_stapled G (Nf := Nf) (Nc := Nc) hs a β b
  let g : ℝ → ℝ := fun t ↦
    Real.log (tiltedTwPartition4D G s b z twR t) - Real.log (tiltedPartition4D G s b untwR t)
  let g' : ℝ → ℝ := fun t ↦
    tiltedTwExpect4D G s b z twR t twR - tiltedExpect4D G s b untwR t untwR
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    (hasDerivAt_log_tiltedTwPartition4D G hs b z htwR_cont t).sub
      (hasDerivAt_log_tiltedPartition4D G hs b huntwR_cont t)
  have hg'_cont : Continuous g' := by
    have hc1 : Continuous fun t : ℝ ↦ tiltedTwExpect4D G s b z twR t twR := by
      unfold tiltedTwExpect4D tiltedTwPartition4D
      have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
      have hnum_c : Continuous fun t : ℝ ↦
          ∫ V : Link4D Nc → G,
            twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * twR V) * twR V
              ∂(linkHaar4D G Nc) := by
        have hj : Continuous fun p : ℝ × (Link4D Nc → G) ↦
            twBoltzmann s b (timeTwist 0 z) p.2 * Real.exp (p.1 * twR p.2) * twR p.2 :=
          (((continuous_twBoltzmann G hs b (timeTwist 0 z)).comp continuous_snd).mul
            (Real.continuous_exp.comp (continuous_fst.mul (htwR_cont.comp continuous_snd)))).mul
            (htwR_cont.comp continuous_snd)
        exact continuous_iff_continuousAt.mpr fun t₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj.continuousOn
          exact (hasDerivAt_log_tiltedTwPartition4D G hs b z htwR_cont t₀ |> fun _ ↦
            continuousAt_of_dominated
              (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
                twBoltzmann s b (timeTwist 0 z) V * Real.exp (t * twR V) * twR V)
              (bound := fun _ ↦ B)
              (Eventually.of_forall fun t ↦
                (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
                Eventually.of_forall fun V ↦ hB (t, V) ⟨ht, Set.mem_univ V⟩)
              (integrable_const B)
              (Eventually.of_forall fun V ↦
                (hj.comp (continuous_id.prodMk continuous_const)).continuousAt))
      have hden_c : Continuous fun t : ℝ ↦ tiltedTwPartition4D G s b z twR t :=
        Differentiable.continuous fun t ↦
          ((hasDerivAt_log_tiltedTwPartition4D G hs b z htwR_cont t).exp.congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦
              (Real.exp_log (tiltedTwPartition4D_pos G hs b z htwR_cont τ)).symm)).differentiableAt
      exact hnum_c.div hden_c fun t ↦ (tiltedTwPartition4D_pos G hs b z htwR_cont t).ne'
    have hc2 : Continuous fun t : ℝ ↦ tiltedExpect4D G s b untwR t untwR := by
      unfold tiltedExpect4D
      have htb : ∀ (τ : ℝ) (V : Link4D Nc → G),
          tiltedBoltzmann4D G s b untwR τ V =
            wilsonBoltzmann4D s b V * Real.exp (τ * untwR V) :=
        fun τ V ↦ by unfold tiltedBoltzmann4D wilsonBoltzmann4D; exact Real.exp_add _ _
      simp_rw [htb]
      have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
      have hnum_c : Continuous fun t : ℝ ↦
          ∫ V : Link4D Nc → G,
            wilsonBoltzmann4D s b V * Real.exp (t * untwR V) * untwR V ∂(linkHaar4D G Nc) := by
        have hj : Continuous fun p : ℝ × (Link4D Nc → G) ↦
            wilsonBoltzmann4D s b p.2 * Real.exp (p.1 * untwR p.2) * untwR p.2 :=
          (((continuous_wilsonBoltzmann4D G hs b).comp continuous_snd).mul
            (Real.continuous_exp.comp (continuous_fst.mul (huntwR_cont.comp continuous_snd)))).mul
            (huntwR_cont.comp continuous_snd)
        exact continuous_iff_continuousAt.mpr fun t₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj.continuousOn
          exact continuousAt_of_dominated
            (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
              wilsonBoltzmann4D s b V * Real.exp (t * untwR V) * untwR V)
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun t ↦
              (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
              Eventually.of_forall fun V ↦ hB (t, V) ⟨ht, Set.mem_univ V⟩)
            (integrable_const B)
            (Eventually.of_forall fun V ↦
              (hj.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hden_c : Continuous fun t : ℝ ↦ tiltedPartition4D G s b untwR t :=
        Differentiable.continuous fun t ↦
          ((hasDerivAt_log_tiltedPartition4D G hs b huntwR_cont t).exp.congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦
              (Real.exp_log (tiltedPartition4D_pos G hs b huntwR_cont τ)).symm)).differentiableAt
      exact hnum_c.div hden_c fun t ↦ (tiltedPartition4D_pos G hs b huntwR_cont t).ne'
    exact hc1.sub hc2
  have hint_eq : (∫ t in (0 : ℝ)..1, g' t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg'_cont.intervalIntegrable 0 1)
  rw [hint_eq]
  have htw0 : tiltedTwPartition4D G s b z twR 0 = Zt G s b Nc z := by
    unfold tiltedTwPartition4D Zt twPartition
    exact integral_congr_ae (Eventually.of_forall fun V ↦ by simp)
  have htw1 : tiltedTwPartition4D G s b z twR 1 = Zt G s β Nf z := by
    rw [← Zt_eq_integral_twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) hs a β z]
    unfold tiltedTwPartition4D
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [one_mul, htwR_exp V]
    unfold twDecoration
    exact mul_div_cancel₀ _ (twBoltzmann_pos s b (timeTwist 0 z) V).ne'
  have huntw0 : tiltedPartition4D G s b untwR 0 = wilsonPartition4D G s b Nc :=
    (tilted_at_zero_eq_wilson G s b untwR untwR).1
  have huntw1 : tiltedPartition4D G s b untwR 1 = wilsonPartition4D G s β Nf := by
    rw [← wilsonPartition4D_stapled_eq G (Nf := Nf) (Nc := Nc) hs a β]
    unfold tiltedPartition4D
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    unfold tiltedBoltzmann4D
    rw [Real.exp_add, one_mul, huntwR_exp V]
    unfold decoration wilsonBoltzmann4D
    exact mul_div_cancel₀ _ (Real.exp_pos _).ne'
  have hZtf_pos := CentreFluxSwapSplit4D.Zt_pos G hs β Nf z
  have hZtc_pos := CentreFluxSwapSplit4D.Zt_pos G hs b Nc z
  have hZf_pos := wilsonPartition4D_pos G hs β Nf
  have hZc_pos := wilsonPartition4D_pos G hs b Nc
  have hr_f_pos : 0 < periodicTwistRatio G s β Nf z := div_pos hZtf_pos hZf_pos
  have hr_c_pos : 0 < periodicTwistRatio G s b Nc z := div_pos hZtc_pos hZc_pos
  dsimp only [g]
  rw [htw1, huntw1, htw0, huntw0, Real.log_div hr_f_pos.ne' hr_c_pos.ne']
  unfold periodicTwistRatio
  rw [Real.log_div hZtf_pos.ne' hZf_pos.ne', Real.log_div hZtc_pos.ne' hZc_pos.ne']

/-- Exact decomposition of the same-coupling doubling ratio log(r(2*Nc, beta) / r(Nc, beta)) into
    the RG coupling-shifted Duhamel tilted-Gibbs block-step integral from b = beta - dbeta plus
    the positive-coupling excess-action integral over [beta - dbeta, beta]. -/
theorem log_periodicTwistRatio_sameCoupling_eq_tilted_add_excessIntegral
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β Δβ : ℝ) (z : Fin 4 → G) :
    let b := β - Δβ
    let twR := twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z
    let untwR := polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b
    Real.log (periodicTwistRatio G s β Nf z / periodicTwistRatio G s β Nc z) =
      (∫ t in (0 : ℝ)..1,
        (tiltedTwExpect4D G s b z twR t twR - tiltedExpect4D G s b untwR t untwR)) +
      ∫ u in b..β, periodicVortexExcessAction G s u Nc z := by
  intro b twR untwR
  have hstep := log_periodicTwistRatio_double_div_eq_tilted_integral G
    (Nf := Nf) (Nc := Nc) hs a β b z
  have hfun_cont : Continuous fun u : ℝ ↦ periodicVortexExcessAction G s u Nc z := by
    have hnum_tw : ∀ ζ : Plaquette4D Nc → G,
        Continuous fun u : ℝ ↦ twExpect G s u Nc ζ (twPlaqSum s ζ) := fun ζ ↦ by
      have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
      have hSc : Continuous (twPlaqSum s ζ) :=
        continuous_finsetSum Finset.univ fun p _ ↦
          hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))
      have hj : Continuous fun q : ℝ × (Link4D Nc → G) ↦
          twBoltzmann s q.1 ζ q.2 * twPlaqSum s ζ q.2 :=
        (Real.continuous_exp.comp (continuous_fst.mul (hSc.comp continuous_snd))).mul
          (hSc.comp continuous_snd)
      have hnum_c : Continuous fun u : ℝ ↦
          ∫ V : Link4D Nc → G, twBoltzmann s u ζ V * twPlaqSum s ζ V ∂(linkHaar4D G Nc) :=
        continuous_iff_continuousAt.mpr fun u₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := u₀ - 1) (b := u₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj.continuousOn
          exact continuousAt_of_dominated
            (F := fun (u : ℝ) (V : Link4D Nc → G) ↦ twBoltzmann s u ζ V * twPlaqSum s ζ V)
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun u ↦
              (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun u hu ↦
              Eventually.of_forall fun V ↦ hB (u, V) ⟨hu, Set.mem_univ V⟩)
            (integrable_const B)
            (Eventually.of_forall fun V ↦
              (hj.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hden_c : Continuous fun u : ℝ ↦ twPartition G s u Nc ζ :=
        Differentiable.continuous fun u ↦ (hasDerivAt_twPartition G hs u Nc ζ).differentiableAt
      exact hnum_c.div hden_c fun u ↦ (twPartition_pos G hs u Nc ζ).ne'
    have h1 : ∀ u : ℝ, ymExpect4D G s u Nc (twPlaqSum s 1) =
        twExpect G s u Nc 1 (twPlaqSum s 1) := fun u ↦ by
      unfold ymExpect4D twExpect
      rw [twPartition_one]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun V ↦ by dsimp only; rw [twBoltzmann_one])
    unfold periodicVortexExcessAction
    simp_rw [h1]
    exact (hnum_tw 1).sub (hnum_tw (timeTwist 0 z))
  have hexc : (∫ u in b..β, periodicVortexExcessAction G s u Nc z) =
      Real.log (periodicTwistRatio G s b Nc z) - Real.log (periodicTwistRatio G s β Nc z) := by
    have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.log (periodicTwistRatio G s u Nc z))
      (f' := fun u : ℝ ↦ periodicVortexExcessAction G s u Nc z)
      (a := b) (b := β)
      (fun u _ ↦ by
        have hd := (hasDerivAt_log_periodicTwistRatio G hs u Nc z).neg
        rw [neg_neg] at hd
        exact hd)
      (hfun_cont.intervalIntegrable b β)
    linarith
  have hr_f_pos : 0 < periodicTwistRatio G s β Nf z :=
    div_pos (CentreFluxSwapSplit4D.Zt_pos G hs β Nf z) (wilsonPartition4D_pos G hs β Nf)
  have hr_b_pos : 0 < periodicTwistRatio G s b Nc z :=
    div_pos (CentreFluxSwapSplit4D.Zt_pos G hs b Nc z) (wilsonPartition4D_pos G hs b Nc)
  have hr_β_pos : 0 < periodicTwistRatio G s β Nc z :=
    div_pos (CentreFluxSwapSplit4D.Zt_pos G hs β Nc z) (wilsonPartition4D_pos G hs β Nc)
  rw [← hstep, hexc,
    Real.log_div hr_f_pos.ne' hr_b_pos.ne',
    Real.log_div hr_f_pos.ne' hr_β_pos.ne']
  ring

end TwistedBlockStepAndConsumer

/-- Abelian Circle / U(1) foil refutation: for every side L > 0, coupling b in R, and positive
    coupling shift dbeta > 0, the harmonic U(1) twist ratio on cube4 (2 * L) at b + dbeta is
    strictly smaller than on cube4 L at b, refuting every positive coupling-shift doubling law on
    4D U(1). -/
theorem u1AspectTwistRatio_lt_shifted_cube4
    (L : ℕ) [NeZero L] (b : ℝ) {Δβ : ℝ} (hΔ : 0 < Δβ) :
    u1AspectTwistRatio (b + Δβ) (cube4 (2 * L)) < u1AspectTwistRatio b (cube4 L) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h2L : ((2 * L : ℕ) : ℝ) ≠ 0 := by push_cast; exact mul_ne_zero two_ne_zero hL
  have hc1 : coPlaneOverVortexArea (cube4 L) = 1 :=
    div_self (mul_ne_zero hL hL)
  have hc2 : coPlaneOverVortexArea (cube4 (2 * L)) = 1 :=
    div_self (mul_ne_zero h2L h2L)
  unfold u1AspectTwistRatio
  rw [hc1, hc2, mul_one, mul_one]
  apply Real.exp_lt_exp.mpr
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  nlinarith

local instance instNeZeroTwoPowMul (k M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ k * M₀) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M₀)⟩

local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- Above-window cold stapled-step consumer for 4D SU(2): selects an explicit base side M0 > 0
    such that lastColdOf(2^k * M0) >= 241 / 2000 for all k, and proves from C-bed-consistent
    tilted-Gibbs stapled block steps asked solely at cold points b_k = lastColdOf(2^k * M0) in
    [241 / 2000, B) both UnboundedCold and the exact frequent-side compact-ceiling hstep condition
    entering clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B. -/
theorem su2_hstep_above_proved_window_of_cold_stapled_tilted_step :
    let L_su2 := su2IsCompactConnectedSimpleLieGroup
    ∃ (M₀ : ℕ) (_ : NeZero M₀), 0 < M₀ ∧
      (∀ k : ℕ, (241 / 2000 : ℝ) ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀)) ∧
      ((∀ {B : ℝ}, (241 / 2000 : ℝ) < B →
        ∃ (δ : ℝ) (aSeq : ℕ → ℝ), 0 < δ ∧
          ∃ᶠ k : ℕ in atTop,
            B ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) ∨
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                let N_k := 2 ^ k * M₀
                let b_k := lastColdOf SU2Group L_su2 N_k
                let R_h := polymerRem SU2Group
                  (stapledBlockKer SU2Group (Nf := boxHalf4D (2 * N_k)) (Nc := boxHalf4D N_k)
                    L_su2.carrier.wilsonPlaq (aSeq k))
                  L_su2.carrier.wilsonPlaq (b_k + δ) b_k
                let R_f := polymerRem SU2Group
                  (stapledBlockKer SU2Group (Nf := boxFull4D (2 * N_k)) (Nc := boxFull4D N_k)
                    L_su2.carrier.wilsonPlaq (aSeq k))
                  L_su2.carrier.wilsonPlaq (b_k + δ) b_k
                2 * tiltedExpect4D SU2Group L_su2.carrier.wilsonPlaq b_k R_h t R_h -
                  tiltedExpect4D SU2Group L_su2.carrier.wilsonPlaq b_k R_f t R_f ≤ 0) →
        UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) ∧
        ∀ {B : ℝ}, 0 < B →
          ∃ δ : ℝ, 0 < δ ∧
            ∃ᶠ k : ℕ in atTop,
              B ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) ∨
                swapDefect4D SU2Group L_su2.carrier.wilsonPlaq
                  (lastColdOf SU2Group L_su2 (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) := by
  intro L_su2
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  set M₀ : ℕ := N₁ + 1
  have hM₀ : 0 < M₀ := Nat.succ_pos N₁
  let instM₀ : NeZero M₀ := ⟨hM₀.ne'⟩
  have hplaq_eq : L_su2.carrier.wilsonPlaq = su2GaugeCarrier.wilsonPlaq := rfl
  have hbase_241 : (241 / 2000 : ℝ) ≤ lastColdOf SU2Group L_su2 M₀ := by
    apply le_lastColdOf SU2Group L_su2 hM₀
    rw [hplaq_eq]
    exact hN₁ M₀ (Nat.le_succ N₁) (241 / 2000) (by norm_num) le_rfl
  have hmono := monotone_lastColdOf_dyadic SU2Group L_su2 hM₀
  have hall_241 : ∀ k : ℕ, (241 / 2000 : ℝ) ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) := by
    intro k
    have hk0 : lastColdOf SU2Group L_su2 (2 ^ 0 * M₀) ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) :=
      hmono (Nat.zero_le k)
    have hk0' : lastColdOf SU2Group L_su2 M₀ ≤ lastColdOf SU2Group L_su2 (2 ^ k * M₀) := by
      simpa using hk0
    exact hbase_241.trans hk0'
  refine ⟨M₀, instM₀, hM₀, hall_241, fun htilted ↦ ?_⟩
  have hunb : UnboundedCold (swapDefect4D SU2Group L_su2.carrier.wilsonPlaq) := by
    by_contra hnot
    obtain ⟨B₀, hB₀_pos, hlt_B₀⟩ := exists_pos_strict_upper_of_not_unboundedCold
      SU2Group L_su2 hM₀ hnot
    set B : ℝ := max B₀ 1
    have hB_gt : (241 / 2000 : ℝ) < B := lt_of_lt_of_le (by norm_num) (le_max_right B₀ 1)
    have hlt_B : ∀ k : ℕ, lastColdOf SU2Group L_su2 (2 ^ k * M₀) < B :=
      fun k ↦ (hlt_B₀ k).trans_le (le_max_left B₀ 1)
    obtain ⟨δ, aSeq, hδ_pos, hfreq⟩ := htilted hB_gt
    let J : Set ℕ := {k : ℕ |
      lastColdOf SU2Group L_su2 (2 ^ k * M₀) + δ ≤
        lastColdOf SU2Group L_su2 (2 ^ (k + 1) * M₀)}
    have hJ_freq : ∃ᶠ k : ℕ in atTop, k ∈ J := by
      refine hfreq.mono fun k hk ↦ ?_
      rcases hk with hge | hstep_k
      · exfalso; linarith [hlt_B k]
      · set N_k := 2 ^ k * M₀
        have hNk_pos : 0 < N_k := Nat.mul_pos (pow_pos two_pos k) hM₀
        let _ : NeZero N_k := ⟨hNk_pos.ne'⟩
        set b_k := lastColdOf SU2Group L_su2 N_k
        have hbk_pos : 0 < b_k := lastColdOf_pos SU2Group L_su2 hNk_pos
        have h2N_cold : swapDefect4D SU2Group L_su2.carrier.wilsonPlaq (b_k + δ) (2 * N_k) ≤
            1 / 80 := by
          have hsh := swapDefect4D_le_of_stapled_tilted_shift SU2Group (L_c := N_k)
            L_su2.carrier.continuous_wilsonPlaq (aSeq k)
            (β := b_k + δ) (b := b_k) (ε := 0)
            (by linarith) hbk_pos.le hstep_k
          rw [lastColdOf_bar SU2Group L_su2 hNk_pos, add_zero] at hsh
          exact hsh
        have h2pow : 2 ^ (k + 1) * M₀ = 2 * N_k := by dsimp [N_k]; ring
        change lastColdOf SU2Group L_su2 (2 ^ k * M₀) + δ ≤
          lastColdOf SU2Group L_su2 (2 ^ (k + 1) * M₀)
        rw [h2pow]
        exact le_lastColdOf SU2Group L_su2 (Nat.mul_pos two_pos hNk_pos) h2N_cold
    have hJ_inf : J.Infinite := Nat.frequently_atTop_iff_infinite.mp hJ_freq
    have htele : ∀ n : ℕ,
        lastColdOf SU2Group L_su2 M₀ + ∑ j ∈ Finset.range n, J.indicator (fun _ ↦ δ) j ≤
          lastColdOf SU2Group L_su2 (2 ^ n * M₀) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        by_cases hn : n ∈ J
        · have hJn : J.indicator (fun _ ↦ δ) n = δ := Set.indicator_of_mem hn _
          rw [hJn]
          have hstep_n : lastColdOf SU2Group L_su2 (2 ^ n * M₀) + δ ≤
              lastColdOf SU2Group L_su2 (2 ^ (n + 1) * M₀) := hn
          linarith
        · have hJn : J.indicator (fun _ ↦ δ) n = 0 := Set.indicator_of_notMem hn _
          rw [hJn, add_zero]
          exact ih.trans (hmono (Nat.le_succ n))
    have hdiv : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun _ ↦ δ) j)
        atTop atTop :=
      tendsto_sum_indicator_const_of_infinite hJ_inf hδ_pos
    have htend : Tendsto (fun n : ℕ ↦ lastColdOf SU2Group L_su2 (2 ^ n * M₀)) atTop atTop :=
      tendsto_atTop_mono htele (tendsto_atTop_add_const_left _ _ hdiv)
    obtain ⟨n₀, hn₀⟩ := (tendsto_atTop.mp htend B).exists
    linarith [hlt_B n₀]
  exact ⟨hunb, (unboundedCold_iff_frequent_compact_ceiling_step SU2Group L_su2 hM₀).mp hunb⟩

/-! ## Section 3. Two-sided sublevel bracket, Row-34 deficit, and forward RG transmutation -/

/-- Exact symbolic verification of the Row-34 fixed-bar quadratic-doubling log-slope deficit at
    a' = 1 / 80 and a = 68 * a'^2 = 17 / 1600: the step factor log(log(1/a) / log(1/a')) is
    strictly positive yet strictly below 1 / 5 and strictly below log 2. -/
theorem fixedBar_68sq_loglog_lt_fifth_and_lt_log_two :
    let a' : ℝ := 1 / 80
    let a : ℝ := 68 * a' ^ 2
    0 < Real.log (Real.log (1 / a) / Real.log (1 / a')) ∧
    Real.log (Real.log (1 / a) / Real.log (1 / a')) < 1 / 5 ∧
    Real.log (Real.log (1 / a) / Real.log (1 / a')) < Real.log 2 := by
  intro a' a
  have h1a' : 1 / a' = 80 := by dsimp [a']; norm_num
  have h1a : 1 / a = 1600 / 17 := by dsimp [a, a']; norm_num
  rw [h1a', h1a]
  have hlog80_pos : 0 < Real.log 80 := Real.log_pos (by norm_num)
  have hgt : (80 : ℝ) < 1600 / 17 := by norm_num
  have hlog_gt : Real.log 80 < Real.log (1600 / 17) :=
    Real.log_lt_log (by norm_num) hgt
  have hquot_gt1 : 1 < Real.log (1600 / 17) / Real.log 80 :=
    (one_lt_div hlog80_pos).mpr hlog_gt
  have hpos : 0 < Real.log (Real.log (1600 / 17) / Real.log 80) :=
    Real.log_pos hquot_gt1
  have hpow : ((1600 / 17 : ℝ) ^ (5 : ℕ)) < (80 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog_pow : Real.log ((1600 / 17 : ℝ) ^ (5 : ℕ)) < Real.log ((80 : ℝ) ^ (6 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  push_cast at hlog_pow
  have hquot_lt : Real.log (1600 / 17) / Real.log 80 < 6 / 5 := by
    rw [div_lt_div_iff₀ hlog80_pos (by norm_num)]
    linarith
  have hquot_pos : 0 < Real.log (1600 / 17) / Real.log 80 := by linarith
  have hlt_log65 : Real.log (Real.log (1600 / 17) / Real.log 80) < Real.log (6 / 5) :=
    Real.log_lt_log hquot_pos hquot_lt
  have hlog65_le : Real.log (6 / 5 : ℝ) ≤ 1 / 5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
    linarith
  have hlog65_lt_log2 : Real.log (6 / 5 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨hpos, hlt_log65.trans_le hlog65_le, hlt_log65.trans hlog65_lt_log2⟩

/-- Exact two-sided sublevel characterization of `hasymp_lastCold` at scale Lambda > 0 (requiring
    no downward-connectedness assumption on cold sublevels): `dyadicLastColdSchedule` obeys the
    Caswell-Jones two-loop asymptotic law at scale Lambda if and only if for every eps > 0,
    eventually each dyadic box admits a 1/80-cold coupling at or above twoLoop_Lambda(m) - eps
    and is strictly 1/80-hot at every coupling above twoLoop_Lambda(m) + eps. -/
theorem hasymp_lastCold_iff_twoSided_cold_and_hot_thresholds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀) {Λ : ℝ} (hΛ : 0 < Λ) :
    let c₁ := faithfulOneLoopSlope F_sc
    let β_base := c₁ * Real.log ((M₀ : ℝ) / (ℓ_conf * Λ))
    let β_ref : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_base (fun _ ↦ 0)
    Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop,
        (∃ β_lo : ℝ, β_ref m - ε ≤ β_lo ∧
          swapDefect4D G L.carrier.wilsonPlaq β_lo (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        (∀ β_hi : ℝ, β_ref m + ε < β_hi →
          1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β_hi (dyadicConfBase M₀ m)) := by
  intro c₁ β_base β_ref
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hcR_ne : F_sc.c_R ≠ 0 := hcR.ne'
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  set q₀ : ℝ := (M₀ : ℝ) / (ℓ_conf * Λ)
  have hq₀ : 0 < q₀ := div_pos hM₀R (mul_pos hℓ hΛ)
  have hβ_div : β_base / c₁ = Real.log q₀ := mul_div_cancel_left₀ _ hc₁_ne
  have hlog_sp : ∀ m : ℕ,
      Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) =
        β_base / c₁ + (m : ℝ) * Real.log 2 := by
    intro m
    have hsp_eq : 1 / (Λ * twoLoopSpacing ℓ_conf M₀ m) = q₀ * (2 : ℝ) ^ m := by
      unfold q₀ twoLoopSpacing dyadicConfBase
      push_cast
      have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
      have hΛ_ne : Λ ≠ 0 := hΛ.ne'
      have hM_ne : (M₀ : ℝ) ≠ 0 := hM₀R.ne'
      have h2_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp
    rw [hsp_eq, Real.log_mul hq₀.ne' (pow_ne_zero m two_ne_zero), Real.log_pow, hβ_div]
  have hdiff_id : ∀ m : ℕ,
      dyadicLastColdSchedule G L M₀ m - β_ref m =
        F_sc.c_R *
          (dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)))) := by
    intro m
    rw [hlog_sp m]
    dsimp only [β_ref]
    unfold faithfulTwoLoopBetaSchedule
    have hbase_eq : β_base = c₁ * (β_base / c₁) := by rw [hβ_div]
    conv_lhs => rw [hbase_eq]
    dsimp only [c₁, faithfulOneLoopSlope]
    field_simp
    ring
  have htend_iff :
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ ↦ dyadicLastColdSchedule G L M₀ m - β_ref m) atTop (𝓝 0) := by
    constructor
    · intro h
      have hm := h.const_mul F_sc.c_R
      rw [mul_zero] at hm
      exact hm.congr fun m ↦ (hdiff_id m).symm
    · intro h
      have hm := h.const_mul (F_sc.c_R)⁻¹
      rw [mul_zero] at hm
      refine hm.congr fun m ↦ ?_
      rw [hdiff_id m, inv_mul_cancel_left₀ hcR_ne]
  rw [htend_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with m hm
    rw [Real.dist_eq, sub_zero, abs_lt] at hm
    have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
    refine ⟨⟨dyadicLastColdSchedule G L M₀ m, by linarith,
      dyadicLastColdSchedule_cold G L hM₀ m⟩, fun β_hi hhi ↦ ?_⟩
    exact hot_above_lastColdOf G L hNm (by unfold dyadicLastColdSchedule at hm; linarith)
  · intro h ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [h (ε / 2) hε2] with m ⟨⟨β_lo, hlo, hcold_lo⟩, hhot_hi⟩
    have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
    have hle_lc : β_lo ≤ dyadicLastColdSchedule G L M₀ m :=
      le_lastColdOf G L hNm hcold_lo
    have hlc_le : dyadicLastColdSchedule G L M₀ m ≤ β_ref m + ε / 2 := by
      by_contra hgt
      have hlt' : β_ref m + ε / 2 < dyadicLastColdSchedule G L M₀ m := not_le.mp hgt
      have hhot := hhot_hi (dyadicLastColdSchedule G L M₀ m) hlt'
      have hcold := dyadicLastColdSchedule_cold G L hM₀ m
      linarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Dimensionless Caswell-Jones two-loop RG invariant of a bare coupling sequence beta_lat:
    u_m - (51 / 121) * log u_m - m * log 2, where u_m = beta_lat(m) / c_1. -/
def twoLoopRGInvariant {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β_lat : ℕ → ℝ) (m : ℕ) : ℝ :=
  let u := β_lat m / faithfulOneLoopSlope F
  u - (51 / 121 : ℝ) * Real.log u - (m : ℝ) * Real.log 2

private lemma abs_log_one_add_sub_self_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hub : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos h1x
    linarith
  have hlb : x / (1 + x) ≤ Real.log (1 + x) := by
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h
    have hrew : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by
      field_simp [h1x.ne']
      ring
    rw [hrew] at h
    linarith
  have hdiff_nn : 0 ≤ x - Real.log (1 + x) := by linarith
  have hdiff_le : x - Real.log (1 + x) ≤ x ^ 2 := by
    have h1 : x - Real.log (1 + x) ≤ x - x / (1 + x) := by linarith
    have h2 : x - x / (1 + x) = x ^ 2 / (1 + x) := by
      field_simp [h1x.ne']
      ring
    have h3 : x ^ 2 / (1 + x) ≤ x ^ 2 :=
      div_le_self (sq_nonneg x) (by linarith)
    linarith
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  exact hdiff_le

private lemma log_le_two_mul_sqrt_of_pos {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 2 * Real.sqrt u := by
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt u ^ (2 : ℕ) = u := Real.sq_sqrt hu.le
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← hsq, Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  linarith

/-- Forward Caswell-Jones two-loop RG transmutation theorem: if a bare coupling sequence
    beta_lat eventually exceeds c_1 and its dyadic increment deviates from the two-loop law
    c_1 * log 2 + ((51/121) * c_1^2 * log 2) / beta_lat(m) by a summable sequence err(m), then:
    1. `twoLoopRGInvariant` converges to a finite real limit I_inf,
    2. beta_lat diverges to +infinity, and
    3. there exists a unique positive scale Lambda > 0 satisfying the Caswell-Jones two-loop
       asymptotic law (given explicitly by Lambda = (M0 / ell_conf) * exp(-I_inf)). -/
theorem exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (β_lat err : ℕ → ℝ)
    (hfloor : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F ≤ β_lat m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |β_lat (m + 1) - β_lat m - faithfulOneLoopSlope F * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / β_lat m| ≤ err m)
    (hsum : Summable err) :
    (∃ I_lim : ℝ, Tendsto (twoLoopRGInvariant F β_lat) atTop (𝓝 I_lim)) ∧
    Tendsto β_lat atTop atTop ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          β_lat m / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  set c₁ := faithfulOneLoopSlope F
  set γ : ℝ := 51 / 121
  set d_log : ℝ := Real.log 2
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hd_pos : 0 < d_log := Real.log_pos (by norm_num)
  have hd_le1 : d_log ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    dsimp [d_log]; linarith
  have herr_zero : Tendsto err atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have herr_small : ∀ᶠ m : ℕ in atTop, err m ≤ (1 / 2 : ℝ) * (c₁ * d_log) :=
    herr_zero.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hfloor.and (hstep.and herr_small))
  let u : ℕ → ℝ := fun m ↦ β_lat m / c₁
  have hu_ge1 : ∀ m ≥ m₀, 1 ≤ u m := fun m hm ↦ by
    dsimp [u]
    exact (one_le_div hc₁).mpr (hm₀ m hm).1
  have herr_nn : ∀ m ≥ m₀, 0 ≤ err m := fun m hm ↦
    (abs_nonneg _).trans (hm₀ m hm).2.1
  have hu_step_lo : ∀ m ≥ m₀, u m + (1 / 2 : ℝ) * d_log ≤ u (m + 1) := by
    intro m hm
    obtain ⟨hfl, hst, hsm⟩ := hm₀ m hm
    have hβ_pos : 0 < β_lat m := lt_of_lt_of_le hc₁ hfl
    have h2_nn : 0 ≤ (γ * c₁ ^ 2 * d_log) / β_lat m := by
      dsimp [γ]; positivity
    have hlo : -(err m) ≤
        β_lat (m + 1) - β_lat m - c₁ * d_log - (γ * c₁ ^ 2 * d_log) / β_lat m :=
      (abs_le.mp hst).1
    have hβ_inc : β_lat m + (1 / 2 : ℝ) * (c₁ * d_log) ≤ β_lat (m + 1) := by linarith
    dsimp [u]
    have hdiv := div_le_div_of_nonneg_right hβ_inc hc₁.le
    have hrew : (β_lat m + (1 / 2 : ℝ) * (c₁ * d_log)) / c₁ =
        β_lat m / c₁ + (1 / 2 : ℝ) * d_log := by
      field_simp [hc₁_ne]
    linarith
  have hu_linear : ∀ k : ℕ, 1 + (k : ℝ) * ((1 / 2 : ℝ) * d_log) ≤ u (m₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hu_ge1 m₀ le_rfl
    | succ k ih =>
      have h1 := hu_step_lo (m₀ + k) (Nat.le_add_right m₀ k)
      have h2 : m₀ + (k + 1) = (m₀ + k) + 1 := by omega
      rw [h2]
      push_cast
      linarith
  have hu_top : Tendsto u atTop atTop := by
    have hsh : Tendsto (fun k : ℕ ↦ u (k + m₀)) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
          (Tendsto.atTop_mul_const (by positivity : 0 < (1 / 2 : ℝ) * d_log)
            tendsto_natCast_atTop_atTop))
      simpa [Nat.add_comm] using hu_linear k
    exact (tendsto_add_atTop_iff_nat m₀).mp hsh
  have hβ_top : Tendsto β_lat atTop atTop := by
    have hm := Tendsto.const_mul_atTop hc₁ hu_top
    refine hm.congr fun m ↦ ?_
    dsimp [u]
    exact mul_div_cancel₀ _ hc₁_ne
  set I := twoLoopRGInvariant F β_lat
  have hI_diff_bd : ∀ k : ℕ,
      dist (I (m₀ + k)) (I (m₀ + k + 1)) ≤
        (2 / c₁) * err (m₀ + k) + 16 / (u (m₀ + k)) ^ (2 : ℕ) := by
    intro k
    set m := m₀ + k
    obtain ⟨hfl, hst, hsm⟩ := hm₀ m (Nat.le_add_right m₀ k)
    have hum_ge1 : 1 ≤ u m := hu_ge1 m (Nat.le_add_right m₀ k)
    have hum_pos : 0 < u m := lt_of_lt_of_le zero_lt_one hum_ge1
    have hum1_ge1 : 1 ≤ u (m + 1) := hu_ge1 (m + 1) (by omega)
    have hum1_pos : 0 < u (m + 1) := lt_of_lt_of_le zero_lt_one hum1_ge1
    set r_u : ℝ := u (m + 1) - u m - d_log - (γ * d_log) / u m
    have hr_u_eq : r_u =
        (β_lat (m + 1) - β_lat m - c₁ * d_log - (γ * c₁ ^ 2 * d_log) / β_lat m) / c₁ := by
      dsimp [r_u, u]
      have hβ_ne : β_lat m ≠ 0 := (lt_of_lt_of_le hc₁ hfl).ne'
      field_simp [hc₁_ne, hβ_ne]
    have hr_u_abs : |r_u| ≤ err m / c₁ := by
      rw [hr_u_eq, abs_div, abs_of_pos hc₁]
      exact div_le_div_of_nonneg_right hst hc₁.le
    have hr_u_half : |r_u| ≤ (1 / 2 : ℝ) * d_log := by
      have h1 : err m / c₁ ≤ ((1 / 2 : ℝ) * (c₁ * d_log)) / c₁ :=
        div_le_div_of_nonneg_right hsm hc₁.le
      have h2 : ((1 / 2 : ℝ) * (c₁ * d_log)) / c₁ = (1 / 2 : ℝ) * d_log := by
        field_simp [hc₁_ne]
      linarith
    set δ_u : ℝ := (u (m + 1) - u m) / u m
    have hnum_eq : u (m + 1) - u m = d_log + (γ * d_log) / u m + r_u := by
      dsimp [r_u]; ring
    have hδ_nn : 0 ≤ δ_u := by
      dsimp [δ_u]
      apply div_nonneg _ hum_pos.le
      have hγd : 0 ≤ (γ * d_log) / u m := by dsimp [γ]; positivity
      linarith [(abs_le.mp hr_u_half).1]
    have hδ_ub : δ_u ≤ 3 / u m := by
      dsimp [δ_u]
      apply div_le_div_of_nonneg_right _ hum_pos.le
      have hγ1 : (γ * d_log) / u m ≤ 1 := by
        have h1 : γ * d_log ≤ 1 := by dsimp [γ]; nlinarith [hd_le1]
        exact (div_le_one hum_pos).mpr (h1.trans hum_ge1)
      have hr1 : r_u ≤ 1 := by linarith [(abs_le.mp hr_u_half).2, hd_le1]
      linarith [hd_le1]
    have h1_add_δ : u (m + 1) / u m = 1 + δ_u := by
      dsimp [δ_u]
      rw [one_add_div hum_pos.ne', add_sub_cancel]
    have hlog_sub : Real.log (u (m + 1)) - Real.log (u m) = Real.log (1 + δ_u) := by
      rw [← Real.log_div hum1_pos.ne' hum_pos.ne', h1_add_δ]
    have hI_step : I (m + 1) - I m =
        r_u - γ * (((γ * d_log) / u m + r_u) / u m) +
          γ * (δ_u - Real.log (1 + δ_u)) := by
      unfold I twoLoopRGInvariant
      change (u (m + 1) - γ * Real.log (u (m + 1)) - ((m + 1 : ℕ) : ℝ) * d_log) -
          (u m - γ * Real.log (u m) - (m : ℝ) * d_log) = _
      have h1 : (u (m + 1) - γ * Real.log (u (m + 1)) - ((m + 1 : ℕ) : ℝ) * d_log) -
          (u m - γ * Real.log (u m) - (m : ℝ) * d_log) =
          (u (m + 1) - u m - d_log) - γ * (Real.log (u (m + 1)) - Real.log (u m)) := by
        push_cast; ring
      rw [h1, hlog_sub, hnum_eq]
      dsimp [δ_u]
      rw [hnum_eq]
      field_simp [hum_pos.ne']
      ring
    have hlog_err : |δ_u - Real.log (1 + δ_u)| ≤ 9 / (u m) ^ (2 : ℕ) := by
      have h1 := abs_log_one_add_sub_self_le_sq hδ_nn
      rw [abs_sub_comm] at h1
      have h2 : δ_u ^ (2 : ℕ) ≤ (3 / u m) ^ (2 : ℕ) := pow_le_pow_left₀ hδ_nn hδ_ub 2
      have h3 : (3 / u m) ^ (2 : ℕ) = 9 / (u m) ^ (2 : ℕ) := by ring
      linarith
    have hmid_err : |((γ * d_log) / u m + r_u) / u m| ≤
        1 / (u m) ^ (2 : ℕ) + |r_u| := by
      rw [add_div]
      have htri := abs_add_le (((γ * d_log) / u m) / u m) (r_u / u m)
      have h1 : |((γ * d_log) / u m) / u m| ≤ 1 / (u m) ^ (2 : ℕ) := by
        have hpos_gd : 0 ≤ (γ * d_log) / u m := by dsimp [γ]; positivity
        rw [abs_div, abs_of_nonneg hpos_gd, abs_of_pos hum_pos, div_div, ← sq]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp [γ]; nlinarith [hd_le1]
      have h2 : |r_u / u m| ≤ |r_u| := by
        rw [abs_div, abs_of_pos hum_pos]
        exact div_le_self (abs_nonneg _) hum_ge1
      linarith
    rw [Real.dist_eq, abs_sub_comm, hI_step]
    have htri1 := abs_add_le (r_u - γ * (((γ * d_log) / u m + r_u) / u m))
      (γ * (δ_u - Real.log (1 + δ_u)))
    have htri2 := abs_sub (r_u) (γ * (((γ * d_log) / u m + r_u) / u m))
    rw [abs_mul, abs_of_pos (by dsimp [γ]; norm_num : 0 < γ)] at htri1 htri2
    have hγ_le1 : γ ≤ 1 := by dsimp [γ]; norm_num
    have hp1 : γ * |((γ * d_log) / u m + r_u) / u m| ≤ 1 / (u m) ^ (2 : ℕ) + |r_u| :=
      (mul_le_of_le_one_left (abs_nonneg _) hγ_le1).trans hmid_err
    have hp2 : γ * |δ_u - Real.log (1 + δ_u)| ≤ 9 / (u m) ^ (2 : ℕ) :=
      (mul_le_of_le_one_left (abs_nonneg _) hγ_le1).trans hlog_err
    have hru2 : 2 * |r_u| ≤ (2 / c₁) * err m := by
      have h := mul_le_mul_of_nonneg_left hr_u_abs (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * (err m / c₁) = (2 / c₁) * err m := by ring
      linarith
    have h19 : 1 / (u m) ^ (2 : ℕ) + 9 / (u m) ^ (2 : ℕ) = (10 : ℝ) / (u m) ^ (2 : ℕ) := by
      ring
    have h16 : (10 : ℝ) / (u m) ^ (2 : ℕ) ≤ 16 / (u m) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  have hsum_inv_u2 : Summable (fun k : ℕ ↦ 16 / (u (m₀ + k)) ^ (2 : ℕ)) := by
    set α : ℝ := min 1 ((1 / 2 : ℝ) * d_log)
    have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
    have hcomp : Summable (fun k : ℕ ↦ (16 / α ^ (2 : ℕ)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
      have hp2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) := by
        simp
      exact ((summable_nat_add_iff 1).mpr hp2).mul_left (16 / α ^ (2 : ℕ))
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hcomp
    have hlin := hu_linear k
    have hα1 : α ≤ 1 := min_le_left _ _
    have hα2 : α ≤ (1 / 2 : ℝ) * d_log := min_le_right _ _
    have hu_ge_α : α * ((k + 1 : ℕ) : ℝ) ≤ u (m₀ + k) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hα2 (Nat.cast_nonneg k)]
    have hpos_lhs : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq_le : (α * ((k + 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ (u (m₀ + k)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hpos_lhs.le hu_ge_α 2
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16)
      (pow_pos hpos_lhs 2) hsq_le
    refine hdiv.trans_eq ?_
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_one_div]
  have hsum_err_sh : Summable (fun k : ℕ ↦ (2 / c₁) * err (m₀ + k)) := by
    have h1 : Summable (fun k : ℕ ↦ err (k + m₀)) := (summable_nat_add_iff m₀).mpr hsum
    have h2 : Summable (fun k : ℕ ↦ err (m₀ + k)) := by
      simpa [Nat.add_comm] using h1
    exact h2.mul_left (2 / c₁)
  have hsum_dist : Summable (fun k : ℕ ↦ dist (I (m₀ + k)) (I (m₀ + (k + 1)))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (hsum_err_sh.add hsum_inv_u2)
    have heq : m₀ + (k + 1) = m₀ + k + 1 := by omega
    rw [heq]
    exact hI_diff_bd k
  have hcauchy : CauchySeq (fun k : ℕ ↦ I (m₀ + k)) :=
    cauchySeq_of_summable_dist hsum_dist
  obtain ⟨I_lim, hI_sh⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hI_tend : Tendsto I atTop (𝓝 I_lim) := by
    have h1 : Tendsto (fun k : ℕ ↦ I (k + m₀)) atTop (𝓝 I_lim) := by
      simpa [Nat.add_comm] using hI_sh
    exact (tendsto_add_atTop_iff_nat m₀).mp h1
  set Λ₀ : ℝ := ((M₀ : ℝ) / ℓ_conf) * Real.exp (-I_lim)
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hΛ₀_pos : 0 < Λ₀ := mul_pos (div_pos hM₀R hℓ) (Real.exp_pos _)
  let w : ℕ → ℝ := fun m ↦ I_lim + (m : ℝ) * d_log
  have hw_eq_log : ∀ m : ℕ,
      Real.log (1 / (Λ₀ * twoLoopSpacing ℓ_conf M₀ m)) = w m := by
    intro m
    have hsp : 1 / (Λ₀ * twoLoopSpacing ℓ_conf M₀ m) =
        Real.exp I_lim * (2 : ℝ) ^ m := by
      unfold Λ₀ twoLoopSpacing dyadicConfBase
      rw [Real.exp_neg]
      push_cast
      have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
      have hM_ne : (M₀ : ℝ) ≠ 0 := hM₀R.ne'
      have hexp_ne : Real.exp I_lim ≠ 0 := (Real.exp_pos _).ne'
      have h2_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp
    rw [hsp, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero m two_ne_zero),
      Real.log_exp, Real.log_pow]
  have hw_top : Tendsto w atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Tendsto.atTop_mul_const hd_pos tendsto_natCast_atTop_atTop)
  have hu_div_w_one : Tendsto (fun m : ℕ ↦ u m / w m) atTop (𝓝 1) := by
    have hev_I : ∀ᶠ m : ℕ in atTop, |I m - I_lim| ≤ 1 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hI_tend).eventually
        (Iic_mem_nhds zero_lt_one)
    have hev_w : ∀ᶠ m : ℕ in atTop, 1 ≤ w m :=
      hw_top.eventually (eventually_ge_atTop 1)
    have hev_u : ∀ᶠ m : ℕ in atTop, 1 ≤ u m :=
      hu_top.eventually (eventually_ge_atTop 1)
    have hdiff_div_zero : Tendsto (fun m : ℕ ↦ (u m - w m) / w m) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun m ↦ (|I m - I_lim| + 2 * Real.sqrt (2 * max (w m) 1 + 6)) / max (w m) 1) ?_ ?_
      · filter_upwards [hev_I, hev_w, hev_u] with m hIm hwm hum
        have hmax : max (w m) 1 = w m := max_eq_left hwm
        rw [Real.norm_eq_abs, hmax]
        have hum_pos : 0 < u m := lt_of_lt_of_le zero_lt_one hum
        have hwm_pos : 0 < w m := lt_of_lt_of_le zero_lt_one hwm
        have hIu : I m - I_lim = u m - γ * Real.log (u m) - w m := by
          unfold I twoLoopRGInvariant
          dsimp [u, w, γ, d_log]
          ring
        have hlog_nn : 0 ≤ Real.log (u m) := Real.log_nonneg hum
        have hlog_ub : γ * Real.log (u m) ≤ 2 * Real.sqrt (u m) := by
          have h1 := log_le_two_mul_sqrt_of_pos hum_pos
          have hγ1 : γ ≤ 1 := by dsimp [γ]; norm_num
          nlinarith [Real.sqrt_nonneg (u m)]
        have hsqrt_quad : 2 * Real.sqrt (u m) ≤ (1 / 2 : ℝ) * u m + 2 := by
          have hsq : 0 ≤ (Real.sqrt (u m) - 2) ^ (2 : ℕ) := sq_nonneg _
          have hsu2 : (Real.sqrt (u m)) ^ (2 : ℕ) = u m := Real.sq_sqrt hum_pos.le
          nlinarith
        have hu_le_2w : u m ≤ 2 * w m + 6 := by
          have hhi : u m - γ * Real.log (u m) - w m ≤ 1 := by
            rw [← hIu]; exact (abs_le.mp hIm).2
          linarith
        have hlog_w : γ * Real.log (u m) ≤ 2 * Real.sqrt (2 * w m + 6) :=
          hlog_ub.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le_2w) (by norm_num))
        have huw_eq : u m - w m = (I m - I_lim) + γ * Real.log (u m) := by linarith
        rw [abs_div, abs_of_pos hwm_pos, huw_eq]
        apply div_le_div_of_nonneg_right _ hwm_pos.le
        have htri := abs_add_le (I m - I_lim) (γ * Real.log (u m))
        have hγlog_nn : 0 ≤ γ * Real.log (u m) :=
          mul_nonneg (by dsimp [γ]; norm_num) hlog_nn
        rw [abs_of_nonneg hγlog_nn] at htri
        linarith
      · have h1 : Tendsto (fun m : ℕ ↦ |I m - I_lim| / max (w m) 1) atTop (𝓝 0) := by
          have hnum0 : Tendsto (fun m : ℕ ↦ |I m - I_lim|) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp hI_tend
          have hmax_top : Tendsto (fun m : ℕ ↦ max (w m) 1) atTop atTop :=
            tendsto_atTop_mono (fun m ↦ le_max_left (w m) 1) hw_top
          exact hnum0.div_atTop hmax_top
        have h2 : Tendsto
            (fun m : ℕ ↦ 2 * Real.sqrt (2 * max (w m) 1 + 6) / max (w m) 1) atTop (𝓝 0) := by
          have hmax_top : Tendsto (fun m : ℕ ↦ max (w m) 1) atTop atTop :=
            tendsto_atTop_mono (fun m ↦ le_max_left (w m) 1) hw_top
          refine squeeze_zero_norm'
            (a := fun m ↦ 8 / Real.sqrt (max (w m) 1)) ?_ ?_
          · refine Eventually.of_forall fun m ↦ ?_
            set M_w := max (w m) 1
            have hM1 : 1 ≤ M_w := le_max_right (w m) 1
            have hM_pos : 0 < M_w := lt_of_lt_of_le zero_lt_one hM1
            have hs_pos : 0 < Real.sqrt M_w := Real.sqrt_pos.mpr hM_pos
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hs8 : Real.sqrt (2 * M_w + 6) ≤ 4 * Real.sqrt M_w := by
              calc Real.sqrt (2 * M_w + 6)
                  ≤ Real.sqrt (16 * M_w) := Real.sqrt_le_sqrt (by linarith)
                _ = Real.sqrt ((4 : ℝ) ^ (2 : ℕ) * M_w) := by norm_num
                _ = 4 * Real.sqrt M_w := by
                    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            have hdiv := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs8 (by norm_num : (0 : ℝ) ≤ 2)) hM_pos.le
            refine hdiv.trans_eq ?_
            have hsq : Real.sqrt M_w * Real.sqrt M_w = M_w := Real.mul_self_sqrt hM_pos.le
            have h8 : (8 * Real.sqrt M_w) / (Real.sqrt M_w * Real.sqrt M_w) =
                8 / Real.sqrt M_w :=
              mul_div_mul_right 8 (Real.sqrt M_w) hs_pos.ne'
            rw [hsq] at h8
            calc 2 * (4 * Real.sqrt M_w) / M_w
                = (8 * Real.sqrt M_w) / M_w := by ring
              _ = 8 / Real.sqrt M_w := h8
          · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hmax_top)
        simpa [add_div] using h1.add h2
    have h1_add := (tendsto_const_nhds (x := (1 : ℝ))).add hdiff_div_zero
    rw [add_zero] at h1_add
    refine h1_add.congr' ?_
    filter_upwards [hw_top.eventually (eventually_gt_atTop 0)] with m hwm
    rw [one_add_div hwm.ne', add_sub_cancel]
  have hhasymp_Λ₀ :
      Tendsto
        (fun m : ℕ ↦
          β_lat m / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ₀ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ₀ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
    have hlog_uw_zero : Tendsto (fun m : ℕ ↦ Real.log (u m / w m)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hu_div_w_one
    have hcomb_zero : Tendsto
        (fun m : ℕ ↦ (11 / (24 * Real.pi ^ 2)) * ((I m - I_lim) + γ * Real.log (u m / w m)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ I m - I_lim) atTop (𝓝 0) := by
        simpa using hI_tend.sub_const I_lim
      have h2 : Tendsto
          (fun m : ℕ ↦ (I m - I_lim) + γ * Real.log (u m / w m)) atTop (𝓝 0) := by
        simpa using h1.add (hlog_uw_zero.const_mul γ)
      simpa using h2.const_mul (11 / (24 * Real.pi ^ 2))
    refine hcomb_zero.congr' ?_
    filter_upwards [hw_top.eventually (eventually_gt_atTop 0),
      hu_top.eventually (eventually_gt_atTop 0)] with m hwm hum
    rw [hw_eq_log m, Real.log_div hum.ne' hwm.ne']
    unfold I twoLoopRGInvariant
    dsimp only [u, w, γ, d_log, c₁, faithfulOneLoopSlope]
    have hcR_ne : F.c_R ≠ 0 := hcR.ne'
    field_simp [hcR_ne]
    ring
  refine ⟨⟨I_lim, hI_tend⟩, hβ_top, ⟨Λ₀, ⟨hΛ₀_pos, hhasymp_Λ₀⟩, ?_⟩⟩
  rintro Λ' ⟨hΛ'_pos, hhasymp_Λ'⟩
  have hsub_zero := hhasymp_Λ'.sub hhasymp_Λ₀
  rw [sub_zero] at hsub_zero
  set s₀ : ℝ := 11 / (24 * Real.pi ^ 2)
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  let w' : ℕ → ℝ := fun m ↦ w m + Real.log (Λ₀ / Λ')
  have hw'_eq_log : ∀ m : ℕ,
      Real.log (1 / (Λ' * twoLoopSpacing ℓ_conf M₀ m)) = w' m := by
    intro m
    have hsp_pos : 0 < twoLoopSpacing ℓ_conf M₀ m := by
      unfold twoLoopSpacing dyadicConfBase
      positivity
    have hquot : 1 / (Λ' * twoLoopSpacing ℓ_conf M₀ m) =
        (1 / (Λ₀ * twoLoopSpacing ℓ_conf M₀ m)) * (Λ₀ / Λ') := by
      field_simp [hΛ'_pos.ne', hΛ₀_pos.ne', hsp_pos.ne']
    rw [hquot, Real.log_mul (by positivity) (div_pos hΛ₀_pos hΛ'_pos).ne', hw_eq_log m]
  have hlog_ratio_zero : Tendsto (fun m : ℕ ↦ Real.log (w' m / w m)) atTop (𝓝 0) := by
    have hq1 : Tendsto (fun m : ℕ ↦ w' m / w m) atTop (𝓝 1) := by
      have hc0 : Tendsto (fun m : ℕ ↦ Real.log (Λ₀ / Λ') / w m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hw_top
      have h1c := (tendsto_const_nhds (x := (1 : ℝ))).add hc0
      rw [add_zero] at h1c
      refine h1c.congr' ?_
      filter_upwards [hw_top.eventually (eventually_gt_atTop 0)] with m hwm
      dsimp [w']
      rw [add_div, div_self hwm.ne']
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hq1
  have hconst_tend : Tendsto (fun _ : ℕ ↦ -s₀ * Real.log (Λ₀ / Λ')) atTop (𝓝 0) := by
    have hlog_part : Tendsto (fun m : ℕ ↦ s₀ * (51 / 121 : ℝ) * Real.log (w' m / w m))
        atTop (𝓝 0) := by
      simpa using hlog_ratio_zero.const_mul (s₀ * (51 / 121 : ℝ))
    have hsum2 := hsub_zero.add hlog_part
    rw [add_zero] at hsum2
    refine hsum2.congr' ?_
    filter_upwards [hw_top.eventually (eventually_gt_atTop 0),
      hw_top.eventually (eventually_gt_atTop (-Real.log (Λ₀ / Λ')))] with m hwm hw'm
    have hw'_pos : 0 < w' m := by dsimp [w']; linarith
    rw [hw_eq_log m, hw'_eq_log m, Real.log_div hw'_pos.ne' hwm.ne']
    dsimp [w']
    ring
  have hval_zero : -s₀ * Real.log (Λ₀ / Λ') = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst_tend
  have hlog_zero : Real.log (Λ₀ / Λ') = 0 := by
    rcases mul_eq_zero.mp hval_zero with hs | hl
    · exfalso; linarith
    · exact hl
  have hdiv_one : Λ₀ / Λ' = 1 := by
    have h := congrArg Real.exp hlog_zero
    rwa [Real.exp_log (div_pos hΛ₀_pos hΛ'_pos), Real.exp_zero] at h
  exact ((div_eq_one_iff_eq hΛ'_pos.ne').mp hdiv_one).symm

/-- Specializing `exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps` to
    `dyadicLastColdSchedule` with an O(1 / beta^2) three-loop step remainder: once
    `dyadicLastColdSchedule` reaches a single UV entrance anchor m_anchor with
    `L_seq(m_anchor) >= c_1` and three-loop remainder `C_rem / L_seq(m_anchor)^2` at most half the
    one-loop step `(1/2) * c_1 * log 2`, monotonicity forces linear coupling growth, summability
    of `C_rem / L_seq(m)^2`, `UnboundedCold`, and `hasymp_lastCold` at a unique emergent
    Lambda > 0. -/
theorem hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {m_anchor : ℕ} {C_rem : ℝ}
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_uv :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ))
    (hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  set L_seq := dyadicLastColdSchedule G L M₀
  set c₁ := faithfulOneLoopSlope F_sc
  set step_half : ℝ := (1 / 2 : ℝ) * (c₁ * Real.log 2)
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hd_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsh_pos : 0 < step_half := by dsimp [step_half]; positivity
  have hmono : Monotone L_seq := monotone_lastColdOf_dyadic G L hM₀
  have hfl_all : ∀ m ≥ m_anchor, c₁ ≤ L_seq m := fun m hm ↦ hanchor_c1.trans (hmono hm)
  have hC_nn : 0 ≤ C_rem := by
    have h0 := hstep_invSq m_anchor le_rfl
    have hpos_sq : 0 < (L_seq m_anchor) ^ (2 : ℕ) :=
      pow_pos (lt_of_lt_of_le hc₁ hanchor_c1) 2
    have hdiv_nn : 0 ≤ C_rem / (L_seq m_anchor) ^ (2 : ℕ) := (abs_nonneg _).trans h0
    exact (div_nonneg_iff.mp hdiv_nn).resolve_right ( fun h ↦ absurd h.2 (not_le.mpr hpos_sq) ) |>.1
  have hlin_grow : ∀ k : ℕ, c₁ + (k : ℝ) * step_half ≤ L_seq (m_anchor + k) := by
    intro k
    induction k with
    | zero => simpa using hanchor_c1
    | succ k ih =>
      set m := m_anchor + k
      have hm_ge : m_anchor ≤ m := Nat.le_add_right m_anchor k
      have hLm_ge_anc : L_seq m_anchor ≤ L_seq m := hmono hm_ge
      have hanc_pos : 0 < L_seq m_anchor := lt_of_lt_of_le hc₁ hanchor_c1
      have hLm_pos : 0 < L_seq m := lt_of_lt_of_le hanc_pos hLm_ge_anc
      have hsq_le : (L_seq m_anchor) ^ (2 : ℕ) ≤ (L_seq m) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hanc_pos.le hLm_ge_anc 2
      have hrem_le : C_rem / (L_seq m) ^ (2 : ℕ) ≤ step_half := by
        have h1 : C_rem / (L_seq m) ^ (2 : ℕ) ≤ C_rem / (L_seq m_anchor) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_left hC_nn (pow_pos hanc_pos 2) hsq_le
        have h2 : C_rem / (L_seq m_anchor) ^ (2 : ℕ) ≤ step_half :=
          (div_le_iff₀ (pow_pos hanc_pos 2)).mpr hanchor_uv
        exact h1.trans h2
      have hst := hstep_invSq m hm_ge
      have hlo := (abs_le.mp hst).1
      have h2_nn : 0 ≤ ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m := by positivity
      have hinc : L_seq m + step_half ≤ L_seq (m + 1) := by
        dsimp [step_half] at hrem_le ⊢
        linarith
      have heq : m_anchor + (k + 1) = m + 1 := by dsimp [m]; omega
      rw [heq]
      push_cast
      linarith
  let err : ℕ → ℝ := fun m ↦ if m_anchor ≤ m then C_rem / (L_seq m) ^ (2 : ℕ) else 0
  have herr_sum : Summable err := by
    rw [← summable_nat_add_iff m_anchor]
    set α : ℝ := min c₁ step_half
    have hα_pos : 0 < α := lt_min hc₁ hsh_pos
    have hcomp : Summable (fun k : ℕ ↦
        (C_rem / α ^ (2 : ℕ)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
      have hp2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) := by
        simp
      exact ((summable_nat_add_iff 1).mpr hp2).mul_left (C_rem / α ^ (2 : ℕ))
    refine Summable.of_nonneg_of_le
      (fun k ↦ by dsimp [err]; split_ifs <;> positivity)
      (fun k ↦ ?_) hcomp
    have hge : m_anchor ≤ k + m_anchor := Nat.le_add_left m_anchor k
    have herr_eq : err (k + m_anchor) = C_rem / (L_seq (m_anchor + k)) ^ (2 : ℕ) := by
      dsimp [err]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, Nat.add_comm]
    rw [herr_eq]
    have hlin := hlin_grow k
    have hα1 : α ≤ c₁ := min_le_left _ _
    have hα2 : α ≤ step_half := min_le_right _ _
    have hL_ge_α : α * ((k + 1 : ℕ) : ℝ) ≤ L_seq (m_anchor + k) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hα2 (Nat.cast_nonneg k)]
    have hpos_lhs : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq_le : (α * ((k + 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ (L_seq (m_anchor + k)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hpos_lhs.le hL_ge_α 2
    have hdiv := div_le_div_of_nonneg_left hC_nn (pow_pos hpos_lhs 2) hsq_le
    refine hdiv.trans_eq ?_
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_one_div]
  have hfloor_ev : ∀ᶠ m : ℕ in atTop, c₁ ≤ L_seq m :=
    eventually_atTop.mpr ⟨m_anchor, hfl_all⟩
  have hstep_ev : ∀ᶠ m : ℕ in atTop,
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m| ≤ err m := by
    refine eventually_atTop.mpr ⟨m_anchor, fun m hm ↦ ?_⟩
    dsimp [err]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    exact hstep_invSq m hm
  obtain ⟨_, hL_top, hex_Λ⟩ :=
    exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F_sc hℓ hM₀ L_seq err
      hfloor_ev hstep_ev herr_sum
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM₀ hL_top
  exact ⟨hunb, hex_Λ⟩

/-- Full Clay-complete `IC-C4` weld from forward O(1 / beta^2) two-loop dyadic step increments of
    `dyadicLastColdSchedule` above a single UV entrance anchor m_anchor, with the physical scale
    Lambda > 0 dimensionally transmuted inside the proof rather than supplied externally. -/
theorem clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {m_anchor : ℕ} {C_rem : ℝ}
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_uv :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ))
    (hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ))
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
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨_, Λ, ⟨hΛ_pos, hhasymp⟩, _⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀
      hanchor_c1 hanchor_uv hstep_invSq
  exact clayComplete4D_of_lastCold_twoLoopAsymptotics L F_sc hplaq hcR hℓ hΛ_pos hhasymp
    hlayer2A_span hlayer3B_cf

end

end Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
