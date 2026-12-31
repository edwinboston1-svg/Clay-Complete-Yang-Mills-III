/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
import Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
import Aperanton.BoxIterIntegralProductMeasureBridge4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-!
# Localized Axial-Tree Small-Field Gaussian Planar-Square Box Discharge and Schedule-Automatic hUrs

WHAT IT BINDS. The four-dimensional periodic Wilson measure, the spanning-cut-set small-field good
event and its conditional 4-site connected cumulant, the contractible-box axial-comb gauge fixing
and tree-fixed curl Hessian, the Barthe-Prekopa-Leindler / Maurey box log-concave sub-Gaussian
concentration functional, the 16-cycle non-abelian planar-square Gaussian fourth cumulant, and the
Caswell-Jones two-loop running coupling schedules.

WHAT THE MODULE PROVES.

* SFGP0 (`localBoxPlaqSmallField4D`, `condExpectGood4D_and_cumulant4_boxAxialGauge_invariance`):
  defines the localized contractible-box plaquette small-field event `localBoxPlaqSmallField4D`,
  proves openness, measurability, and gauge invariance, proves exact invariance of Wilson
  expectations, spanning-cut-set conditional expectations, and conditional 4-site connected
  cumulants under axial-comb gauge fixing and single-site gauge transforms, and proves comb-tree
  link trivialization, localized Frobenius link bounds (with zero global torus volume factor), and
  tree-fixed linearized-curl Hessian coercivity.
* SFGP1 (`maurey_box_fourth_moment_le`, `probConnCumulant4`, `condBallExpect`, `condBallCumulant4`,
  `perturbedProb_cumulant4_diff_le`): deduces the dimension-free sub-Gaussian fourth centered
  moment bound <= 96 * L_lip^4 / kappa^2 on Euclidean Lie-algebra chart boxes from Maurey's
  log-concave MGF inequality, and proves quantitative 4-point connected cumulant stability on a
  measurable chart ball with perturbed Boltzmann-Haar density against the quadratic Gaussian 4-point
  cumulant.
* SFGP2 (`faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil`): proves exact cancellation of
  (m - s0) two-loop dyadic steps from the fine-rung two-loop schedule onto the m-independent
  physical-octave inverse coupling (giving a strictly positive effective-coupling floor), contrasted
  with one-loop-only subtraction divergence and super-logarithmic 2^m coupling freeze-out to zero.
* SFGP3 (`SmallFieldGaussianCoarsePlanarSquareTransferHyp`,
  `spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer`,
  `hUrs_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldGaussianTransfer`): combines the
  1/32 + 1/32 + 1/16 = 1/8 propagator, even Boltzmann-Haar BCH/saddle, and coarse-to-fine RG
  transfer budget to discharge the spanning-cut-set planar-square box hypothesis, proves positivity
  of the planar-square Ursell constant, and wires the faithful two-loop schedule, the Lie-group
  two-loop schedule, and the dyadic last-cold schedule (under unbounded coldness) automatically into
  the UV-window connected four-point Ursell floor with zero external schedule-divergence premise.

THE DOMAIN OF THE THEOREMS. SFGP0 holds on faithful matrix gauge carriers over compact groups on
four-dimensional periodic tori. SFGP1 holds on Euclidean chart boxes of arbitrary dimension D and
measure spaces with unit total weight. SFGP2 and SFGP3 hold on compact connected simple Lie groups
and faithful matrix gauge carriers with positive confinement scale and nonzero base side.

ITS PLACE IN THE LIBRARY (2026-12-09). The text was accepted by the kernel beside the library on
2026-12-08 (17:53 EST) and entered the library on 2026-12-09 by hand, its first import line
changed to the library's name of the module it reads. The floor of the connected four-point
function (the fourth named statement of the finish line) is here FROM ONE named hypothesis,
`SmallFieldGaussianCoarsePlanarSquareTransferHyp`: the rescaled conditional four-point cumulant
of the plaquette cell field on the spanning-cut-set good event within one eighth of the free
value times the fourth power of an effective coupling that stays away from zero. No module of the
library proves that hypothesis; the count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D
open Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UnboundedCold
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

noncomputable section

/-! ## Section 0 (SFGP0). Localized contractible-box axial-tree gauge fixing on Wilson's measure -/

/-- Localized plaquette small-field event on `boxPlaqs4D M R_B z₀` inside `cube4 M`: requires only
    the plaquettes in `[0, R_B]^4` anchored at `z₀` (at most `6 * (R_B + 1)^4` plaquettes, with
    zero global torus volume `M^4`) to have deficit `< ε_loc`. -/
def localBoxPlaqSmallField4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε_loc : ℝ) (M R_B : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M)) : Set (Link4D (cube4 M) → G) :=
  {U | ∀ p ∈ boxPlaqs4D M R_B z₀,
    F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) < ε_loc}

private lemma card_boxPlaqs4D_le_sfgp (M R_B : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    ((boxPlaqs4D M R_B z₀).card : ℝ) ≤ 6 * ((R_B : ℝ) + 1) ^ 4 := by
  let BoxIdx := (Fin 4 → Fin (R_B + 1)) × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}
  have hcard_idx : Fintype.card BoxIdx = (R_B + 1) ^ 4 * 6 := by
    dsimp only [BoxIdx]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    rw [h6]
  have hle_nat : (boxPlaqs4D M R_B z₀).card ≤ Fintype.card BoxIdx := by
    let f : {p : Plaquette4D (cube4 M) // p ∈ boxPlaqs4D M R_B z₀} → BoxIdx :=
      fun p ↦ (fun α ↦ ⟨relBoxCoord4D z₀ p.1.1 α, by
        have hp : ∀ β : Fin 4, relBoxCoord4D z₀ p.1.1 β ≤ R_B :=
          (Finset.mem_filter.mp p.2).2
        exact Nat.lt_succ_of_le (hp α)⟩, p.1.2)
    have hinj : Function.Injective f := by
      intro p₁ p₂ hfp
      ext1
      rcases p₁ with ⟨⟨x₁, pq₁⟩, h₁⟩
      rcases p₂ with ⟨⟨x₂, pq₂⟩, h₂⟩
      have hpq : pq₁ = pq₂ := congrArg Prod.snd hfp
      have hx : x₁ = x₂ := by
        funext α
        have hc : relBoxCoord4D z₀ x₁ α = relBoxCoord4D z₀ x₂ α :=
          congrArg Fin.val (congrFun (congrArg Prod.fst hfp) α)
        unfold relBoxCoord4D at hc
        have hz : x₁ α - z₀ α = x₂ α - z₀ α := by
          rw [← ZMod.natCast_zmod_val (x₁ α - z₀ α), ← ZMod.natCast_zmod_val (x₂ α - z₀ α), hc]
        exact sub_left_injective hz
      cases hx; cases hpq; rfl
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hcast : ((boxPlaqs4D M R_B z₀).card : ℝ) ≤ (Fintype.card BoxIdx : ℝ) := by
    exact_mod_cast hle_nat
  rw [hcard_idx] at hcast
  push_cast at hcast
  linarith

/-- **`SFGP0` (`condExpectGood4D_and_cumulant4_boxAxialGauge_invariance`).**
    Unconditional localized axial-comb gauge-fixing theorem on periodic `cube4 M`:
    1. `localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀` is open, measurable, `gaugeTransform4D`-
       invariant, and contains `globalPlaqSmallFieldEvent F_sc ε_loc M`;
    2. Replacing `U` by `boxAxialGauge4D U z₀` leaves `ymExpect4D`, `condExpectGood4D`, and
       `condSiteCumulant4Good4D` over `spanningCutSetGoodEvent4D F_sc ε₀ M R_cut` identically
       invariant, and every single-site gauge transform `Function.update 1 x₁ g₀` leaves
       `plaqCubeCellField`, `spanningCutSetGoodEvent4D`, and `localBoxPlaqSmallField4D` invariant;
    3. Whenever `R_B + 1 < M`, `0 ≤ ε_loc`, and `U ∈ localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀`,
       `boxAxialGauge4D U z₀` sets all comb-tree links in `[0, R_B]^4` to `1`
       (`IsBoxCombTreeZero`), bounds every link in `[0, R_B]^4` by
       `frobNorm (ρ(U_ax(x, μ)) - 1)^2 ≤ 36 * R_B * (R_B + 1)^4 * ε_loc` with zero `M^4` factor,
       and satisfies tree-fixed linearized-curl Hessian coercivity. -/
theorem condExpectGood4D_and_cumulant4_boxAxialGauge_invariance
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {M : ℕ} [NeZero M] (z₀ : Site4D (cube4 M)) :
    (∀ (ε_loc : ℝ) (R_B : ℕ),
      IsOpen (localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀) ∧
      MeasurableSet (localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀) ∧
      globalPlaqSmallFieldEvent F_sc ε_loc M ⊆ localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀ ∧
      ∀ (g : Site4D (cube4 M) → G_sc) (U : Link4D (cube4 M) → G_sc),
        gaugeTransform4D g U ∈ localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀ ↔
          U ∈ localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀) ∧
    (∀ (ε₀ β : ℝ) (R_cut : ℕ) {Φ : (Link4D (cube4 M) → G_sc) → ℝ},
      (∀ (g : Site4D (cube4 M) → G_sc) (U : Link4D (cube4 M) → G_sc),
        Φ (gaugeTransform4D g U) = Φ U) →
      ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M) (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
        ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M) Φ ∧
      condExpectGood4D G_sc F_sc.wilsonPlaq β (cube4 M)
          (spanningCutSetGoodEvent4D F_sc ε₀ M R_cut) (fun U ↦ Φ (boxAxialGauge4D U z₀)) =
        condExpectGood4D G_sc F_sc.wilsonPlaq β (cube4 M)
          (spanningCutSetGoodEvent4D F_sc ε₀ M R_cut) Φ) ∧
    (∀ (ε₀ β : ℝ) (R_cut : ℕ) (σ : Fin 4 → Site4D (cube4 M)),
      condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq β (cube4 M)
          (spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)
          (fun z U ↦ plaqCubeCellField F_sc.wilsonPlaq z (boxAxialGauge4D U z₀)) σ =
        condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq β (cube4 M)
          (spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)
          (plaqCubeCellField F_sc.wilsonPlaq) σ) ∧
    (∀ (x₁ z : Site4D (cube4 M)) (g₀ : G_sc) (U : Link4D (cube4 M) → G_sc)
        (ε₀ : ℝ) (R_cut : ℕ),
      plaqCubeCellField F_sc.wilsonPlaq z (gaugeTransform4D (Function.update 1 x₁ g₀) U) =
        plaqCubeCellField F_sc.wilsonPlaq z U ∧
      (gaugeTransform4D (Function.update 1 x₁ g₀) U ∈
          spanningCutSetGoodEvent4D F_sc ε₀ M R_cut ↔
        U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)) ∧
    (∀ {R_B : ℕ}, R_B + 1 < M → ∀ {ε_loc : ℝ}, 0 ≤ ε_loc →
      ∀ U ∈ localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀,
        IsBoxCombTreeZero z₀ R_B (fun e ↦ F_sc.rep.ρ (boxAxialGauge4D U z₀ e) - 1) ∧
        (∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4,
            frobNorm (F_sc.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
              36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε_loc) ∧
        (∀ B : Link4D (cube4 M) → Matrix (Fin d_sc) (Fin d_sc) ℂ,
          IsBoxCombTreeZero z₀ R_B B →
          (∑ x ∈ Finset.univ.filter (fun y : Site4D (cube4 M) ↦
                ∀ α : Fin 4, relBoxCoord4D z₀ y α ≤ R_B),
              ∑ μ : Fin 4, frobNorm (B (x, μ)) ^ 2) ≤
            12 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 *
              ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2)) := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hplaq_conj : ∀ (g : Site4D (cube4 M) → G_sc) (U : Link4D (cube4 M) → G_sc)
      (p : Plaquette4D (cube4 M)),
      F_sc.wilsonPlaq (plaquetteHolonomy4D (gaugeTransform4D g U) p) =
        F_sc.wilsonPlaq (plaquetteHolonomy4D U p) := by
    intro g U p
    rw [plaquetteHolonomy4D_gaugeTransform]
    exact charPlaq_conj G_sc F_sc.rep (g p.1) (plaquetteHolonomy4D U p)
  have hcell_inv : ∀ (z : Site4D (cube4 M)) (g : Site4D (cube4 M) → G_sc)
      (U : Link4D (cube4 M) → G_sc),
      plaqCubeCellField F_sc.wilsonPlaq z (gaugeTransform4D g U) =
        plaqCubeCellField F_sc.wilsonPlaq z U := by
    intro z g U
    unfold plaqCubeCellField
    congr 1
    exact Finset.sum_congr rfl fun f _ ↦ hplaq_conj g U _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ε_loc R_B
    have heq_set : localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀ =
        ⋂ p ∈ boxPlaqs4D M R_B z₀,
          {U : Link4D (cube4 M) → G_sc |
            F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < ε_loc} := by
      ext U; simp [localBoxPlaqSmallField4D]
    have hopen : IsOpen (localBoxPlaqSmallField4D F_sc ε_loc M R_B z₀) := by
      rw [heq_set]
      refine isOpen_biInter_finset fun p _ ↦ ?_
      have hc : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
          F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)) := by
        have hhol : Continuous (fun U : Link4D (cube4 M) → G_sc ↦ plaquetteHolonomy4D U p) := by
          unfold plaquetteHolonomy4D
          have hlink : ∀ e : Link4D (cube4 M),
              Continuous (fun U : Link4D (cube4 M) → G_sc ↦ U e) :=
            fun e ↦ continuous_apply e
          exact (((hlink _).mul (hlink _)).mul (hlink _).inv).mul (hlink _).inv
        exact continuous_const.sub (hs_cont.comp hhol)
      exact isOpen_lt hc continuous_const
    refine ⟨hopen, hopen.measurableSet, fun U hU p _ ↦ hU p, fun g U ↦ ?_⟩
    change (∀ p ∈ boxPlaqs4D M R_B z₀,
        F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D (gaugeTransform4D g U) p) <
          ε_loc) ↔
      (∀ p ∈ boxPlaqs4D M R_B z₀,
        F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < ε_loc)
    simp only [hplaq_conj g U]
  · intro ε₀ β R_cut Φ hΦ
    have hpt : (fun U : Link4D (cube4 M) → G_sc ↦ Φ (boxAxialGauge4D U z₀)) = Φ := by
      funext U
      exact hΦ (boxAxialTreeHolonomy4D U z₀) U
    rw [hpt]
    exact ⟨rfl, rfl⟩
  · intro ε₀ β R_cut σ
    have hpt : (fun z (U : Link4D (cube4 M) → G_sc) ↦
        plaqCubeCellField F_sc.wilsonPlaq z (boxAxialGauge4D U z₀)) =
        plaqCubeCellField F_sc.wilsonPlaq := by
      funext z U
      exact hcell_inv z (boxAxialTreeHolonomy4D U z₀) U
    rw [hpt]
  · intro x₁ z g₀ U ε₀ R_cut
    exact ⟨hcell_inv z (Function.update 1 x₁ g₀) U,
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.2.1
        (Function.update 1 x₁ g₀) U⟩
  · intro R_B hRM ε_loc hε_nn U hU
    obtain ⟨_, _, h3, h2, h1, h0⟩ :=
      boxAxialGauge4D_gauge_and_tree_links_eq_one F_sc.rep U z₀
    have htree :
        IsBoxCombTreeZero z₀ R_B (fun e ↦ F_sc.rep.ρ (boxAxialGauge4D U z₀ e) - 1) := by
      refine ⟨fun y _ _ hy3 ↦ ?_, fun y _ hy30 _ hy2 ↦ ?_,
        fun y _ hy30 hy20 _ hy1 ↦ ?_, fun y _ hy30 hy20 hy10 _ hy0 ↦ ?_⟩
      · dsimp only; rw [h3 y hy3, F_sc.rep.ρ_one, sub_self]
      · dsimp only; rw [h2 y hy30 hy2, F_sc.rep.ρ_one, sub_self]
      · dsimp only; rw [h1 y hy30 hy20 hy1, F_sc.rep.ρ_one, sub_self]
      · dsimp only; rw [h0 y hy30 hy20 hy10 hy0, F_sc.rep.ρ_one, sub_self]
    refine ⟨htree, fun x hx μ ↦ ?_, fun B hB ↦
      (treeFixed_linPlaqCurl_coercive_and_zero_kernel hRM z₀ B hB).2.1⟩
    have hlad := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le hRM F_sc.rep U z₀ x hx μ).2.1
    have hfrob_id := (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit
      (M := M) F_sc).1 (boxAxialGauge4D U z₀ (x, μ))
    have hone : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := by
      have hud : (d_sc : ℝ) - F_sc.wilsonPlaq 1 =
          unitaryDefect (repToUnitaryHom F_sc.rep 1) := rfl
      rw [map_one] at hud
      have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin d_sc) ℂ)
      change unitaryDefect (1 : Matrix.unitaryGroup (Fin d_sc) ℂ) =
        (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d_sc) (Fin d_sc) ℂ) - 1) ^ 2 at h0
      rw [sub_self, frobNorm_zero] at h0
      linarith
    have hdef_eq : ∀ g : G_sc,
        (d_sc : ℝ) - charPlaq G_sc F_sc.rep g = F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq g := by
      intro g; rw [hone]; rfl
    have hfrob_le : frobNorm (F_sc.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2 ≤
        6 * (R_B : ℝ) * ∑ p ∈ boxPlaqs4D M R_B z₀,
          (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)) := by
      have hm := mul_le_mul_of_nonneg_left hlad zero_le_two
      have hrw := hdef_eq (boxAxialGauge4D U z₀ (x, μ))
      have hsum_rw : (∑ p ∈ boxPlaqs4D M R_B z₀,
            ((d_sc : ℝ) - charPlaq G_sc F_sc.rep (plaquetteHolonomy4D U p))) =
          ∑ p ∈ boxPlaqs4D M R_B z₀,
            (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)) :=
        Finset.sum_congr rfl fun p _ ↦ hdef_eq _
      rw [hrw, hsum_rw] at hm
      linarith [hfrob_id]
    have hsum_eps : (∑ p ∈ boxPlaqs4D M R_B z₀,
          (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
        6 * ((R_B : ℝ) + 1) ^ 4 * ε_loc := by
      calc (∑ p ∈ boxPlaqs4D M R_B z₀,
              (F_sc.wilsonPlaq 1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)))
          ≤ ∑ _p ∈ boxPlaqs4D M R_B z₀, ε_loc :=
            Finset.sum_le_sum fun p hp ↦ (hU p hp).le
        _ = ((boxPlaqs4D M R_B z₀).card : ℝ) * ε_loc := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * ((R_B : ℝ) + 1) ^ 4) * ε_loc :=
            mul_le_mul_of_nonneg_right (card_boxPlaqs4D_le_sfgp M R_B z₀) hε_nn
    calc frobNorm (F_sc.rep.ρ (boxAxialGauge4D U z₀ (x, μ)) - 1) ^ 2
        ≤ 6 * (R_B : ℝ) * (6 * ((R_B : ℝ) + 1) ^ 4 * ε_loc) :=
          hfrob_le.trans (mul_le_mul_of_nonneg_left hsum_eps (by positivity))
      _ = 36 * (R_B : ℝ) * ((R_B : ℝ) + 1) ^ 4 * ε_loc := by ring

/-! ## Section 1 (SFGP1). Maurey box 4th moment and perturbed-Gaussian 4-point cumulant pinch -/

/-- **`SFGP1` (`maurey_box_fourth_moment_le`).**
    Dimension-free centered fourth-moment bound on `[a, b]^D` (`a < b`, `0 < κ`, `0 ≤ L_lip`)
    under any `κ`-strongly midpoint-convex potential `W`:
    `boxProbExpect D a b W (fun x ↦ (f x - boxProbExpect D a b W f) ^ 4) ≤ 96 * L_lip ^ 4 / κ ^ 2`.
    Proved from `maurey_box_strong_midpoint_convex_subgaussian_mgf` (`PLHJ2`) and
    `boxIterIntegral_eq_setIntegral` (`BMB1`) with zero PDE. -/
theorem maurey_box_fourth_moment_le
    (D : ℕ) {a b κ L_lip : ℝ} (hlt : a < b) (hκ : 0 < κ) (hL : 0 ≤ L_lip)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    let E_K := boxProbExpect D a b W
    E_K (fun x ↦ (f x - E_K f) ^ 4) ≤ 96 * L_lip ^ 4 / κ ^ 2 := by
  dsimp only
  set E_K := boxProbExpect D a b W
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_cont : Continuous w0 := Real.continuous_exp.comp hW_cont.neg
  have hS_comp : IsCompact (boxSet D a b) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_meas : MeasurableSet (boxSet D a b) := hS_comp.isClosed.measurableSet
  have hbox_mono : ∀ {g₁ g₂ : (Fin D → ℝ) → ℝ}, Continuous g₁ → Continuous g₂ →
      (∀ x ∈ boxSet D a b, g₁ x ≤ g₂ x) →
      boxIterIntegral D a b g₁ ≤ boxIterIntegral D a b g₂ := by
    intro g₁ g₂ hc1 hc2 hpt
    rw [boxIterIntegral_eq_setIntegral hlt.le D hc1, boxIterIntegral_eq_setIntegral hlt.le D hc2]
    exact setIntegral_mono_on (ContinuousOn.integrableOn_compact hS_comp hc1.continuousOn)
      (ContinuousOn.integrableOn_compact hS_comp hc2.continuousOn) hS_meas hpt
  have hbox_add : ∀ {g₁ g₂ : (Fin D → ℝ) → ℝ}, Continuous g₁ → Continuous g₂ →
      boxIterIntegral D a b (fun x ↦ g₁ x + g₂ x) =
        boxIterIntegral D a b g₁ + boxIterIntegral D a b g₂ := by
    intro g₁ g₂ hc1 hc2
    have hc12 : Continuous (fun x ↦ g₁ x + g₂ x) := hc1.add hc2
    rw [boxIterIntegral_eq_setIntegral hlt.le D hc12,
      boxIterIntegral_eq_setIntegral hlt.le D hc1,
      boxIterIntegral_eq_setIntegral hlt.le D hc2]
    exact integral_add (ContinuousOn.integrableOn_compact hS_comp hc1.continuousOn)
      (ContinuousOn.integrableOn_compact hS_comp hc2.continuousOn)
  have hbox_cmul : ∀ (c : ℝ) {g : (Fin D → ℝ) → ℝ}, Continuous g →
      boxIterIntegral D a b (fun x ↦ c * g x) = c * boxIterIntegral D a b g := by
    intro c g hcg
    have hccg : Continuous (fun x ↦ c * g x) := continuous_const.mul hcg
    rw [boxIterIntegral_eq_setIntegral hlt.le D hccg,
      boxIterIntegral_eq_setIntegral hlt.le D hcg]
    exact integral_const_mul c g
  have hZ_nn : 0 ≤ boxIterIntegral D a b w0 := by
    have h0 : boxIterIntegral D a b (fun _ ↦ (0 : ℝ)) = 0 := by
      simpa only [zero_mul] using hbox_cmul 0 hw0_cont
    rw [← h0]
    exact hbox_mono continuous_const hw0_cont fun x _ ↦ (Real.exp_pos _).le
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · let x₀ : Fin D → ℝ := fun _ ↦ a
    have hx₀_mem : ∀ i : Fin D, x₀ i ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hlt.le⟩
    have hf_const : ∀ x ∈ boxSet D a b, f x = f x₀ := by
      intro x hx
      have hlip := hf_lip x x₀ (fun i ↦ hx i (Set.mem_univ i)) hx₀_mem
      rw [zero_mul] at hlip
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
    by_cases hZ0 : boxIterIntegral D a b w0 = 0
    · unfold E_K boxProbExpect
      rw [hZ0, div_zero]
      positivity
    · have hEf : E_K f = f x₀ := by
        unfold E_K boxProbExpect
        have heq_int : boxIterIntegral D a b (fun x ↦ f x * w0 x) =
            boxIterIntegral D a b (fun x ↦ f x₀ * w0 x) := by
          refine le_antisymm
            (hbox_mono (hf_cont.mul hw0_cont) (continuous_const.mul hw0_cont) fun x hx ↦ ?_)
            (hbox_mono (continuous_const.mul hw0_cont) (hf_cont.mul hw0_cont) fun x hx ↦ ?_)
          · rw [hf_const x hx]
          · rw [hf_const x hx]
        rw [heq_int, hbox_cmul (f x₀) hw0_cont, mul_div_cancel_right₀ _ hZ0]
      have hint0 : boxIterIntegral D a b (fun x ↦ (f x - E_K f) ^ 4 * w0 x) ≤ 0 := by
        have h0 : boxIterIntegral D a b (fun _ ↦ (0 : ℝ)) = 0 := by
          simpa only [zero_mul] using hbox_cmul 0 hw0_cont
        rw [← h0]
        refine hbox_mono (((hf_cont.sub continuous_const).pow 4).mul hw0_cont)
          continuous_const fun x hx ↦ ?_
        rw [hEf, hf_const x hx, sub_self]
        norm_num
      have hle0 : E_K (fun x ↦ (f x - E_K f) ^ 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hint0 hZ_nn
      exact hle0.trans (by positivity)
  · set t : ℝ := Real.sqrt (2 * κ) / L_lip
    have ht2 : L_lip ^ 2 * t ^ 2 / κ = 2 := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * κ)]
      field_simp [hL_pos.ne', hκ.ne']
    have ht4 : t ^ 4 = 4 * κ ^ 2 / L_lip ^ 4 := by
      have htsq : t ^ 2 = 2 * κ / L_lip ^ 2 := by
        dsimp only [t]
        rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * κ)]
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (2 * κ / L_lip ^ 2) ^ 2 := by rw [htsq]
        _ = 4 * κ ^ 2 / L_lip ^ 4 := by ring
    have hmgf_pos := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL hW_cont
      hf_cont hW_sc hf_lip t).2
    have hmgf_neg := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ hL hW_cont
      hf_cont hW_sc hf_lip (-t)).2
    have hneg_t : L_lip ^ 2 * (-t) ^ 2 / κ = 2 := by rw [neg_sq]; exact ht2
    rw [ht2] at hmgf_pos
    rw [hneg_t] at hmgf_neg
    have hu4_le : ∀ u : ℝ, u ^ 4 ≤ 24 * (Real.exp u + Real.exp (-u)) := by
      intro u
      have hfac := Real.pow_div_factorial_le_exp (|u|) (abs_nonneg u) 4
      have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [h4] at hfac
      have habs4 : |u| ^ 4 = u ^ 4 := by
        calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
          _ = (u ^ 2) ^ 2 := by rw [sq_abs]
          _ = u ^ 4 := by ring
      rw [habs4] at hfac
      have hexp_abs : Real.exp (|u|) ≤ Real.exp u + Real.exp (-u) := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
        · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
      linarith
    have hpt_le : ∀ x ∈ boxSet D a b,
        (t ^ 4 * (f x - E_K f) ^ 4) * w0 x ≤
          24 * (Real.exp (t * (f x - E_K f)) * w0 x +
            Real.exp ((-t) * (f x - E_K f)) * w0 x) := by
      intro x _
      have hw_nn : 0 ≤ w0 x := (Real.exp_pos _).le
      have h1 := hu4_le (t * (f x - E_K f))
      have hrw1 : (t * (f x - E_K f)) ^ 4 = t ^ 4 * (f x - E_K f) ^ 4 := by ring
      have hrw2 : -(t * (f x - E_K f)) = (-t) * (f x - E_K f) := by ring
      rw [hrw1, hrw2] at h1
      have hm := mul_le_mul_of_nonneg_right h1 hw_nn
      have hdist : 24 * (Real.exp (t * (f x - E_K f)) +
          Real.exp ((-t) * (f x - E_K f))) * w0 x =
          24 * (Real.exp (t * (f x - E_K f)) * w0 x +
            Real.exp ((-t) * (f x - E_K f)) * w0 x) := by ring
      linarith
    have hcont_lhs : Continuous (fun x ↦ (t ^ 4 * (f x - E_K f) ^ 4) * w0 x) :=
      (continuous_const.mul ((hf_cont.sub continuous_const).pow 4)).mul hw0_cont
    have hcont_ep : Continuous (fun x ↦ Real.exp (t * (f x - E_K f)) * w0 x) :=
      (Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))).mul hw0_cont
    have hcont_en : Continuous (fun x ↦ Real.exp ((-t) * (f x - E_K f)) * w0 x) :=
      (Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))).mul hw0_cont
    have hcont_sum : Continuous (fun x ↦
        Real.exp (t * (f x - E_K f)) * w0 x +
          Real.exp ((-t) * (f x - E_K f)) * w0 x) :=
      hcont_ep.add hcont_en
    have hcont_rhs : Continuous (fun x ↦
        24 * (Real.exp (t * (f x - E_K f)) * w0 x +
          Real.exp ((-t) * (f x - E_K f)) * w0 x)) :=
      continuous_const.mul hcont_sum
    have hint_le := hbox_mono hcont_lhs hcont_rhs hpt_le
    have hlhs_eq : boxIterIntegral D a b (fun x ↦ (t ^ 4 * (f x - E_K f) ^ 4) * w0 x) =
        t ^ 4 * boxIterIntegral D a b (fun x ↦ (f x - E_K f) ^ 4 * w0 x) := by
      have hc4 : Continuous (fun x ↦ (f x - E_K f) ^ 4 * w0 x) :=
        ((hf_cont.sub continuous_const).pow 4).mul hw0_cont
      simpa only [mul_assoc] using hbox_cmul (t ^ 4) hc4
    rw [hlhs_eq, hbox_cmul 24 hcont_sum, hbox_add hcont_ep hcont_en] at hint_le
    have hdiv_le := div_le_div_of_nonneg_right hint_le hZ_nn
    have hdiv_lhs : t ^ 4 * boxIterIntegral D a b (fun x ↦ (f x - E_K f) ^ 4 * w0 x) /
        boxIterIntegral D a b w0 = t ^ 4 * E_K (fun x ↦ (f x - E_K f) ^ 4) :=
      mul_div_assoc _ _ _
    have hdiv_rhs : 24 * (boxIterIntegral D a b (fun x ↦ Real.exp (t * (f x - E_K f)) * w0 x) +
          boxIterIntegral D a b (fun x ↦ Real.exp ((-t) * (f x - E_K f)) * w0 x)) /
        boxIterIntegral D a b w0 =
        24 * (E_K (fun x ↦ Real.exp (t * (f x - E_K f))) +
          E_K (fun x ↦ Real.exp ((-t) * (f x - E_K f)))) := by
      unfold E_K boxProbExpect
      rw [mul_div_assoc, add_div]
    rw [hdiv_lhs, hdiv_rhs] at hdiv_le
    have hexp2_lt8 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [he2]
      nlinarith [Real.exp_pos 1]
    have h48_le : t ^ 4 * E_K (fun x ↦ (f x - E_K f) ^ 4) ≤ 384 := by
      linarith [hdiv_le, hmgf_pos, hmgf_neg, hexp2_lt8]
    rw [ht4] at h48_le
    have hL4_pos : 0 < L_lip ^ 4 := by positivity
    have hm1 := (div_mul_eq_mul_div (4 * κ ^ 2) (L_lip ^ 4)
      (E_K (fun x ↦ (f x - E_K f) ^ 4))).symm
    rw [← hm1, div_le_iff₀ hL4_pos] at h48_le
    rw [le_div_iff₀ (pow_pos hκ 2)]
    linarith

/-- Connected 4-point cumulant of observables `Φ : Fin 4 → α → ℝ` under `μ`. -/
def probConnCumulant4 {α : Type*} [MeasurableSpace α] (μ : Measure α) (Φ : Fin 4 → α → ℝ) : ℝ :=
  let m := fun i : Fin 4 ↦ ∫ b, Φ i b ∂μ
  let c := fun (i : Fin 4) (b : α) ↦ Φ i b - m i
  (∫ b, (∏ i : Fin 4, c i b) ∂μ) -
    (∫ b, c 0 b * c 1 b ∂μ) * (∫ b, c 2 b * c 3 b ∂μ) -
    (∫ b, c 0 b * c 2 b ∂μ) * (∫ b, c 1 b * c 3 b ∂μ) -
    (∫ b, c 0 b * c 3 b ∂μ) * (∫ b, c 1 b * c 2 b ∂μ)

/-- Conditional Boltzmann-Haar ball expectation `(∫_{Ω_B} f * W dμ) / (∫_{Ω_B} W dμ)`. -/
def condBallExpect {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω_B : Set α)
    (W f : α → ℝ) : ℝ :=
  (∫ b, Ω_B.indicator (fun x ↦ f x * W x) b ∂μ) / (∫ b, Ω_B.indicator W b ∂μ)

/-- Connected 4-point cumulant of `Φ : Fin 4 → α → ℝ` under `condBallExpect μ Ω_B W`. -/
def condBallCumulant4 {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω_B : Set α)
    (W : α → ℝ) (Φ : Fin 4 → α → ℝ) : ℝ :=
  let m := fun i : Fin 4 ↦ condBallExpect μ Ω_B W (Φ i)
  let c := fun (i : Fin 4) (b : α) ↦ Φ i b - m i
  condBallExpect μ Ω_B W (fun b ↦ ∏ i : Fin 4, c i b) -
    condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 1 b) *
      condBallExpect μ Ω_B W (fun b ↦ c 2 b * c 3 b) -
    condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 2 b) *
      condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 3 b) -
    condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 3 b) *
      condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 2 b)

/-- **`SFGP1` (`perturbedProb_cumulant4_diff_le`).**
    Quantitative 4-point connected cumulant stability on a measurable ball `Ω_B` under a perturbed
    Boltzmann-Haar weight `W` (`|W b - 1| ≤ η_W ≤ 1 / 4` on `Ω_B`, `(μ Ω_Bᶜ).toReal ≤ η_tail ≤ 1/4`)
    and observable remainder `|Φ i b - Φ_quad i b| ≤ η_obs ≤ B_quad` (`|Φ_quad i b| ≤ B_quad` with
    centered `∫ Φ_quad i dμ = 0`, `1 ≤ B_quad`): `condBallCumulant4 μ Ω_B W Φ` approximates
    `probConnCumulant4 μ Φ_quad` within `3000 * B_quad ^ 3 * η_obs + 3000 * B_quad ^ 4 * (η_W +
    η_tail)`, decaying as `O(1 / √β)` in general and `O(1 / β)` when `Φ` and `W` are `±B`-even. -/
theorem perturbedProb_cumulant4_diff_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Ω_B : Set α} (hΩ : MeasurableSet Ω_B)
    {W : α → ℝ} (hW_meas : AEStronglyMeasurable W μ)
    {Φ Φ_quad : Fin 4 → α → ℝ}
    (hΦ_meas : ∀ i : Fin 4, AEStronglyMeasurable (Φ i) μ)
    (hΦq_int : ∀ i : Fin 4, Integrable (Φ_quad i) μ)
    (hΦq_zero : ∀ i : Fin 4, ∫ b, Φ_quad i b ∂μ = 0)
    {η_tail η_W η_obs B_quad : ℝ}
    (hη_t0 : 0 ≤ η_tail) (hη_t4 : η_tail ≤ 1 / 4)
    (hη_W0 : 0 ≤ η_W) (hη_W4 : η_W ≤ 1 / 4)
    (hη_o0 : 0 ≤ η_obs) (hB1 : 1 ≤ B_quad) (hη_oB : η_obs ≤ B_quad)
    (htail : (μ Ω_Bᶜ).toReal ≤ η_tail)
    (hW_bd : ∀ b ∈ Ω_B, |W b - 1| ≤ η_W)
    (hobs_bd : ∀ (i : Fin 4), ∀ b ∈ Ω_B, |Φ i b - Φ_quad i b| ≤ η_obs)
    (hquad_bd : ∀ (i : Fin 4) (b : α), |Φ_quad i b| ≤ B_quad) :
    |condBallCumulant4 μ Ω_B W Φ - probConnCumulant4 μ Φ_quad| ≤
      3000 * B_quad ^ 3 * η_obs + 3000 * B_quad ^ 4 * (η_W + η_tail) := by
  have hB0 : 0 ≤ B_quad := by linarith
  have hW_int : Integrable (Ω_B.indicator W) μ := by
    refine Integrable.mono' (integrable_const (2 : ℝ)) (hW_meas.indicator hΩ)
      (Eventually.of_forall fun b ↦ ?_)
    by_cases hb : b ∈ Ω_B
    · simp only [Set.indicator_of_mem hb, Real.norm_eq_abs]
      have h1 := abs_le.mp (hW_bd b hb)
      exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · simp [hb]
  have hind_int : ∀ {F : α → ℝ} {M : ℝ}, AEStronglyMeasurable F μ → 0 ≤ M →
      (∀ b ∈ Ω_B, |F b| ≤ M) → Integrable (Ω_B.indicator (fun x ↦ F x * W x)) μ := by
    intro F M hFm hM hFb
    refine Integrable.mono' (integrable_const (2 * M)) ((hFm.mul hW_meas).indicator hΩ)
      (Eventually.of_forall fun b ↦ ?_)
    by_cases hb : b ∈ Ω_B
    · simp only [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_mul]
      have hw : |W b| ≤ 2 := by
        have h1 := abs_le.mp (hW_bd b hb)
        exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hm := mul_le_mul (hFb b hb) hw (abs_nonneg _) (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hb, norm_zero]; positivity
  have hΦq_meas : ∀ i : Fin 4, AEStronglyMeasurable (Φ_quad i) μ :=
    fun i ↦ (hΦq_int i).aestronglyMeasurable
  have hW_pos : (1 / 2 : ℝ) ≤ ∫ b, Ω_B.indicator W b ∂μ :=
    (even_cosh_tilt_and_prob_ratio_perturb_le.2 μ hΩ hW_int
      (hind_int (F := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const zero_le_one
        (fun _ _ ↦ by norm_num))
      (integrable_const (1 : ℝ)) hη_t0 hη_t4 hη_W0 hη_W4 zero_le_one zero_le_one
      htail hW_bd (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)).1
  have hZ_pos : 0 < ∫ b, Ω_B.indicator W b ∂μ := by linarith
  have hcond_bd : ∀ {F : α → ℝ} {M : ℝ}, AEStronglyMeasurable F μ → 0 ≤ M →
      (∀ b ∈ Ω_B, |F b| ≤ M) → |condBallExpect μ Ω_B W F| ≤ M := by
    intro F M hFm hM hFb
    dsimp only [condBallExpect]
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ b, Ω_B.indicator (fun x ↦ F x * W x) b ∂μ|
        ≤ ∫ b, |Ω_B.indicator (fun x ↦ F x * W x) b| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ b, M * Ω_B.indicator W b ∂μ := by
          refine integral_mono (hind_int hFm hM hFb).abs (hW_int.const_mul M) fun b ↦ ?_
          by_cases hb : b ∈ Ω_B
          · have hw_nn : 0 ≤ W b := by
              have h1 := hW_bd b hb; linarith [(abs_le.mp h1).1]
            simp only [Set.indicator_of_mem hb, abs_mul, abs_of_nonneg hw_nn]
            exact mul_le_mul_of_nonneg_right (hFb b hb) hw_nn
          · simp [hb]
      _ = M * ∫ b, Ω_B.indicator W b ∂μ := integral_const_mul _ _
  have hΦ_on_bd : ∀ (i : Fin 4), ∀ b ∈ Ω_B, |Φ i b| ≤ 2 * B_quad := by
    intro i b hb
    have h1 := abs_add_le (Φ_quad i b) (Φ i b - Φ_quad i b)
    rw [add_sub_cancel] at h1
    linarith [hquad_bd i b, hobs_bd i b hb]
  let m : Fin 4 → ℝ := fun i ↦ condBallExpect μ Ω_B W (Φ i)
  set δ₁ : ℝ := 2 * η_obs + 4 * B_quad * (η_W + η_tail)
  have hm_bd : ∀ i : Fin 4, |m i| ≤ δ₁ := by
    intro i
    have hp := (even_cosh_tilt_and_prob_ratio_perturb_le.2 μ hΩ hW_int
      (hind_int (hΦ_meas i) (by positivity) (hΦ_on_bd i))
      (hΦq_int i) hη_t0 hη_t4 hη_W0 hη_W4 hη_o0 hB0 htail hW_bd (hobs_bd i) (hquad_bd i)).2
    dsimp only [m, condBallExpect]
    rw [hΦq_zero i, sub_zero] at hp
    linarith
  have hm_2B : ∀ i : Fin 4, |m i| ≤ 2 * B_quad :=
    fun i ↦ hcond_bd (hΦ_meas i) (by positivity) (hΦ_on_bd i)
  let c : Fin 4 → α → ℝ := fun i b ↦ Φ i b - m i
  set η_c : ℝ := η_obs + δ₁
  have hη_c_nn : 0 ≤ η_c := by dsimp only [η_c, δ₁]; positivity
  have hc_diff : ∀ (i : Fin 4), ∀ b ∈ Ω_B, |c i b - Φ_quad i b| ≤ η_c := by
    intro i b hb
    dsimp only [c, η_c]
    have h1 := abs_sub (Φ i b - Φ_quad i b) (m i)
    rw [show (Φ i b - Φ_quad i b) - m i = (Φ i b - m i) - Φ_quad i b by ring] at h1
    linarith [hobs_bd i b hb, hm_bd i]
  have hc_bd : ∀ (i : Fin 4), ∀ b ∈ Ω_B, |c i b| ≤ 4 * B_quad := by
    intro i b hb
    dsimp only [c]
    have h1 := abs_sub (Φ i b) (m i)
    linarith [hΦ_on_bd i b hb, hm_2B i]
  have hpair_int : ∀ i j : Fin 4, Integrable (fun b ↦ Φ_quad i b * Φ_quad j b) μ := by
    intro i j
    refine Integrable.mono' (integrable_const (B_quad ^ 2)) ((hΦq_meas i).mul (hΦq_meas j))
      (Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hm := mul_le_mul (hquad_bd i b) (hquad_bd j b) (abs_nonneg _) hB0
    nlinarith
  have hpair_diff : ∀ i j : Fin 4,
      |condBallExpect μ Ω_B W (fun b ↦ c i b * c j b) -
        ∫ b, Φ_quad i b * Φ_quad j b ∂μ| ≤
        10 * B_quad * η_c + 4 * B_quad ^ 2 * (η_W + η_tail) := by
    intro i j
    have hp_obs : ∀ b ∈ Ω_B, |c i b * c j b - Φ_quad i b * Φ_quad j b| ≤ 5 * B_quad * η_c := by
      intro b hb
      have hid : c i b * c j b - Φ_quad i b * Φ_quad j b =
          (c i b - Φ_quad i b) * c j b + Φ_quad i b * (c j b - Φ_quad j b) := by ring
      rw [hid]
      have htri := abs_add_le ((c i b - Φ_quad i b) * c j b) (Φ_quad i b * (c j b - Φ_quad j b))
      rw [abs_mul, abs_mul] at htri
      have m1 := mul_le_mul (hc_diff i b hb) (hc_bd j b hb) (abs_nonneg _) hη_c_nn
      have m2 := mul_le_mul (hquad_bd i b) (hc_diff j b hb) (abs_nonneg _) hB0
      linarith [(by ring : η_c * (4 * B_quad) + B_quad * η_c = 5 * B_quad * η_c)]
    have hp_on : ∀ b ∈ Ω_B, |c i b * c j b| ≤ 16 * B_quad ^ 2 := by
      intro b hb; rw [abs_mul]
      have hm := mul_le_mul (hc_bd i b hb) (hc_bd j b hb) (abs_nonneg _) (by positivity)
      linarith [(by ring : 4 * B_quad * (4 * B_quad) = 16 * B_quad ^ 2)]
    have hp_qbd : ∀ b : α, |Φ_quad i b * Φ_quad j b| ≤ B_quad ^ 2 := by
      intro b; rw [abs_mul]
      have hm := mul_le_mul (hquad_bd i b) (hquad_bd j b) (abs_nonneg _) hB0
      linarith [(by ring : B_quad * B_quad = B_quad ^ 2)]
    have hcm : AEStronglyMeasurable (fun b ↦ c i b * c j b) μ :=
      ((hΦ_meas i).sub aestronglyMeasurable_const).mul ((hΦ_meas j).sub aestronglyMeasurable_const)
    have hp := (even_cosh_tilt_and_prob_ratio_perturb_le.2 μ hΩ hW_int
      (hind_int hcm (by positivity) hp_on) (hpair_int i j)
      hη_t0 hη_t4 hη_W0 hη_W4 (by positivity : 0 ≤ 5 * B_quad * η_c) (by positivity)
      htail hW_bd hp_obs hp_qbd).2
    dsimp only [condBallExpect]
    linarith
  have hpair_q_bd : ∀ i j : Fin 4, |∫ b, Φ_quad i b * Φ_quad j b ∂μ| ≤ B_quad ^ 2 := by
    intro i j
    calc |∫ b, Φ_quad i b * Φ_quad j b ∂μ|
        ≤ ∫ b, |Φ_quad i b * Φ_quad j b| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _b, B_quad ^ 2 ∂μ := integral_mono (hpair_int i j).abs (integrable_const _)
            fun b ↦ by
              rw [abs_mul]
              have hm := mul_le_mul (hquad_bd i b) (hquad_bd j b) (abs_nonneg _) hB0
              linarith [(by ring : B_quad * B_quad = B_quad ^ 2)]
      _ = B_quad ^ 2 := by simp
  have hpair_c_bd : ∀ i j : Fin 4,
      |condBallExpect μ Ω_B W (fun b ↦ c i b * c j b)| ≤ 16 * B_quad ^ 2 := by
    intro i j
    have hcm : AEStronglyMeasurable (fun b ↦ c i b * c j b) μ :=
      ((hΦ_meas i).sub aestronglyMeasurable_const).mul ((hΦ_meas j).sub aestronglyMeasurable_const)
    refine hcond_bd hcm (by positivity) fun b hb ↦ ?_
    rw [abs_mul]
    have hm := mul_le_mul (hc_bd i b hb) (hc_bd j b hb) (abs_nonneg _) (by positivity)
    linarith [(by ring : 4 * B_quad * (4 * B_quad) = 16 * B_quad ^ 2)]
  have hpair_prod : ∀ i₁ j₁ i₂ j₂ : Fin 4,
      |condBallExpect μ Ω_B W (fun b ↦ c i₁ b * c j₁ b) *
          condBallExpect μ Ω_B W (fun b ↦ c i₂ b * c j₂ b) -
        (∫ b, Φ_quad i₁ b * Φ_quad j₁ b ∂μ) * (∫ b, Φ_quad i₂ b * Φ_quad j₂ b ∂μ)| ≤
        170 * B_quad ^ 3 * η_c + 68 * B_quad ^ 4 * (η_W + η_tail) := by
    intro i₁ j₁ i₂ j₂
    set C1 := condBallExpect μ Ω_B W (fun b ↦ c i₁ b * c j₁ b)
    set C2 := condBallExpect μ Ω_B W (fun b ↦ c i₂ b * c j₂ b)
    set Q1 := ∫ b, Φ_quad i₁ b * Φ_quad j₁ b ∂μ
    set Q2 := ∫ b, Φ_quad i₂ b * Φ_quad j₂ b ∂μ
    have hid : C1 * C2 - Q1 * Q2 = (C1 - Q1) * C2 + Q1 * (C2 - Q2) := by ring
    rw [hid]
    have htri := abs_add_le ((C1 - Q1) * C2) (Q1 * (C2 - Q2))
    rw [abs_mul, abs_mul] at htri
    have m1 := mul_le_mul (hpair_diff i₁ j₁) (hpair_c_bd i₂ j₂) (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (hpair_q_bd i₁ j₁) (hpair_diff i₂ j₂) (abs_nonneg _) (by positivity)
    linarith [(by ring :
      (10 * B_quad * η_c + 4 * B_quad ^ 2 * (η_W + η_tail)) * (16 * B_quad ^ 2) +
      B_quad ^ 2 * (10 * B_quad * η_c + 4 * B_quad ^ 2 * (η_W + η_tail)) =
      170 * B_quad ^ 3 * η_c + 68 * B_quad ^ 4 * (η_W + η_tail))]
  have h4_int : Integrable (fun b ↦ ∏ i : Fin 4, Φ_quad i b) μ := by
    refine Integrable.mono' (integrable_const (B_quad ^ 4))
      ((((hΦq_meas 0).mul (hΦq_meas 1)).mul ((hΦq_meas 2).mul (hΦq_meas 3))).congr
        (Eventually.of_forall fun b ↦ by simp [Fin.prod_univ_four]; ring))
      (Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_eq_abs, Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
    have m01 := mul_le_mul (hquad_bd 0 b) (hquad_bd 1 b) (abs_nonneg _) hB0
    have m012 := mul_le_mul m01 (hquad_bd 2 b) (abs_nonneg _) (by positivity)
    have m4 := mul_le_mul m012 (hquad_bd 3 b) (abs_nonneg _) (by positivity)
    linarith [(by ring : B_quad * B_quad * B_quad * B_quad = B_quad ^ 4)]
  have h4_diff :
      |condBallExpect μ Ω_B W (fun b ↦ ∏ i : Fin 4, c i b) -
        ∫ b, (∏ i : Fin 4, Φ_quad i b) ∂μ| ≤
        170 * B_quad ^ 3 * η_c + 4 * B_quad ^ 4 * (η_W + η_tail) := by
    have h4_obs : ∀ b ∈ Ω_B, |(∏ i : Fin 4, c i b) - (∏ i : Fin 4, Φ_quad i b)| ≤
        85 * B_quad ^ 3 * η_c := by
      intro b hb
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have hid : c 0 b * c 1 b * c 2 b * c 3 b -
          Φ_quad 0 b * Φ_quad 1 b * Φ_quad 2 b * Φ_quad 3 b =
          (c 0 b - Φ_quad 0 b) * (c 1 b * c 2 b * c 3 b) +
          Φ_quad 0 b * ((c 1 b - Φ_quad 1 b) * (c 2 b * c 3 b)) +
          (Φ_quad 0 b * Φ_quad 1 b) * ((c 2 b - Φ_quad 2 b) * c 3 b) +
          (Φ_quad 0 b * Φ_quad 1 b * Φ_quad 2 b) * (c 3 b - Φ_quad 3 b) := by ring
      rw [hid]
      have b123 : |c 1 b * c 2 b * c 3 b| ≤ 64 * B_quad ^ 3 := by
        rw [abs_mul, abs_mul]
        have m12 := mul_le_mul (hc_bd 1 b hb) (hc_bd 2 b hb) (abs_nonneg _) (by positivity)
        have m3 := mul_le_mul m12 (hc_bd 3 b hb) (abs_nonneg _) (by positivity)
        linarith [(by ring : 4 * B_quad * (4 * B_quad) * (4 * B_quad) = 64 * B_quad ^ 3)]
      have b23 : |c 2 b * c 3 b| ≤ 16 * B_quad ^ 2 := by
        rw [abs_mul]
        have m2 := mul_le_mul (hc_bd 2 b hb) (hc_bd 3 b hb) (abs_nonneg _) (by positivity)
        linarith [(by ring : 4 * B_quad * (4 * B_quad) = 16 * B_quad ^ 2)]
      have q01 : |Φ_quad 0 b * Φ_quad 1 b| ≤ B_quad ^ 2 := by
        rw [abs_mul]
        have m2 := mul_le_mul (hquad_bd 0 b) (hquad_bd 1 b) (abs_nonneg _) hB0
        linarith [(by ring : B_quad * B_quad = B_quad ^ 2)]
      have q012 : |Φ_quad 0 b * Φ_quad 1 b * Φ_quad 2 b| ≤ B_quad ^ 3 := by
        rw [abs_mul]
        have m3 := mul_le_mul q01 (hquad_bd 2 b) (abs_nonneg _) (by positivity)
        linarith [(by ring : B_quad ^ 2 * B_quad = B_quad ^ 3)]
      have t1 : |(c 0 b - Φ_quad 0 b) * (c 1 b * c 2 b * c 3 b)| ≤ 64 * B_quad ^ 3 * η_c := by
        rw [abs_mul]
        have m := mul_le_mul (hc_diff 0 b hb) b123 (abs_nonneg _) hη_c_nn
        linarith [(by ring : η_c * (64 * B_quad ^ 3) = 64 * B_quad ^ 3 * η_c)]
      have t2 : |Φ_quad 0 b * ((c 1 b - Φ_quad 1 b) * (c 2 b * c 3 b))| ≤
          16 * B_quad ^ 3 * η_c := by
        rw [abs_mul, abs_mul]
        have m1 := mul_le_mul (hc_diff 1 b hb) b23 (abs_nonneg _) hη_c_nn
        have m2 := mul_le_mul (hquad_bd 0 b) m1 (by positivity) hB0
        linarith [(by ring : B_quad * (η_c * (16 * B_quad ^ 2)) = 16 * B_quad ^ 3 * η_c)]
      have t3 : |(Φ_quad 0 b * Φ_quad 1 b) * ((c 2 b - Φ_quad 2 b) * c 3 b)| ≤
          4 * B_quad ^ 3 * η_c := by
        rw [abs_mul (Φ_quad 0 b * Φ_quad 1 b) ((c 2 b - Φ_quad 2 b) * c 3 b),
          abs_mul (c 2 b - Φ_quad 2 b) (c 3 b)]
        have m1 := mul_le_mul (hc_diff 2 b hb) (hc_bd 3 b hb) (abs_nonneg _) hη_c_nn
        have m2 := mul_le_mul q01 m1 (by positivity) (by positivity)
        linarith [(by ring : B_quad ^ 2 * (η_c * (4 * B_quad)) = 4 * B_quad ^ 3 * η_c)]
      have t4 : |(Φ_quad 0 b * Φ_quad 1 b * Φ_quad 2 b) * (c 3 b - Φ_quad 3 b)| ≤
          B_quad ^ 3 * η_c := by
        rw [abs_mul]
        have m := mul_le_mul q012 (hc_diff 3 b hb) (abs_nonneg _) (by positivity)
        linarith
      have ha1 := abs_add_le
        ((c 0 b - Φ_quad 0 b) * (c 1 b * c 2 b * c 3 b) +
          Φ_quad 0 b * ((c 1 b - Φ_quad 1 b) * (c 2 b * c 3 b)) +
          (Φ_quad 0 b * Φ_quad 1 b) * ((c 2 b - Φ_quad 2 b) * c 3 b))
        ((Φ_quad 0 b * Φ_quad 1 b * Φ_quad 2 b) * (c 3 b - Φ_quad 3 b))
      have ha2 := abs_add_le
        ((c 0 b - Φ_quad 0 b) * (c 1 b * c 2 b * c 3 b) +
          Φ_quad 0 b * ((c 1 b - Φ_quad 1 b) * (c 2 b * c 3 b)))
        ((Φ_quad 0 b * Φ_quad 1 b) * ((c 2 b - Φ_quad 2 b) * c 3 b))
      have ha3 := abs_add_le
        ((c 0 b - Φ_quad 0 b) * (c 1 b * c 2 b * c 3 b))
        (Φ_quad 0 b * ((c 1 b - Φ_quad 1 b) * (c 2 b * c 3 b)))
      linarith
    have h4_on : ∀ b ∈ Ω_B, |∏ i : Fin 4, c i b| ≤ 256 * B_quad ^ 4 := by
      intro b hb
      rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      have m01 := mul_le_mul (hc_bd 0 b hb) (hc_bd 1 b hb) (abs_nonneg _) (by positivity)
      have m012 := mul_le_mul m01 (hc_bd 2 b hb) (abs_nonneg _) (by positivity)
      have m4 := mul_le_mul m012 (hc_bd 3 b hb) (abs_nonneg _) (by positivity)
      linarith [(by ring : 4 * B_quad * (4 * B_quad) * (4 * B_quad) * (4 * B_quad) =
        256 * B_quad ^ 4)]
    have h4_qbd : ∀ b : α, |∏ i : Fin 4, Φ_quad i b| ≤ B_quad ^ 4 := by
      intro b
      rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      have m01 := mul_le_mul (hquad_bd 0 b) (hquad_bd 1 b) (abs_nonneg _) hB0
      have m012 := mul_le_mul m01 (hquad_bd 2 b) (abs_nonneg _) (by positivity)
      have m4 := mul_le_mul m012 (hquad_bd 3 b) (abs_nonneg _) (by positivity)
      linarith [(by ring : B_quad * B_quad * B_quad * B_quad = B_quad ^ 4)]
    have hc_meas : ∀ i : Fin 4, AEStronglyMeasurable (c i) μ :=
      fun i ↦ (hΦ_meas i).sub aestronglyMeasurable_const
    have h4_cm : AEStronglyMeasurable (fun b ↦ ∏ i : Fin 4, c i b) μ :=
      (((hc_meas 0).mul (hc_meas 1)).mul ((hc_meas 2).mul (hc_meas 3))).congr
        (Eventually.of_forall fun b ↦ by
          dsimp only [Pi.mul_apply]; rw [Fin.prod_univ_four]; ring)
    have hp := (even_cosh_tilt_and_prob_ratio_perturb_le.2 μ hΩ hW_int
      (hind_int h4_cm (by positivity) h4_on) h4_int
      hη_t0 hη_t4 hη_W0 hη_W4 (by positivity : 0 ≤ 85 * B_quad ^ 3 * η_c) (by positivity)
      htail hW_bd h4_obs h4_qbd).2
    dsimp only [condBallExpect]
    linarith
  have hprob_eq : probConnCumulant4 μ Φ_quad =
      (∫ b, (∏ i : Fin 4, Φ_quad i b) ∂μ) -
        (∫ b, Φ_quad 0 b * Φ_quad 1 b ∂μ) * (∫ b, Φ_quad 2 b * Φ_quad 3 b ∂μ) -
        (∫ b, Φ_quad 0 b * Φ_quad 2 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 3 b ∂μ) -
        (∫ b, Φ_quad 0 b * Φ_quad 3 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 2 b ∂μ) := by
    unfold probConnCumulant4
    have hsub0 : ∀ (i : Fin 4) (b : α), Φ_quad i b - ∫ x, Φ_quad i x ∂μ = Φ_quad i b := by
      intro i b; rw [hΦq_zero i, sub_zero]
    simp only [hsub0]
  rw [hprob_eq]
  unfold condBallCumulant4
  dsimp only
  set D4 := condBallExpect μ Ω_B W (fun b ↦ ∏ i : Fin 4, c i b) -
      ∫ b, (∏ i : Fin 4, Φ_quad i b) ∂μ
  set P1 := condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 1 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 2 b * c 3 b) -
      (∫ b, Φ_quad 0 b * Φ_quad 1 b ∂μ) * (∫ b, Φ_quad 2 b * Φ_quad 3 b ∂μ)
  set P2 := condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 2 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 3 b) -
      (∫ b, Φ_quad 0 b * Φ_quad 2 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 3 b ∂μ)
  set P3 := condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 3 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 2 b) -
      (∫ b, Φ_quad 0 b * Φ_quad 3 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 2 b ∂μ)
  have hrew : (condBallExpect μ Ω_B W (fun b ↦ ∏ i : Fin 4, c i b) -
      condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 1 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 2 b * c 3 b) -
      condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 2 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 3 b) -
      condBallExpect μ Ω_B W (fun b ↦ c 0 b * c 3 b) *
        condBallExpect μ Ω_B W (fun b ↦ c 1 b * c 2 b)) -
    ((∫ b, (∏ i : Fin 4, Φ_quad i b) ∂μ) -
      (∫ b, Φ_quad 0 b * Φ_quad 1 b ∂μ) * (∫ b, Φ_quad 2 b * Φ_quad 3 b ∂μ) -
      (∫ b, Φ_quad 0 b * Φ_quad 2 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 3 b ∂μ) -
      (∫ b, Φ_quad 0 b * Φ_quad 3 b ∂μ) * (∫ b, Φ_quad 1 b * Φ_quad 2 b ∂μ)) =
    D4 - P1 - P2 - P3 := by dsimp only [D4, P1, P2, P3]; ring
  rw [hrew]
  have t1 := abs_sub (D4 - P1 - P2) P3
  have t2 := abs_sub (D4 - P1) P2
  have t3 := abs_sub D4 P1
  have hexp_ηc : B_quad ^ 3 * η_c =
      3 * B_quad ^ 3 * η_obs + 4 * B_quad ^ 4 * (η_W + η_tail) := by
    dsimp only [η_c, δ₁]; ring
  have hnn1 : 0 ≤ B_quad ^ 3 * η_obs := by positivity
  have hnn2 : 0 ≤ B_quad ^ 4 * (η_W + η_tail) := by positivity
  linarith [h4_diff, hpair_prod 0 1 2 3, hpair_prod 0 2 1 3, hpair_prod 0 3 1 2, hexp_ηc]

/-! ## Section 2 (SFGP2). Two-loop RG telescoping to octave s0 vs super-logarithmic freeze-out -/

/-- **`SFGP2` (`faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil`).**
    1. Along `faithfulTwoLoopBetaSchedule F_sc β_cross δβ` (`2 * c₁ ≤ β_cross`, `|δβ m| ≤ B_δ`),
       subtracting `(m - s₀)` Caswell-Jones two-loop steps `∑ k ∈ Ico s₀ m, faithfulTwoLoopStep
       F_sc β_cross 0 k` (`s₀ ≤ m`) yields `faithfulTwoLoopBetaSchedule F_sc β_cross 0 s₀ + δβ m`,
       giving a strictly positive `m`-independent effective-coupling fourth-power floor;
    2. Foil W2-1B: subtracting only one-loop steps `((m - s₀ : ℕ) : ℝ) * (c₁ * log 2)` from
       `faithfulTwoLoopBetaSchedule F_sc β_cross 0 m` diverges to `+∞` as `m → ∞`;
    3. Foil W2-1C: on the super-logarithmic divergent schedule `β_super m := (2 : ℝ) ^ m`
       (`Tendsto β_super atTop atTop`), `(c₁ / (β_super m - ∑ k ∈ Ico s₀ m, faithfulTwoLoopStep
       F_sc β_cross 0 k)) ^ 2 → 0` as `m → ∞`. -/
theorem faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {β_cross B_δ : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) (hBδ : 0 ≤ B_δ)
    {δβ : ℕ → ℝ} (hδ_bd : ∀ m : ℕ, |δβ m| ≤ B_δ) (s₀ : ℕ) :
    let c₁ := faithfulOneLoopSlope F_sc
    let Δ₂ := fun m : ℕ ↦ ∑ k ∈ Finset.Ico s₀ m, faithfulTwoLoopStep F_sc β_cross (fun _ ↦ 0) k
    (∀ {m : ℕ}, s₀ ≤ m →
      faithfulTwoLoopBetaSchedule F_sc β_cross δβ m - Δ₂ m =
        faithfulTwoLoopBetaSchedule F_sc β_cross (fun _ ↦ 0) s₀ + δβ m) ∧
    (∃ g4_floor : ℝ, 0 < g4_floor ∧
      ∀ {m : ℕ}, s₀ ≤ m → 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m - Δ₂ m →
        g4_floor ≤ (c₁ / (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m - Δ₂ m)) ^ 2) ∧
    Tendsto (fun m : ℕ ↦
      faithfulTwoLoopBetaSchedule F_sc β_cross (fun _ ↦ 0) m -
        ((m - s₀ : ℕ) : ℝ) * (c₁ * Real.log 2)) atTop atTop ∧
    (Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop ∧
      Tendsto (fun m : ℕ ↦ (c₁ / ((2 : ℝ) ^ m - Δ₂ m)) ^ 2) atTop (𝓝 0)) := by
  dsimp only
  set c₁ := faithfulOneLoopSlope F_sc
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR := F_sc.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β₀ : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_cross (fun _ ↦ 0)
  let Δ₂ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico s₀ m, faithfulTwoLoopStep F_sc β_cross (fun _ ↦ 0) k
  have htel : ∀ {m : ℕ}, s₀ ≤ m → Δ₂ m = β₀ m - β₀ s₀ := by
    intro m hsm
    dsimp only [Δ₂, β₀]
    unfold faithfulTwoLoopStep
    exact Finset.sum_Ico_sub (faithfulTwoLoopBetaSchedule F_sc β_cross (fun _ ↦ 0)) hsm
  have h1 : ∀ {m : ℕ}, s₀ ≤ m →
      faithfulTwoLoopBetaSchedule F_sc β_cross δβ m - Δ₂ m = β₀ s₀ + δβ m := by
    intro m hsm
    rw [htel hsm]
    dsimp only [β₀]
    unfold faithfulTwoLoopBetaSchedule
    ring
  have hβ₀_s₀_pos : 0 < β₀ s₀ := by
    dsimp only [β₀]
    unfold faithfulTwoLoopBetaSchedule
    have hu_ge2 : 2 ≤ β_cross / c₁ + (s₀ : ℝ) * Real.log 2 := by
      have hd : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
      have hs : 0 ≤ (s₀ : ℝ) * Real.log 2 := by positivity
      linarith
    have hlog_pos : 0 < Real.log (β_cross / c₁ + (s₀ : ℝ) * Real.log 2) :=
      Real.log_pos (by linarith)
    have hβ_pos : 0 < β_cross := by linarith
    dsimp only
    linarith [mul_pos (mul_pos hc₁ (by norm_num : (0 : ℝ) < 51 / 121)) hlog_pos,
      (by positivity : (0 : ℝ) ≤ (s₀ : ℝ) * (c₁ * Real.log 2))]
  set β_cap : ℝ := β₀ s₀ + B_δ
  have hcap_pos : 0 < β_cap := by dsimp only [β_cap]; linarith
  refine ⟨fun {m} hsm ↦ h1 hsm, ⟨(c₁ / β_cap) ^ 2, by positivity, ?_⟩, ?_, ?_⟩
  · intro m hsm heff_pos
    rw [h1 hsm] at heff_pos ⊢
    have hle_cap : β₀ s₀ + δβ m ≤ β_cap := by
      dsimp only [β_cap]
      linarith [(abs_le.mp (hδ_bd m)).2]
    have hdiv_ge : c₁ / β_cap ≤ c₁ / (β₀ s₀ + δβ m) :=
      div_le_div_of_nonneg_left hc₁.le heff_pos hle_cap
    exact pow_le_pow_left₀ (by positivity) hdiv_ge 2
  · -- Foil W2-1B: 1-loop-only subtraction leaves c₁ * (51/121) * log(β_cross/c₁ + m*log 2) -> +∞
    have hu_top : Tendsto (fun m : ℕ ↦ β_cross / c₁ + (m : ℝ) * Real.log 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop (β_cross / c₁)
        (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
    have hlog_top : Tendsto
        (fun m : ℕ ↦ β_cross + (s₀ : ℝ) * (c₁ * Real.log 2) +
          c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2))
        atTop atTop :=
      tendsto_atTop_add_const_left atTop (β_cross + (s₀ : ℝ) * (c₁ * Real.log 2))
        (Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hu_top))
    refine hlog_top.congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with m hsm
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    rw [Nat.cast_sub hsm]
    ring
  · -- Foil W2-1C: super-logarithmic β_super m = 2^m freezes (c₁ / (2^m - Δ₂ m))^2 -> 0
    have h2_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    refine ⟨h2_top, ?_⟩
    -- Since Δ₂ m = β₀ m - β₀ s₀ ≤ C_lin * (m + 1) and 2^m ≥ (m log 2)^2 / 2, 2^m - Δ₂ m -> +∞
    have hdiff_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m - Δ₂ m) atTop atTop := by
      -- Bound log(u) ≤ u on u > 0 so Δ₂ m ≤ β₀ m ≤ K₀ + K₁ * m
      set K₁ : ℝ := 2 * c₁ * Real.log 2
      set K₀ : ℝ := β_cross + c₁ * (β_cross / c₁)
      have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
      -- Compare 2^m with (1/2) * m * (m - 1): simpler, Real.pow_div_factorial_le_exp gives
      -- (m * log 2)^2 / 2 ≤ exp(m * log 2) = 2^m!
      have hquad_top : Tendsto
          (fun m : ℕ ↦ ((Real.log 2) ^ 2 / 2 * (m : ℝ) - K₁) * (m : ℝ) - K₀) atTop atTop := by
        have hlin : Tendsto (fun m : ℕ ↦ (Real.log 2) ^ 2 / 2 * (m : ℝ) - K₁) atTop atTop :=
          (tendsto_atTop_add_const_right atTop (-K₁)
            (Tendsto.const_mul_atTop (div_pos (sq_pos_of_pos hlog2) two_pos)
              tendsto_natCast_atTop_atTop)).congr
            fun m ↦ by ring
        have hmul : Tendsto
            (fun m : ℕ ↦ ((Real.log 2) ^ 2 / 2 * (m : ℝ) - K₁) * (m : ℝ)) atTop atTop :=
          hlin.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        exact (tendsto_atTop_add_const_right atTop (-K₀) hmul).congr fun m ↦ by ring
      refine tendsto_atTop_mono' _ ?_ hquad_top
      filter_upwards [eventually_ge_atTop s₀] with m hsm
      have h2m_exp : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [mul_comm (m : ℝ) (Real.log 2), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
      have hexp_ge := Real.pow_div_factorial_le_exp ((m : ℝ) * Real.log 2) (by positivity) 2
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [hfac2, ← h2m_exp] at hexp_ge
      have hu_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by
        have hd : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
        have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
        linarith
      have hlog_le_u : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
          β_cross / c₁ + (m : ℝ) * Real.log 2 :=
        (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hΔ_le : Δ₂ m ≤ K₀ + K₁ * (m : ℝ) := by
        rw [htel hsm]
        have hβ_le : β₀ m ≤ K₀ + K₁ * (m : ℝ) := by
          dsimp only [β₀, K₀, K₁]
          unfold faithfulTwoLoopBetaSchedule
          dsimp only
          have h51 : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
              c₁ * (β_cross / c₁ + (m : ℝ) * Real.log 2) := by
            have h1 : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
                c₁ * (51 / 121 : ℝ) * (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlog_le_u (by positivity)
            nlinarith [hu_pos, hc₁]
          linarith
        linarith [hβ₀_s₀_pos]
      nlinarith [hexp_ge, hΔ_le]
    have hdiv0 : Tendsto (fun m : ℕ ↦ c₁ / ((2 : ℝ) ^ m - Δ₂ m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdiff_top
    simpa only [zero_pow two_ne_zero] using hdiv0.pow 2

/-! ## Section 3 (SFGP3). Small-field Gaussian transfer and schedule-automatic hUrs discharge -/

/-- Three-way `1/32 + 1/32 + 1/16 = 1/8` octave-`s₀` small-field Gaussian decomposition of
    `Z_m^4 * condSiteCumulant4Good4D`:
    1. `C_prop`: octave-`s₀` `6 × 6` 4-cycle lattice-to-continuum Gaussian Wick value within `1/32`
       of `ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m)^4`;
    2. `C_sad`: octave-`s₀` localized axial-gauge `±B`-symmetrized Boltzmann-Haar / BCH small-field
       value within `1/32` of `C_prop`;
    3. `(m - s₀)`-step coarse-to-fine RG transfer onto `Z_m^4 * condSiteCumulant4Good4D` on
       `spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)` within `1/16` of `C_sad`. -/
def SmallFieldGaussianCoarsePlanarSquareTransferHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (s₀ : ℕ) (ε₀ g_floor : ℝ) (g_eff : ℕ → ℝ)
    (C_prop C_sad : ℕ → SpacetimeN 4 → ℝ),
    0 < ε₀ ∧ 0 < g_floor ∧
    ∀ᶠ m : ℕ in atTop,
      let N_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
      let U_ref := ymFreeUrsell4 (simpleLieDim L_sc)
        (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |C_prop m x - ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 32 : ℝ) * U_ref ∧
        |C_sad m x - C_prop m x| ≤ (1 / 32 : ℝ) * U_ref ∧
        |Z_m ^ 4 *
            condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) -
          C_sad m x| ≤ (1 / 16 : ℝ) * U_ref

/-- **`SFGP3` (`spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer`).**
    Combines the `1 / 32` discrete-to-continuum `6 × 6` 4-cycle propagator remainder, the `1 / 32`
    localized axial-gauge `±B` BCH/Haar perturbation remainder, and the `1 / 16` `(m - s₀)` RG
    transfer remainder to discharge `SpanningCutSetCondPlanarSquareBoxHyp` (`1/32 + 1/32 + 1/16 =
    1/8`). -/
theorem spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (htrans : SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K β_sc) :
    SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc := by
  obtain ⟨s₀, ε₀, g_floor, g_eff, C_prop, C_sad, hε₀, hg_floor, hev⟩ := htrans
  refine ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg_floor, ?_⟩
  filter_upwards [hev] with m hm
  dsimp only at hm ⊢
  refine ⟨hm.1, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm.2 x hx
  set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
  set N_m := twoLoopTorusSide M₁ K m
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set E_m := spanningCutSetGoodEvent4D F_sc ε₀ N_m (dyadicConfBase M₁ m)
  set W_x := Z_m ^ 4 * condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) E_m
    (plaqCubeCellField F_sc.wilsonPlaq) (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i))
  set F_x := ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4
  have hid : W_x - F_x = (W_x - C_sad m x) + (C_sad m x - C_prop m x) + (C_prop m x - F_x) := by
    ring
  rw [hid]
  have t1 := abs_add_le ((W_x - C_sad m x) + (C_sad m x - C_prop m x)) (C_prop m x - F_x)
  have t2 := abs_add_le (W_x - C_sad m x) (C_sad m x - C_prop m x)
  linarith

/-- **`SFGP3` (`hUrs_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldGaussianTransfer`).**
    Proves `0 < cAFCubeUrsell4Const d_sc F_sc.c_R (simpleLieDim L_sc)` and wires
    `SmallFieldGaussianCoarsePlanarSquareTransferHyp` directly to the UV-window `hUrs` floor along:
    1. `faithfulTwoLoopBetaSchedule F_sc β_cross δβ` (`2 * faithfulOneLoopSlope F_sc ≤ β_cross`,
       `∀ m, -faithfulOneLoopSlope F_sc ≤ δβ m`);
    2. `twoLoopBetaSchedule G_sc L_sc β_cross δβ` (`2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross`,
       `∀ m, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m`);
    3. `dyadicLastColdSchedule G_sc L_sc M₁` under `UnboundedCold (swapDefect4D G_sc
       L_sc.carrier.wilsonPlaq)` — discharging `Tendsto β_sc atTop atTop` automatically in all
       three cases with zero external schedule-divergence premise. -/
theorem hUrs_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldGaussianTransfer
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) :
    0 < cAFCubeUrsell4Const d_sc F_sc.c_R (simpleLieDim L_sc) ∧
    (∀ {β_cross : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) →
      SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) →
      ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
        0 < δ4 ∧
        ∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖) ∧
    (∀ {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ m) →
      SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K
        (twoLoopBetaSchedule G_sc L_sc β_cross δβ) →
      ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
        0 < δ4 ∧
        ∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              (twoLoopBetaSchedule G_sc L_sc β_cross δβ)
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖) ∧
    (UnboundedCold (swapDefect4D G_sc L_sc.carrier.wilsonPlaq) →
      SmallFieldGaussianCoarsePlanarSquareTransferHyp L_sc F_sc hℓ M₁ K
        (dyadicLastColdSchedule G_sc L_sc M₁) →
      ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
        0 < δ4 ∧
        ∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              (dyadicLastColdSchedule G_sc L_sc M₁)
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖) := by
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hdim_pos : (0 : ℝ) < (simpleLieDim L_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc))
  have hcU_pos : 0 < cAFCubeUrsell4Const d_sc F_sc.c_R (simpleLieDim L_sc) := by
    unfold cAFCubeUrsell4Const
    positivity
  refine ⟨hcU_pos, ?_, ?_, ?_⟩
  · intro β_cross hβc δβ hδ_lo htrans
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) atTop atTop := by
      set c₁ := faithfulOneLoopSlope F_sc
      have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlin_top : Tendsto (fun m : ℕ ↦ (β_cross - c₁) + (m : ℝ) * (c₁ * Real.log 2))
          atTop atTop :=
        tendsto_atTop_add_const_left atTop (β_cross - c₁)
          (Tendsto.atTop_mul_const (mul_pos hc₁ hlog2) tendsto_natCast_atTop_atTop)
      refine tendsto_atTop_mono (fun m ↦ ?_) hlin_top
      unfold faithfulTwoLoopBetaSchedule
      dsimp only
      have hu_ge2 : 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := by
        have hd : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
        have hm0 : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
        linarith
      have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        Real.log_nonneg (by linarith)
      have h2l_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        mul_nonneg (by positivity) hlog_nn
      linarith [hδ_lo m]
    exact hUrs_uvWindow_of_spanningCutSet_condBox L_sc F_sc hℓ M₁ K hβ_top
      (spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer L_sc F_sc hℓ M₁ K _ htrans)
  · intro β_cross hβc δβ hδ_lo htrans
    have hβ_top : Tendsto (twoLoopBetaSchedule G_sc L_sc β_cross δβ) atTop atTop :=
      (twoLoopBetaSchedule_pos_and_tendsto_atTop G_sc L_sc hβc hδ_lo).2.2
    exact hUrs_uvWindow_of_spanningCutSet_condBox L_sc F_sc hℓ M₁ K hβ_top
      (spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer L_sc F_sc hℓ M₁ K _ htrans)
  · intro hU htrans
    have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    have hβ_top : Tendsto (dyadicLastColdSchedule G_sc L_sc M₁) atTop atTop :=
      (unboundedCold_iff_tendsto_dyadicLastColdSchedule G_sc L_sc hM₁).mp hU
    exact hUrs_uvWindow_of_spanningCutSet_condBox L_sc F_sc hℓ M₁ K hβ_top
      (spanningCutSetCondPlanarSquareBox_of_smallFieldGaussianTransfer L_sc F_sc hℓ M₁ K _ htrans)

end

end Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D
