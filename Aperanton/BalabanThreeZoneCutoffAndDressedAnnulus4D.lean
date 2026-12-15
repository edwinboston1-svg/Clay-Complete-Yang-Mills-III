import Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D

set_option linter.style.header false

/-!
# Balaban Three-Zone Small-Field Cutoff, Zero-`hflf` Bootstrap, and Dressed Annulus (`UNB §53`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 53 (`BTZC1`–`BTZC4`), strictly before any code in this file was written.

Section 52 (`CoarseSmallFieldCutoffAndPeierlsMismatch4D`) eliminated pointwise rough-field matching
and decoupled `Λ ≠ ∅` from `stapledBlockKer`, but left two burdens inside
`SmallFieldDomainSingleStepWitness`:
(a) a pure fine dressed-Boltzmann large-field `L¹` bound `hflf_*` at every UV step `0 ≤ k < m`
    (even though range-6 dressed actions with `c_rect < 0` lack unit-stride chessboard RP);
(b) a two-zone cutoff matching `δ_c` directly against `δ_f` via `CSFP3` would amplify `δ_k`
    geometrically across `m` steps.

Carrying Balaban's continuous small-field cutoff `χ_k := coarseSmallFieldCutoff F.wilsonPlaq δ_k`
directly inside the effective RG weight `χ_k * B_k` and splitting the coarse field space into three
zones (`δ_c ≤ δ_mid = 16000 * δ_f` → outer mismatch `≥ 16000 * δ_f`) removes both burdens at once:

1. **`BTZC1`:** Monotonicity of `coarseSmallFieldCutoff` in `δ`, continuity/gauge-invariance/exact
   annulus support of `χ_mid - χ_c`, and the exact zero-`hflf` three-zone self-consistent `L¹`
   bootstrap `threeZone_stapled_l1_bootstrap`.
2. **`BTZC2`:** Zero-free-parameter `-305 * a₀ * δ_f` linear-volume outer-mismatch Peierls `L¹`
   bound `stapled_cutoffWeight_outerMismatch_l1_le` at `δ_mid = 16000 * δ_f` (`Δ_lo = 42 * √δ_f`,
   `r = √δ_f`).
3. **`BTZC3`:** Unconditional `k = 0` bare-Wilson initial cutoff `L¹` bound via 4D chessboard RP
   (`faithful_plaquette_largeField_evenBox` → `bareWilson_initialCutoff_l1_le`).
4. **`BTZC4`:** Cutoff-carrying finite-depth `CutoffBanachPolymerTower`, zero-`hflf` / zero-`hmis`
   `ThreeZoneSmallFieldStepWitness`, bare-Wilson base, downward step + `m`-step iteration,
   single-exit cutoff removal on `M₀`, and weld into `IOBS4` (`10 ≤ M₀ * m_gap`, 6-species
   momentum-summed cold box, `Form B`, and `UnboundedCold`).

`W = 0` on classical finite-product monotonicity, Fubini product-measure integration, and
Markov/chessboard union bounds.

## From which hypotheses

Each statement takes the hypotheses it names.  `BTZC2` and `BTZC3` keep the linear volume
prefactors `24 * |Site4D Nc|` and `6 * |Site4D N|` of the plaquette union bounds.  In `BTZC4`
the small-field-domain `L¹` matching under `χ_mid = 16000 * δ_cut`, the small-field annulus `L¹`
ratio `δ_ann` on `(χ_mid - χ_c) * B_c`, the cutoff removal bound at the single exit scale
`∫ (1 - χ_exit) * B_exit ≤ (1 / 10240) * Z_exit` on `M₀`, and the Poincaré lower bound `γ₀ > 0`
of `dressedCutMidBoltzmann4D` on `[β_floor, β_target]` are hypotheses.  The output
`6 * boxMomentumRenyi2Cube (M₀ * m_gap) K < 1 / 80` is a bound on `boxMomentumRenyi2Cube`; the
cold box of `BTZC4` is derived from `hexit_poinc` and `hexit_cut_rem`.

## Origin

A text of the working directory of 2026-11-26, the seventh of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`BalabanThreeZoneCutoffAndDressedAnnulus4D.lean`.  As found it did not compile (33 errors on the
repaired texts below it, two of them breaks of the syntax).  The repairs of 2026-12-14 are in
proof bodies (the scripts `chain_generic.cjs`, `chain_generic2.cjs`, `chain7_fix1.cjs`,
`chain7_fix2.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`):
integrals of sums with the summands written out, the outputs of the three-zone bootstrap
restated in the local names of the step, the top factor of the base tower in the form of its
hypothesis, the invariant of the induction of `BTZC4g` with the budget of the tower as a number
of its own, and the bounds of the exit removal with their types written out.  Statements: in
`BTZC4e` and in `BTZC4g` the value of a local definition inside a hypothesis ends with a
semicolon (as found the body was read as a part of the value, a break of the syntax); in
`BTZC4g` the family of exit theories is written with an arrow (`ℕ → ...`, the same type); every
other statement is as found.  `BTZC4g` and `BTZC4i` are compiled with a budget of 1600000
heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.SmallFieldPolymerReblockAndFormBWeld4D
open Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D

noncomputable section

/-! ## Section 1 (`BTZC1`): Monotonicity, Annulus Support, and Zero-`hflf` Three-Zone Bootstrap -/

section BTZC1

private lemma wilsonPlaq_conj_btzc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma wilsonDefect_nonneg_btzc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    0 ≤ F.wilsonPlaq 1 - F.wilsonPlaq g := by
  rw [faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g]
  positivity

/-- **`BTZC1a` (`coarseSmallFieldCutoff_mono_delta`):**
    For every `FaithfulGaugeCarrier G d` and `0 < δ₁ ≤ δ₂`,
    `0 ≤ coarseSmallFieldCutoff F.wilsonPlaq δ₁ V ≤`
    `coarseSmallFieldCutoff F.wilsonPlaq δ₂ V ≤ 1`. -/
theorem coarseSmallFieldCutoff_mono_delta
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (V : Link4D Nc → G) :
    0 ≤ coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ₁ V ∧
    coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ₁ V ≤
      coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ₂ V ∧
    coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ₂ V ≤ 1 := by
  have hfac_nn : ∀ (δ : ℝ) (p : Plaquette4D Nc),
      0 ≤ max (0 : ℝ) (min 1 (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ)) :=
    fun _ _ ↦ le_max_left 0 _
  have hfac_le1 : ∀ (δ : ℝ) (p : Plaquette4D Nc),
      max (0 : ℝ) (min 1 (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ)) ≤
        1 :=
    fun _ _ ↦ max_le zero_le_one (min_le_left 1 _)
  have hfac_mono : ∀ p : Plaquette4D Nc,
      max (0 : ℝ) (min 1 (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ₁)) ≤
        max (0 : ℝ) (min 1 (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ₂)) :=
    fun p ↦ by
      have hnn := wilsonDefect_nonneg_btzc F (plaquetteHolonomy4D V p)
      have hdiv : (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ₂ ≤
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) / δ₁ :=
        div_le_div_of_nonneg_left hnn hδ₁ hδ
      exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  unfold coarseSmallFieldCutoff
  refine ⟨Finset.prod_nonneg fun p _ ↦ hfac_nn δ₁ p,
    Finset.prod_le_prod₀ (fun p _ ↦ hfac_nn δ₁ p) (fun p _ ↦ hfac_mono p),
    Finset.prod_le_one₀ (fun p _ ↦ hfac_nn δ₂ p) (fun p _ ↦ hfac_le1 δ₂ p)⟩

/-- **`BTZC1b` (`coarseSmallFieldAnnulus_props`):**
    For `0 < δ_c ≤ δ_mid`, the continuous annulus weight `χ_mid V - χ_c V` is:
    1. Continuous and locally gauge-invariant (`IsGaugeInvariantObs`);
    2. Bounded in `[0, 1]` pointwise;
    3. Identically `0` both inside `{∀ p, ≤ δ_c}` and outside `{∃ p, ≥ 2 * δ_mid}`. -/
theorem coarseSmallFieldAnnulus_props
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {δ_c δ_mid : ℝ} (hδc : 0 < δ_c) (hle : δ_c ≤ δ_mid) :
    let ann : (Link4D Nc → G) → ℝ := fun V ↦
      coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid V -
        coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c V
    Continuous ann ∧
    IsGaugeInvariantObs ann ∧
    (∀ V : Link4D Nc → G, 0 ≤ ann V ∧ ann V ≤ 1) ∧
    (∀ V : Link4D Nc → G,
      (∀ p : Plaquette4D Nc, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p) ≤ δ_c) →
      ann V = 0) ∧
    (∀ V : Link4D Nc → G,
      (∃ p : Plaquette4D Nc, 2 * δ_mid ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) →
      ann V = 0) := by
  intro ann
  have hs := F.continuous_wilsonPlaq
  have hδm : 0 < δ_mid := lt_of_lt_of_le hδc hle
  obtain ⟨hc_c, hgi_c, _, hone_c, hzero_c, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_btzc F) hδc
  obtain ⟨hc_m, hgi_m, _, hone_m, hzero_m, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_btzc F) hδm
  refine ⟨hc_m.sub hc_c, fun g V ↦ by dsimp only [ann]; rw [hgi_m g V, hgi_c g V],
    fun V ↦ ?_, fun V hV ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨h0, hm, h1⟩ := coarseSmallFieldCutoff_mono_delta (Nc := Nc) F hδc hle V
    exact ⟨by dsimp only [ann]; linarith, by dsimp only [ann]; linarith⟩
  · dsimp only [ann]
    rw [hone_c V hV, hone_m V (fun p ↦ (hV p).trans hle), sub_self]
  · rcases hV with ⟨p₀, hp₀⟩
    dsimp only [ann]
    rw [hzero_m V ⟨p₀, hp₀⟩, hzero_c V ⟨p₀, by linarith⟩, sub_self]

/-- **`BTZC1c` (`threeZone_stapled_l1_bootstrap`):**
    Exact zero-`hflf` three-zone self-consistent `L¹` bootstrap:
    for `W V := stepStapledWeight G F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U) V` and
    `0 < δ_c ≤ δ_mid`, defining
      `ΔE V := χ_mid V * (W V - z_cell^|Nc| * B_c V) + (χ_mid V - χ_c V) * (z_cell^|Nc| * B_c V)
        + (1 - χ_mid V) * W V`
    gives:
    1. `Continuous ΔE`;
    2. Exact pointwise identity `W V = χ_c V * (z_cell^|Nc| * B_c V) + ΔE V`;
    3. Whenever `ε_mis < 1`,
       `∫ |ΔE V| dV ≤ ((δ_sf + δ_ann + ε_mis) / (1 - ε_mis)) * (z_cell^|Nc| * ∫ χ_c * B_c)`. -/
theorem threeZone_stapled_l1_bootstrap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {δ_f δ_c δ_mid a₀ z_cell δ_sf δ_ann ε_mis : ℝ}
    (hδ_f : 0 < δ_f) (hδ_c : 0 < δ_c) (hδ_le : δ_c ≤ δ_mid)
    (hz_cell : 0 < z_cell) (hε_nn : 0 ≤ ε_mis) (hε_lt1 : ε_mis < 1)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f) (hBf_nn : ∀ U, 0 ≤ B_f U)
    {B_c : (Link4D Nc → G) → ℝ} (hBc_cont : Continuous B_c) (hBc_nn : ∀ V, 0 ≤ B_c V)
    (hsmall_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_mid := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      let W := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U)
      ∫ V, χ_mid V * |W V - z_cell ^ (Fintype.card (Site4D Nc)) * B_c V| ∂(linkHaar4D G Nc) ≤
        δ_sf * (z_cell ^ (Fintype.card (Site4D Nc)) *
          ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc)))
    (hann_l1 :
      let χ_mid := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      ∫ V, (χ_mid V - χ_c V) * B_c V ∂(linkHaar4D G Nc) ≤
        δ_ann * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc))
    (hmis_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_mid := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let W := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U)
      ∫ V, (1 - χ_mid V) * W V ∂(linkHaar4D G Nc) ≤
        ε_mis * ∫ U, χ_f U * B_f U ∂(linkHaar4D G Nf)) :
    let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
    let χ_mid := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
    let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
    let zV := z_cell ^ (Fintype.card (Site4D Nc))
    let W := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U)
    let ΔE : (Link4D Nc → G) → ℝ := fun V ↦
      χ_mid V * (W V - zV * B_c V) + (χ_mid V - χ_c V) * (zV * B_c V) + (1 - χ_mid V) * W V
    Continuous ΔE ∧
    (∀ V : Link4D Nc → G, W V = χ_c V * (zV * B_c V) + ΔE V) ∧
    (∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      ((δ_sf + δ_ann + ε_mis) / (1 - ε_mis)) * (zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc))) := by
  intro χ_f χ_mid χ_c zV W ΔE
  have hs := F.continuous_wilsonPlaq
  have hδm : 0 < δ_mid := lt_of_lt_of_le hδ_c hδ_le
  obtain ⟨hχf_cont, _, hχf_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_btzc F) hδ_f
  obtain ⟨hχc_cont, _, _, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_btzc F) hδ_c
  obtain ⟨hχm_cont, _, hχm_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_btzc F) hδm
  obtain ⟨hann_cont, _, hann_01, _, _⟩ :=
    coarseSmallFieldAnnulus_props (Nc := Nc) F hδ_c hδ_le
  have hW_cont : Continuous W :=
    continuous_stepStapledWeight G hs a₀ (hχf_cont.mul hBf_cont)
  have hW_nn : ∀ V : Link4D Nc → G, 0 ≤ W V := fun V ↦
    MeasureTheory.integral_nonneg fun U ↦
      mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
        (mul_nonneg (hχf_01 U).1 (hBf_nn U))
  have hΔE_cont : Continuous ΔE :=
    ((hχm_cont.mul (hW_cont.sub (continuous_const.mul hBc_cont))).add
      (hann_cont.mul (continuous_const.mul hBc_cont))).add
      ((continuous_const.sub hχm_cont).mul hW_cont)
  have hpush : ∀ V : Link4D Nc → G, W V = χ_c V * (zV * B_c V) + ΔE V := fun V ↦ by
    dsimp only [ΔE]; ring
  -- Fubini identity: `∫ U, χ_f U * B_f U = ∫ V, W V`.
  have hZf_eq : ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, W V ∂(linkHaar4D G Nc) := by
    have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * (χ_f p.2 * B_f p.2) :=
      ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
        (continuous_snd.prodMk continuous_fst)).mul
        ((hχf_cont.mul hBf_cont).comp continuous_snd)
    have hint_prod : Integrable
        (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * (χ_f p.2 * B_f p.2))
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
      hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [W, stepStapledWeight]
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const,
      CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs a₀ U, one_mul]
  have hBc_int : Integrable (fun V ↦ χ_c V * (zV * B_c V)) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (hχc_cont.mul (continuous_const.mul hBc_cont))
  have hΔE_int : Integrable ΔE (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G hΔE_cont
  have hZf_le : ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf) ≤
      zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc) + ∫ V, |ΔE V| ∂(linkHaar4D G Nc) := by
    rw [hZf_eq]
    simp_rw [hpush]
    rw [MeasureTheory.integral_add hBc_int hΔE_int]
    have hpull : ∫ V, χ_c V * (zV * B_c V) ∂(linkHaar4D G Nc) =
        zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc) := by
      have hrew : (fun V ↦ χ_c V * (zV * B_c V)) = fun V ↦ zV * (χ_c V * B_c V) := by
        funext V; ring
      rw [hrew, MeasureTheory.integral_const_mul]
    have hle := MeasureTheory.integral_mono hΔE_int hΔE_int.abs (fun V ↦ le_abs_self (ΔE V))
    linarith
  let T1 : (Link4D Nc → G) → ℝ := fun V ↦ χ_mid V * |W V - zV * B_c V|
  let T2 : (Link4D Nc → G) → ℝ := fun V ↦ (χ_mid V - χ_c V) * (zV * B_c V)
  let T3 : (Link4D Nc → G) → ℝ := fun V ↦ (1 - χ_mid V) * W V
  have hT1_int : Integrable T1 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    (hχm_cont.mul (hW_cont.sub (continuous_const.mul hBc_cont)).abs)
  have hT2_int : Integrable T2 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    (hann_cont.mul (continuous_const.mul hBc_cont))
  have hT3_int : Integrable T3 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    ((continuous_const.sub hχm_cont).mul hW_cont)
  have hzV_pos : 0 < zV := pow_pos hz_cell _
  have hpt_abs : ∀ V : Link4D Nc → G, |ΔE V| ≤ T1 V + T2 V + T3 V := fun V ↦ by
    have h1 := abs_add_le
      (χ_mid V * (W V - zV * B_c V) + (χ_mid V - χ_c V) * (zV * B_c V)) ((1 - χ_mid V) * W V)
    have h2 := abs_add_le (χ_mid V * (W V - zV * B_c V)) ((χ_mid V - χ_c V) * (zV * B_c V))
    have ha1 : |χ_mid V * (W V - zV * B_c V)| = T1 V := by
      dsimp only [T1]; rw [abs_mul, abs_of_nonneg (hχm_01 V).1]
    have ha2 : |(χ_mid V - χ_c V) * (zV * B_c V)| = T2 V := by
      dsimp only [T2]
      exact abs_of_nonneg (mul_nonneg (hann_01 V).1 (mul_nonneg hzV_pos.le (hBc_nn V)))
    have ha3 : |(1 - χ_mid V) * W V| = T3 V := by
      dsimp only [T3]
      exact abs_of_nonneg (mul_nonneg (by linarith [(hχm_01 V).2]) (hW_nn V))
    linarith
  have hI_le_sum : ∫ V, |ΔE V| ∂(linkHaar4D G Nc) ≤
      (∫ V, T1 V ∂(linkHaar4D G Nc)) + (∫ V, T2 V ∂(linkHaar4D G Nc)) +
        (∫ V, T3 V ∂(linkHaar4D G Nc)) := by
    have hmono := MeasureTheory.integral_mono hΔE_int.abs
      ((hT1_int.add hT2_int).add hT3_int) hpt_abs
    rw [MeasureTheory.integral_add' (hT1_int.add hT2_int) hT3_int,
      MeasureTheory.integral_add' hT1_int hT2_int] at hmono
    exact hmono
  have hT2_le : ∫ V, T2 V ∂(linkHaar4D G Nc) ≤
      δ_ann * (zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc)) := by
    have hrew : (fun V ↦ T2 V) = fun V ↦ zV * ((χ_mid V - χ_c V) * B_c V) := by
      funext V; dsimp only [T2]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hann_l1 hzV_pos.le
    linarith
  set Zc : ℝ := zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc)
  set I : ℝ := ∫ V, |ΔE V| ∂(linkHaar4D G Nc)
  set Zf : ℝ := ∫ U, χ_f U * B_f U ∂(linkHaar4D G Nf)
  have hI_comb : I ≤ (δ_sf + δ_ann) * Zc + ε_mis * Zf := by
    linarith [hI_le_sum, hsmall_l1, hT2_le, hmis_l1]
  have hI_boot : (1 - ε_mis) * I ≤ (δ_sf + δ_ann + ε_mis) * Zc := by
    have hm := mul_le_mul_of_nonneg_left hZf_le hε_nn
    nlinarith
  have hden_pos : 0 < 1 - ε_mis := by linarith
  refine ⟨hΔE_cont, hpush, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

end BTZC1

/-! ## Section 2 (`BTZC2`): Zero-Free-Parameter `-305 * a₀ * δ_f` Outer-Mismatch Peierls Bound -/

section BTZC2

private lemma continuous_rep_btzc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.rep.ρ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ F.rep.ρ_cont i j

private lemma integral_oneLink_mul_stapledBlockKer_btzc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ)
    (U : Link4D Nf → G) (ℓ₀ : Link4D Nc) {φ : G → ℝ} (hφ : Continuous φ) :
    ∫ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V ∂(linkHaar4D G Nc) =
    ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
  classical
  let f : Link4D Nc → G → ℝ := fun ℓ v ↦
    if ℓ = ℓ₀ then φ v * stapledLinkKer G s a₀ U ℓ v else stapledLinkKer G s a₀ U ℓ v
  have hker_cont : ∀ ℓ : Link4D Nc, Continuous (fun v : G ↦ stapledLinkKer G s a₀ U ℓ v) := by
    intro ℓ
    have hact_c : Continuous fun v : G ↦ stapledLinkAct s a₀ U ℓ v := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
    unfold stapledLinkKer
    exact (Real.continuous_exp.comp hact_c).div_const _
  have hf_cont : ∀ ℓ : Link4D Nc, Continuous (f ℓ) := fun ℓ ↦ by
    dsimp only [f]
    by_cases h : ℓ = ℓ₀
    · simp only [ite_eq_left h]; exact hφ.mul (hker_cont ℓ)
    · simp only [ite_eq_right h]; exact hker_cont ℓ
  have hprod_eq : ∀ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V =
        ∏ ℓ : Link4D Nc, f ℓ (V ℓ) := fun V ↦ by
    unfold stapledBlockKer
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ stapledLinkKer G s a₀ U ℓ (V ℓ))
      (Finset.mem_univ ℓ₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ f ℓ (V ℓ)) (Finset.mem_univ ℓ₀)]
    have h0 : f ℓ₀ (V ℓ₀) = φ (V ℓ₀) * stapledLinkKer G s a₀ U ℓ₀ (V ℓ₀) := by
      dsimp only [f]; simp
    have hrest : ∏ ℓ ∈ Finset.univ.erase ℓ₀, f ℓ (V ℓ) =
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, stapledLinkKer G s a₀ U ℓ (V ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      dsimp only [f]; exact ite_eq_right hne
    rw [h0, hrest, mul_assoc]
  simp_rw [hprod_eq]
  unfold linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G) f hf_cont]
  rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ ∫ v : G, f ℓ v ∂(probHaar G))
    (Finset.mem_univ ℓ₀)]
  have h0_int : ∫ v : G, f ℓ₀ v ∂(probHaar G) =
      ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]; simp
  have hrest_one : ∏ ℓ ∈ Finset.univ.erase ℓ₀, ∫ v : G, f ℓ v ∂(probHaar G) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
    have heq : (fun v ↦ f ℓ v) = fun v ↦ stapledLinkKer G s a₀ U ℓ v := by
      funext v; dsimp only [f]; exact ite_eq_right hne
    rw [heq, CovariantStapledBlockGauge4D.integral_stapledLinkKer G hs a₀ U ℓ]
  rw [h0_int, hrest_one, mul_one]

/-- **`BTZC2` (`stapled_cutoffWeight_outerMismatch_l1_le`):**
    Unconditional zero-free-parameter, linear-volume outer-mismatch Peierls `L¹` bound for
    cutoff-carrying weights `χ_f * w` at `δ_mid = 16000 * δ_f` (`Δ_lo = 42 * √δ_f`, `r = √δ_f`,
    exact Peierls exponent `(42 - 12)^2 / 2 - 72 * 2 - 1 = 305`):
    `∫ V, (1 - χ_{16000 δ_f} V) * stepStapledWeight (χ_{δ_f} * w) V ≤
      24 * |Site4D Nc| * (haarBumpMass G F (√δ_f))⁻¹ * exp(-305 * a₀ * δ_f) * ∫ χ_{δ_f} * w`. -/
theorem stapled_cutoffWeight_outerMismatch_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f : ℝ} (ha₀ : 0 ≤ a₀) (hδf : 0 < δ_f)
    {w : (Link4D Nf → G) → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ U, 0 ≤ w U) :
    ∫ V : Link4D Nc → G,
      (1 - coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq (16000 * δ_f) V) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (fun U ↦ coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * w U) V
        ∂(linkHaar4D G Nc) ≤
      24 * (Fintype.card (Site4D Nc) : ℝ) * (haarBumpMass G F (Real.sqrt δ_f))⁻¹ *
        Real.exp (-305 * a₀ * δ_f) *
        ∫ U : Link4D Nf → G,
          coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * w U ∂(linkHaar4D G Nf) := by
  classical
  have hs := F.continuous_wilsonPlaq
  have hδm_pos : 0 < 16000 * δ_f := by positivity
  obtain ⟨hχf_cont, _, hχf_01, _, hχf_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_btzc F) hδf
  obtain ⟨hχm_cont, _, _, _, _, hχm_union, hfac_props⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_btzc F) hδm_pos
  let χ_f : (Link4D Nf → G) → ℝ := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
  let χ_m : (Link4D Nc → G) → ℝ := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq (16000 * δ_f)
  -- Exact arithmetic checks for `δ_feff = 2 * δ_f`, `δ_mid = 16000 * δ_f`, `Δ_lo = 42 * √δ_f`.
  set s := Real.sqrt δ_f
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδf
  have hs_sq : s ^ 2 = δ_f := Real.sq_sqrt hδf.le
  have hrt_f : Real.sqrt (2 * (2 * δ_f)) = 2 * s := by
    have h1 : 2 * (2 * δ_f) = (2 * s) ^ 2 := by nlinarith [hs_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hrt_m_gt : 178 * s < Real.sqrt (2 * (16000 * δ_f)) := by
    have hsq : (178 * s) ^ 2 < 2 * (16000 * δ_f) := by nlinarith [hs_sq, hδf]
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  set Δ_lo : ℝ := 42 * s
  set Δ_hi : ℝ := (Real.sqrt (2 * (16000 * δ_f)) - 4 * Real.sqrt (2 * (2 * δ_f))) / 4
  have hΔ_lo : 6 * Real.sqrt (2 * (2 * δ_f)) ≤ Δ_lo := by rw [hrt_f]; dsimp [Δ_lo]; linarith
  have hΔ_lt : Δ_lo < Δ_hi := by dsimp [Δ_lo, Δ_hi]; rw [hrt_f]; linarith
  have hΔ_gap : 0 < Δ_hi - Δ_lo := sub_pos.mpr hΔ_lt
  have hsep : 28 * Real.sqrt (2 * (2 * δ_f)) ≤ Real.sqrt (2 * (16000 * δ_f)) := by
    rw [hrt_f]; linarith
  have hexp_eq : -a₀ * ((Δ_lo - 6 * Real.sqrt (2 * (2 * δ_f))) ^ 2 / 2 -
      72 * (2 * δ_f) - s ^ 2) = -305 * a₀ * δ_f := by
    rw [hrt_f, hs_sq]; dsimp [Δ_lo]; nlinarith [hs_sq]
  set C_mis : ℝ := (haarBumpMass G F s)⁻¹ * Real.exp (-305 * a₀ * δ_f)
  have hCmis_nn : 0 ≤ C_mis :=
    mul_nonneg (inv_nonneg.mpr (haarBumpMass_pos G F hs_pos).le) (Real.exp_pos _).le
  -- Swap `∫_V ∫_U` via Fubini on the continuous integrand.
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      (1 - χ_m p.1) * (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 *
        (χ_f p.2 * w p.2)) :=
    ((continuous_const.sub hχm_cont).comp continuous_fst).mul
      (((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
        (continuous_snd.prodMk continuous_fst)).mul
        ((hχf_cont.mul hw_cont).comp continuous_snd))
  have hprod_int : Integrable
      (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (1 - χ_m p.1) * (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 *
          (χ_f p.2 * w p.2)))
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs_eq : ∀ V : Link4D Nc → G,
      (1 - χ_m V) * stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (fun U ↦ χ_f U * w U) V =
        ∫ U : Link4D Nf → G,
          (1 - χ_m V) * (stapledBlockKer G F.wilsonPlaq a₀ U V * (χ_f U * w U))
          ∂(linkHaar4D G Nf) := fun V ↦ by
    unfold stepStapledWeight
    rw [← MeasureTheory.integral_const_mul]
  -- Inner bound for each fixed fine configuration `U : Link4D Nf → G`.
  have hinner : ∀ U : Link4D Nf → G,
      ∫ V : Link4D Nc → G,
        (1 - χ_m V) * (stapledBlockKer G F.wilsonPlaq a₀ U V * (χ_f U * w U))
        ∂(linkHaar4D G Nc) ≤
      (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * (χ_f U * w U) := fun U ↦ by
    by_cases hU0 : χ_f U = 0
    · simp only [hU0, zero_mul, mul_zero, MeasureTheory.integral_zero, le_refl]
    · have hU_sm : ∀ p_f : Plaquette4D Nf,
          F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f := by
        intro p_f
        by_contra hgt
        exact hU0 (hχf_zero U ⟨p_f, (lt_of_not_ge hgt).le⟩)
      let ψ : Link4D Nc → G → ℝ := fun ℓ v ↦
        max 0 (min 1 ((frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
          Δ_lo) / (Δ_hi - Δ_lo)))
      have hψ_cont : ∀ ℓ : Link4D Nc, Continuous (ψ ℓ) := fun ℓ ↦
        continuous_const.max (continuous_const.min
          (((continuous_frobNorm.comp
            (((continuous_rep_btzc F).comp (continuous_const.mul continuous_id)).sub
              continuous_const)).sub continuous_const).div_const _))
      have hψ_01 : ∀ ℓ v, 0 ≤ ψ ℓ v ∧ ψ ℓ v ≤ 1 := fun ℓ v ↦
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      have hψ_one : ∀ ℓ v, Δ_hi ≤
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) →
          ψ ℓ v = 1 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : 1 ≤ (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) - Δ_lo) /
            (Δ_hi - Δ_lo) := (one_le_div hΔ_gap).mpr (by linarith)
        rw [min_eq_left hq]; exact max_eq_right zero_le_one
      have hψ_zero : ∀ ℓ v,
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) ≤ Δ_lo →
          ψ ℓ v = 0 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) - Δ_lo) /
            (Δ_hi - Δ_lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_gap.le
        exact max_eq_left ((min_le_right 1 _).trans hq)
      have hplaq_dom : ∀ (V : Link4D Nc → G) (p : Plaquette4D Nc),
          1 - coarsePlaqCutoffFactor F.wilsonPlaq (16000 * δ_f) p V ≤
            ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) +
              ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
              ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) +
              ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) := fun V p ↦ by
        by_cases hp : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p) ≤ 16000 * δ_f
        · rw [(hfac_props V p).2.2 hp]
          have h0 := (hψ_01 (p.1, p.2.1.1) (V (p.1, p.2.1.1))).1
          have h1 := (hψ_01 (shiftSite4D p.1 p.2.1.1, p.2.1.2)
            (V (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1
          have h2 := (hψ_01 (shiftSite4D p.1 p.2.1.2, p.2.1.1)
            (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1
          have h3 := (hψ_01 (p.1, p.2.1.2) (V (p.1, p.2.1.2))).1
          linarith
        · obtain ⟨ℓ, hℓ_mem, hℓ_dist, _⟩ :=
            coarseRough_fineSmooth_exists_link_deficit F hNf ha₀ hsep hU_sm V p
              (lt_of_not_ge hp).le
          have hle1 := (hfac_props V p).2.1
          have h0 := (hψ_01 (p.1, p.2.1.1) (V (p.1, p.2.1.1))).1
          have h1 := (hψ_01 (shiftSite4D p.1 p.2.1.1, p.2.1.2)
            (V (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1
          have h2 := (hψ_01 (shiftSite4D p.1 p.2.1.2, p.2.1.1)
            (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1
          have h3 := (hψ_01 (p.1, p.2.1.2) (V (p.1, p.2.1.2))).1
          rcases hℓ_mem with rfl | rfl | rfl | rfl
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
      have hlink_int_le : ∀ ℓ : Link4D Nc,
          ∫ V : Link4D Nc → G,
            ψ ℓ (V ℓ) * stapledBlockKer G F.wilsonPlaq a₀ U V ∂(linkHaar4D G Nc) ≤ C_mis := by
        intro ℓ
        rw [integral_oneLink_mul_stapledBlockKer_btzc G hs a₀ U ℓ (hψ_cont ℓ)]
        have hker_c : Continuous fun v : G ↦ stapledLinkKer G F.wilsonPlaq a₀ U ℓ v := by
          have hact_c : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
            simp_rw [stapledLinkAct_def]
            exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
              continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
          unfold stapledLinkKer
          exact (Real.continuous_exp.comp hact_c).div_const _
        have hpt_v : ∀ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤ C_mis := fun v ↦ by
          by_cases hv : Δ_lo ≤ frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1)
          · have hker :=
              stapledLinkKer_mismatch_le G F hNf ha₀ (by linarith) hs_pos hΔ_lo hU_sm ℓ hv
            rw [hexp_eq] at hker
            calc ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v
                ≤ 1 * C_mis := mul_le_mul (hψ_01 ℓ v).2 hker
                  (CovariantStapledBlockGauge4D.stapledLinkKer_pos G hs a₀ U ℓ v).le zero_le_one
              _ = C_mis := one_mul C_mis
          · rw [hψ_zero ℓ v (lt_of_not_ge hv).le, zero_mul]
            exact hCmis_nn
        have hmono := MeasureTheory.integral_mono
          (continuous_integrable_probHaar ((hψ_cont ℓ).mul hker_c))
          (integrable_const C_mis) hpt_v
        rw [MeasureTheory.integral_const] at hmono
        simpa using hmono
      have hV_ker_cont : Continuous fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
          (continuous_const.prodMk continuous_id)
      have hfactor_out :
          ∫ V : Link4D Nc → G,
            (1 - χ_m V) * (stapledBlockKer G F.wilsonPlaq a₀ U V * (χ_f U * w U))
            ∂(linkHaar4D G Nc) =
          (χ_f U * w U) *
            ∫ V : Link4D Nc → G, (1 - χ_m V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
      rw [hfactor_out]
      have hint_link : ∀ ℓ : Link4D Nc,
          Integrable (fun V : Link4D Nc → G ↦
            ψ ℓ (V ℓ) * stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) := fun ℓ ↦
        integrable_continuous_linkHaar4D G
          (((hψ_cont ℓ).comp (continuous_apply ℓ)).mul hV_ker_cont)
      have hpt_V : ∀ V : Link4D Nc → G,
          (1 - χ_m V) * stapledBlockKer G F.wilsonPlaq a₀ U V ≤
            ∑ p : Plaquette4D Nc,
              (ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) * stapledBlockKer G F.wilsonPlaq a₀ U V) := by
        intro V
        have hkpos := (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
        calc (1 - χ_m V) * stapledBlockKer G F.wilsonPlaq a₀ U V
            ≤ (∑ p : Plaquette4D Nc,
                (1 - coarsePlaqCutoffFactor F.wilsonPlaq (16000 * δ_f) p V)) *
                stapledBlockKer G F.wilsonPlaq a₀ U V :=
              mul_le_mul_of_nonneg_right (hχm_union V) hkpos
          _ = ∑ p : Plaquette4D Nc,
                (1 - coarsePlaqCutoffFactor F.wilsonPlaq (16000 * δ_f) p V) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V := Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun p _ ↦ by
              have h1 := mul_le_mul_of_nonneg_right (hplaq_dom V p) hkpos; linarith
      have hker_bound :
          ∫ V : Link4D Nc → G, (1 - χ_m V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) ≤
            24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis := by
        have hmono := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G ((continuous_const.sub hχm_cont).mul hV_ker_cont))
          (integrable_finsetSum Finset.univ fun p _ ↦
            (((hint_link _).add (hint_link _)).add (hint_link _)).add (hint_link _))
          hpt_V
        rw [integral_finsetSum Finset.univ fun p _ ↦
          (((hint_link _).add (hint_link _)).add (hint_link _)).add (hint_link _)] at hmono
        have hsum_le :
            ∑ p : Plaquette4D Nc,
              ∫ V : Link4D Nc → G,
                (ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                    stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                    stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) * stapledBlockKer G F.wilsonPlaq a₀ U V)
                ∂(linkHaar4D G Nc) ≤
              ∑ _p : Plaquette4D Nc, (4 * C_mis) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h12 : MeasureTheory.Integrable (fun V : Link4D Nc → G ↦
              ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) :=
            (hint_link (p.1, p.2.1.1)).add (hint_link (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          have h123 : MeasureTheory.Integrable (fun V : Link4D Nc → G ↦
              ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) :=
            h12.add (hint_link (shiftSite4D p.1 p.2.1.2, p.2.1.1))
          rw [MeasureTheory.integral_add h123 (hint_link (p.1, p.2.1.2)),
            MeasureTheory.integral_add h12 (hint_link (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
            MeasureTheory.integral_add (hint_link (p.1, p.2.1.1))
              (hint_link (shiftSite4D p.1 p.2.1.1, p.2.1.2))]
          linarith [hlink_int_le (p.1, p.2.1.1), hlink_int_le (shiftSite4D p.1 p.2.1.1, p.2.1.2),
            hlink_int_le (shiftSite4D p.1 p.2.1.2, p.2.1.1), hlink_int_le (p.1, p.2.1.2)]
        have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) =
            6 * (Fintype.card (Site4D Nc) : ℝ) := by
          rw [card_plaquette4D Nc, card_site4D Nc]; push_cast; ring
        have hconst : ∑ _p : Plaquette4D Nc, (4 * C_mis) =
            24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]; ring
        exact hmono.trans (hsum_le.trans_eq hconst)
      calc (χ_f U * w U) *
            ∫ V : Link4D Nc → G, (1 - χ_m V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc)
          ≤ (χ_f U * w U) * (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) :=
            mul_le_mul_of_nonneg_left hker_bound (mul_nonneg (hχf_01 U).1 (hw_nn U))
        _ = (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * (χ_f U * w U) := mul_comm _ _
  change ∫ V : Link4D Nc → G, (1 - χ_m V) * stepStapledWeight G (Nf := Nf) (Nc := Nc)
    F.wilsonPlaq a₀ (fun U ↦ χ_f U * w U) V ∂(linkHaar4D G Nc) ≤ _
  simp_rw [hlhs_eq]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hint_lhs : Integrable
      (fun U : Link4D Nf → G ↦ ∫ V : Link4D Nc → G,
        (1 - χ_m V) * (stapledBlockKer G F.wilsonPlaq a₀ U V * (χ_f U * w U))
        ∂(linkHaar4D G Nc))
      (linkHaar4D G Nf) := hprod_int.integral_prod_right
  have hint_rhs : Integrable
      (fun U : Link4D Nf → G ↦ (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * (χ_f U * w U))
      (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hχf_cont.mul hw_cont))
  have hfinal := MeasureTheory.integral_mono hint_lhs hint_rhs hinner
  rw [MeasureTheory.integral_const_mul] at hfinal
  refine hfinal.trans_eq ?_
  change (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) *
      ∫ U, χ_f U * w U ∂(linkHaar4D G Nf) =
    24 * (Fintype.card (Site4D Nc) : ℝ) * (haarBumpMass G F s)⁻¹ *
      Real.exp (-305 * a₀ * δ_f) * ∫ U, χ_f U * w U ∂(linkHaar4D G Nf)
  simp only [C_mis]
  ring

end BTZC2

/-! ## Section 3 (`BTZC3`): Unconditional `k = 0` Bare-Wilson Initial Cutoff via 4D Chessboard RP -/

section BTZC3

/-- **`BTZC3` (`bareWilson_initialCutoff_l1_le`):**
    Unconditional `k = 0` bare-Wilson initial small-field cutoff `L¹` bound via 4D chessboard RP
    (`faithful_plaquette_largeField_evenBox`): there exists a carrier-only constant `C_rate > 0`
    such that on every four-even torus `N μ = 2 * n μ`, at every `1 ≤ β_bare` and `0 < δ_0`,
    1. `∫ (1 - χ_{δ_0}) * wilsonBoltzmann4D ≤`
       `6 * |Site4D N| * C_rate * β^(8 dim 𝔤) * exp(-β δ_0) * Z`;
    2. Whenever that factor `ε_0 < 1`,
       `∫ (1 - χ_{δ_0}) * wilsonBoltzmann4D ≤ (ε_0 / (1 - ε_0)) * ∫ χ_{δ_0} * wilsonBoltzmann4D`. -/
theorem bareWilson_initialCutoff_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β δ_0 : ℝ}, 1 ≤ β → 0 < δ_0 →
        let ε_0 : ℝ := 6 * (Fintype.card (Site4D N) : ℝ) * C_rate *
          β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ_0))
        (∫ U : Link4D N → G,
          (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) *
            wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G N) ≤
          ε_0 * wilsonPartition4D G F.wilsonPlaq β N) ∧
        (ε_0 < 1 →
          ∫ U : Link4D N → G,
            (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) *
              wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G N) ≤
            (ε_0 / (1 - ε_0)) *
              ∫ U : Link4D N → G,
                coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U *
                  wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G N)) := by
  obtain ⟨C_rate, hC_pos, hplaq_lf⟩ := faithful_plaquette_largeField_evenBox F
  refine ⟨C_rate, hC_pos, fun {N} _ n hN {β δ_0} hβ hδ0 ↦ ?_⟩
  intro ε_0
  have hs := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  obtain ⟨hχ_cont, _, _, _, _, hχ_union, hfac_props⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := N) hs (wilsonPlaq_conj_btzc F) hδ0
  let wB : (Link4D N → G) → ℝ := wilsonBoltzmann4D F.wilsonPlaq β
  have hwB_cont : Continuous wB := continuous_wilsonBoltzmann4D G hs β
  have hwB_int : Integrable wB (linkHaar4D G N) := integrable_continuous_linkHaar4D G hwB_cont
  have hwB_nn : ∀ U, 0 ≤ wB U := fun U ↦ (Real.exp_pos _).le
  let E_p : Plaquette4D N → Set (Link4D N → G) :=
    fun p ↦ {U | δ_0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hEp_meas : ∀ p : Plaquette4D N, MeasurableSet (E_p p) := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hpt : ∀ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U ≤
        ∑ p : Plaquette4D N, (E_p p).indicator wB U := fun U ↦ by
    calc (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
        ≤ (∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_0 p U)) * wB U :=
          mul_le_mul_of_nonneg_right (hχ_union U) (hwB_nn U)
      _ = ∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_0 p U) * wB U :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ p : Plaquette4D N, (E_p p).indicator wB U := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hU : U ∈ E_p p
          · rw [Set.indicator_of_mem hU]
            exact (mul_le_mul_of_nonneg_right (hfac_props U p).2.1 (hwB_nn U)).trans_eq (one_mul _)
          · rw [Set.indicator_of_notMem hU]
            have hle : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ δ_0 := by
              rw [hs1]
              change ¬ δ_0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) at hU
              linarith
            rw [(hfac_props U p).2.2 hle, zero_mul]
  have hZ_pos : 0 < wilsonPartition4D G F.wilsonPlaq β N :=
    wilsonPartition4D_pos G hs β N
  have hbound : ∫ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U ∂(linkHaar4D G N) ≤
      ε_0 * wilsonPartition4D G F.wilsonPlaq β N := by
    have hmono := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hwB_cont))
      (integrable_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)) hpt
    rw [integral_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)] at hmono
    have hp_le : ∀ p : Plaquette4D N,
        ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G N) ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ_0)) *
            wilsonPartition4D G F.wilsonPlaq β N := fun p ↦ by
      have hprob := hplaq_lf n hN hβ p δ_0
      unfold wilsonProb4D at hprob
      exact (div_le_iff₀ hZ_pos).mp hprob
    have hsum_le : ∑ p : Plaquette4D N, ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G N) ≤
        ∑ _p : Plaquette4D N, (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * δ_0)) * wilsonPartition4D G F.wilsonPlaq β N) :=
      Finset.sum_le_sum fun p _ ↦ hp_le p
    have hcard_p : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
      rw [card_plaquette4D N, card_site4D N]; push_cast; ring
    have hconst : ∑ _p : Plaquette4D N, (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * δ_0)) * wilsonPartition4D G F.wilsonPlaq β N) =
        ε_0 * wilsonPartition4D G F.wilsonPlaq β N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]; dsimp only [ε_0]; ring
    exact hmono.trans (hsum_le.trans_eq hconst)
  refine ⟨hbound, fun hε1 ↦ ?_⟩
  have hsplit : wilsonPartition4D G F.wilsonPlaq β N =
      (∫ U, coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U ∂(linkHaar4D G N)) +
        ∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
          ∂(linkHaar4D G N) := by
    have hi1 : Integrable (fun U ↦ coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U)
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hχ_cont.mul hwB_cont)
    have hi2 : Integrable
        (fun U ↦ (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U)
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hwB_cont)
    rw [← MeasureTheory.integral_add hi1 hi2]
    unfold wilsonPartition4D
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [wB]; ring
  have hden_pos : 0 < 1 - ε_0 := by linarith
  have hb2 : (∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
        ∂(linkHaar4D G N)) ≤
      ε_0 * ((∫ U, coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U
          ∂(linkHaar4D G N)) +
        ∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
          ∂(linkHaar4D G N)) := by
    rw [← hsplit]; exact hbound
  change (∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
      ∂(linkHaar4D G N)) ≤
    ε_0 / (1 - ε_0) * ∫ U, coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U
      ∂(linkHaar4D G N)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith [hb2]

end BTZC3

/-! ## Section 4 (`BTZC4`): Cutoff-Carrying Tower, Zero-`hflf` Step, Exit Removal, & `Form B` -/

section BTZC4

local instance instNeZeroBoxHalf_btzc4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_btzc4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma card_boxHalf_and_Full_eq_btzc (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 ∧
    (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
  have hh : (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_pi, Fin.prod_univ_four, ZMod.card (boxHalf4D L 0),
      ZMod.card (boxHalf4D L 1), ZMod.card (boxHalf4D L 2), ZMod.card (boxHalf4D L 3)]
    dsimp [boxHalf4D]; push_cast; ring
  have hf : (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hh]; ring
  exact ⟨hh, hf⟩

private lemma blockTheory_blockAlong_eq_append_btzc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ) :
    ∀ (as : List ℝ) (W : GradedBridgeReduction4D.SideTheory G),
      GradedBridgeReduction4D.blockTheory G hs a₀
        (GradedBridgeReduction4D.blockAlong G hs as W) =
      GradedBridgeReduction4D.blockAlong G hs (as ++ [a₀]) W
  | [], _ => rfl
  | a :: rest, W =>
      blockTheory_blockAlong_eq_append_btzc hs a₀ rest
        (GradedBridgeReduction4D.blockTheory G hs a W)

/-- **`BTZC4a` (`CutoffBanachPolymerExitTheory`):**
    DAG-pure cutoff-carrying Banach polymer exit theory: the exact bare-Wilson pushforward
    `(sideTheory L).half` decomposes as `z_half * (coarseSmallFieldCutoff F.wilsonPlaq δ_cut *
    dressedBoltzmann4D ...) + E_lf_h`, keeping Balaban's small-field cutoff inside the effective
    weight throughout the UV descent. -/
structure CutoffBanachPolymerExitTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d) (B_Φ B_poly : ℝ) (L : ℕ) [NeZero L] where
  sideTheory : GradedBridgeReduction4D.SideTheory G
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx 6 → G) → ℝ
  hΦ_cont : Continuous Φ_loc
  hΦ_gi : IsPatchGaugeInvariant Φ_loc
  β_bare : ℝ
  hβ_bare : 0 ≤ β_bare
  sharpnesses : List ℝ
  hsharp_pos : ∀ a ∈ sharpnesses, 0 < a
  hpush : sideTheory = GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
    (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
  z_half : ℝ
  hz_half_pos : 0 < z_half
  δ_cut : ℝ
  hδ_cut_pos : 0 < δ_cut
  W_poly_h : Finset (Site4D (boxHalf4D L)) → (Link4D (boxHalf4D L) → G) → ℝ
  K_poly_h : Finset (Site4D (boxHalf4D L)) → ℝ
  W_poly_f : Finset (Site4D (boxFull4D L)) → (Link4D (boxFull4D L) → G) → ℝ
  K_poly_f : Finset (Site4D (boxFull4D L)) → ℝ
  R_true_h : (Link4D (boxHalf4D L) → G) → ℝ
  R_true_f : (Link4D (boxFull4D L) → G) → ℝ
  E_lf_h : (Link4D (boxHalf4D L) → G) → ℝ
  E_lf_f : (Link4D (boxFull4D L) → G) → ℝ
  hWp_h_cont : ∀ Γ : Finset (Site4D (boxHalf4D L)), Continuous (W_poly_h Γ)
  hWp_f_cont : ∀ Γ : Finset (Site4D (boxFull4D L)), Continuous (W_poly_f Γ)
  hRt_h_cont : Continuous R_true_h
  hRt_f_cont : Continuous R_true_f
  hE_h_cont : Continuous E_lf_h
  hE_f_cont : Continuous E_lf_f
  hdensity_half : ∀ U : Link4D (boxHalf4D L) → G,
    (sideTheory L).half U =
      z_half * (coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_cut U *
        dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
          (fun U' ↦ localPatchAction4D Φ_loc U' +
            ((∑ Γ, W_poly_h Γ U') + R_true_h U')) U) + E_lf_h U
  hdensity_full : ∀ V : Link4D (boxFull4D L) → G,
    (sideTheory L).full V =
      z_half ^ 2 * (coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_cut V *
        dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' +
            ((∑ Γ, W_poly_f Γ V') + R_true_f V')) V) + E_lf_f V

/-- **`BTZC4b` (`InCutoffBanachPolymerTube`):**
    DAG-pure intensive-norm graded tube for `CutoffBanachPolymerExitTheory`, bounding `E_lf` in
    `linkHaar4D` `L¹` directly against `z_half * ∫ χ_{δ_cut} * B_dressed`. -/
structure InCutoffBanachPolymerTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 : ℝ) {L : ℕ} [NeZero L]
    (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly L) : Prop where
  hBΦ_nn : 0 ≤ B_Φ
  hBp_nn : 0 ≤ B_poly
  hηw_nn : 0 ≤ η_wrap
  hηl1_nn : 0 ≤ η_l1
  hβ_lo : β_lo ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_hi
  hrect_bd : |T.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx 6 → G, |T.Φ_loc p| ≤ B_Φ
  hWK_h : ∀ (Γ : Finset (Site4D (boxHalf4D L))) (U : Link4D (boxHalf4D L) → G),
    |T.W_poly_h Γ U| ≤ |T.K_poly_h Γ|
  hWK_f : ∀ (Γ : Finset (Site4D (boxFull4D L))) (V : Link4D (boxFull4D L) → G),
    |T.W_poly_f Γ V| ≤ |T.K_poly_f Γ|
  hKp_h_norm : sitePolymerNorm kappaBanachUV (boxHalf4D L) T.K_poly_h ≤ B_poly
  hKp_f_norm : sitePolymerNorm kappaBanachUV (boxFull4D L) T.K_poly_f ≤ B_poly
  hRt_h_bd : ∀ U : Link4D (boxHalf4D L) → G, |T.R_true_h U| ≤ η_wrap
  hRt_f_bd : ∀ V : Link4D (boxFull4D L) → G, |T.R_true_f V| ≤ 2 * η_wrap
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
    η_l1 * (T.z_half * ∫ U,
      coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq T.δ_cut U *
        dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
          (fun U' ↦ localPatchAction4D T.Φ_loc U' +
            ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U')) U
      ∂(linkHaar4D G (boxHalf4D L)))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
    (2 * η_l1) * (T.z_half ^ 2 * ∫ V,
      coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq T.δ_cut V *
        dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
          (fun V' ↦ localPatchAction4D T.Φ_loc V' +
            ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V')) V
      ∂(linkHaar4D G (boxFull4D L)))

/-- **`BTZC4c` (`CutoffBanachPolymerTower`):**
    Finite-depth (`Fin (K + 1)`) cutoff-carrying graded Banach polymer tower at dyadic sides
    `2 ^ j.val * M₀`. -/
structure CutoffBanachPolymerTower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀] (K : ℕ) where
  β_bare : ℝ
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx 6 → G) → ℝ
  δ_cut : ℝ
  hδ_cut_pos : 0 < δ_cut
  sharpnesses : List ℝ
  level : ∀ j : Fin (K + 1), CutoffBanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j.val * M₀)
  hbare_eq : ∀ j : Fin (K + 1), (level j).β_bare = β_bare
  hsharp_eq : ∀ j : Fin (K + 1), (level j).sharpnesses = sharpnesses
  heff_eq : ∀ j : Fin (K + 1), (level j).β_eff = β_eff
  hrect_eq : ∀ j : Fin (K + 1), (level j).c_rect = c_rect
  hΦ_eq : ∀ j : Fin (K + 1), (level j).Φ_loc = Φ_loc
  hδ_eq : ∀ j : Fin (K + 1), (level j).δ_cut = δ_cut
  htube : ∀ j : Fin (K + 1),
    InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 (level j)

/-- **`BTZC4d` (`ThreeZoneSmallFieldStepWitness`):**
    DAG-pure single-step witness for Balaban's three-zone descent (`K + 1 → K`) with **ZERO
    `hflf_*`** and **ZERO `hmis_*`**:
    - `BTZC2` unconditionally discharges outer mismatch above `16000 * W.δ_cut` with explicit
      Peierls exponent `-305 * a₀ * W.δ_cut`;
    - `δ'_cut ≤ 16000 * W.δ_cut` may stay `≤ W.δ_cut` (zero geometric amplification across steps);
    - only the small-field-domain `L¹` matching under `χ_mid = 16000 * W.δ_cut` and the small-field
      annulus ratio `δ_ann` on `(χ_mid - χ'_cut) * B_c` remain. -/
structure ThreeZoneSmallFieldStepWitness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀] (K : ℕ)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 κ B_banach : ℝ)
    (ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp : ℝ)
    (W : CutoffBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀ (K + 1)) where
  a₀ : ℝ
  ha₀ : 0 < a₀
  δ'_cut : ℝ
  hδ'_pos : 0 < δ'_cut
  hδ'_le : δ'_cut ≤ 16000 * W.δ_cut
  z_cell : ℝ
  hz_cell : 0 < z_cell
  β'_eff : ℝ
  c'_rect : ℝ
  hβ_drift :
    |β'_eff - (W.β_eff - faithfulOneLoopShift2 F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / W.β_eff)| ≤
      C_rem / W.β_eff ^ 2
  hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff
  Φ_reblock : (PatchLinkIdx 6 → G) → ℝ
  hreb_cont : Continuous Φ_reblock
  hreb_gi : IsPatchGaugeInvariant Φ_reblock
  hreb_bd : ∀ p : PatchLinkIdx 6 → G, |Φ_reblock p| ≤ ρ_p * B_Φ
  w_cube : Finset (FineCubeSite4D 6) → (PatchLinkIdx 6 → G) → ℝ
  k_cube : Finset (FineCubeSite4D 6) → ℝ
  hw_cont : ∀ γ₀ : Finset (FineCubeSite4D 6), Continuous (w_cube γ₀)
  hw_gi : ∀ γ₀ : Finset (FineCubeSite4D 6), IsPatchGaugeInvariant (w_cube γ₀)
  hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D 6)) (p : PatchLinkIdx 6 → G),
    |w_cube γ₀ p| ≤ |k_cube γ₀|
  hk_new : (∑ γ₀ : Finset (FineCubeSite4D 6), |k_cube γ₀|) ≤
    C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2
  hNf_h : ∀ (j : Fin (K + 1)) (μ : Fin 4),
    boxHalf4D (2 ^ (j.val + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j.val * M₀) μ
  hNf_f : ∀ (j : Fin (K + 1)) (μ : Fin 4),
    boxFull4D (2 ^ (j.val + 1) * M₀) μ = 2 * boxFull4D (2 ^ j.val * M₀) μ
  W_tot_h : ∀ j : Fin (K + 1), Finset (Site4D (boxHalf4D (2 ^ (j.val + 1) * M₀))) →
    (Link4D (boxHalf4D (2 ^ j.val * M₀)) → G) → ℝ
  K_tot_h : ∀ j : Fin (K + 1), Finset (Site4D (boxHalf4D (2 ^ (j.val + 1) * M₀))) → ℝ
  W_tot_f : ∀ j : Fin (K + 1), Finset (Site4D (boxFull4D (2 ^ (j.val + 1) * M₀))) →
    (Link4D (boxFull4D (2 ^ j.val * M₀)) → G) → ℝ
  K_tot_f : ∀ j : Fin (K + 1), Finset (Site4D (boxFull4D (2 ^ (j.val + 1) * M₀))) → ℝ
  hWt_h_cont : ∀ (j : Fin (K + 1)) γ, Continuous (W_tot_h j γ)
  hWt_f_cont : ∀ (j : Fin (K + 1)) γ, Continuous (W_tot_f j γ)
  hWKt_h : ∀ (j : Fin (K + 1)) γ U, |W_tot_h j γ U| ≤ |K_tot_h j γ|
  hWKt_f : ∀ (j : Fin (K + 1)) γ V, |W_tot_f j γ V| ≤ |K_tot_f j γ|
  hKt_h_norm : ∀ j : Fin (K + 1),
    sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀)) (K_tot_h j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  hKt_f_norm : ∀ j : Fin (K + 1),
    sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀)) (K_tot_f j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  R'_true_h : ∀ j : Fin (K + 1), (Link4D (boxHalf4D (2 ^ j.val * M₀)) → G) → ℝ
  R'_true_f : ∀ j : Fin (K + 1), (Link4D (boxFull4D (2 ^ j.val * M₀)) → G) → ℝ
  hRt'_h_cont : ∀ j : Fin (K + 1), Continuous (R'_true_h j)
  hRt'_f_cont : ∀ j : Fin (K + 1), Continuous (R'_true_f j)
  hRt'_h_ct : ∀ (j : Fin (K + 1)) (U : Link4D (boxHalf4D (2 ^ j.val * M₀)) → G),
    |R'_true_h j U| ≤
      (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ))
  hRt'_f_ct : ∀ (j : Fin (K + 1)) (V : Link4D (boxFull4D (2 ^ j.val * M₀)) → G),
    |R'_true_f j V| ≤
      (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ))
  δ_sf : ℝ
  δ_ann : ℝ
  hδsf_nn : 0 ≤ δ_sf
  hδann_nn : 0 ≤ δ_ann
  hsmall_h_l1 : ∀ j : Fin (K + 1),
    let Tf := W.level j.succ
    let B_fh := dressedBoltzmann4D F.wilsonPlaq Tf.β_eff Tf.c_rect
      (fun Uf' ↦ localPatchAction4D Tf.Φ_loc Uf' +
        ((∑ Γ, Tf.W_poly_h Γ Uf') + Tf.R_true_h Uf'))
    let B_ch := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun U' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
          R'_true_h j U'))
    let χ_f := coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ (j.val + 1) * M₀))
      F.wilsonPlaq W.δ_cut
    let χ_m := coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀))
      F.wilsonPlaq (16000 * W.δ_cut)
    let χ_c := coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀)) F.wilsonPlaq δ'_cut
    let W_st := stepStapledWeight G (Nf := boxHalf4D (2 ^ (j.val + 1) * M₀))
      (Nc := boxHalf4D (2 ^ j.val * M₀)) F.wilsonPlaq a₀ (fun Uf ↦ χ_f Uf * B_fh Uf)
    ∫ U, χ_m U * |W_st U - z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀)))) * B_ch U|
        ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))) ≤
      δ_sf * (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀)))) *
        ∫ U, χ_c U * B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))))
  hsmall_f_l1 : ∀ j : Fin (K + 1),
    let Tf := W.level j.succ
    let B_ff := dressedBoltzmann4D F.wilsonPlaq Tf.β_eff Tf.c_rect
      (fun Vf' ↦ localPatchAction4D Tf.Φ_loc Vf' +
        ((∑ Γ, Tf.W_poly_f Γ Vf') + Tf.R_true_f Vf'))
    let B_cf := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun V' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
          R'_true_f j V'))
    let χ_f := coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ (j.val + 1) * M₀))
      F.wilsonPlaq W.δ_cut
    let χ_m := coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀))
      F.wilsonPlaq (16000 * W.δ_cut)
    let χ_c := coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀)) F.wilsonPlaq δ'_cut
    let W_st := stepStapledWeight G (Nf := boxFull4D (2 ^ (j.val + 1) * M₀))
      (Nc := boxFull4D (2 ^ j.val * M₀)) F.wilsonPlaq a₀ (fun Vf ↦ χ_f Vf * B_ff Vf)
    ∫ V, χ_m V * |W_st V - z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀)))) * B_cf V|
        ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))) ≤
      (2 * δ_sf) * (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀)))) *
        ∫ V, χ_c V * B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))))
  hann_h_l1 : ∀ j : Fin (K + 1),
    let B_ch := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun U' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
          R'_true_h j U'))
    let χ_m := coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀))
      F.wilsonPlaq (16000 * W.δ_cut)
    let χ_c := coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀)) F.wilsonPlaq δ'_cut
    ∫ U, (χ_m U - χ_c U) * B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))) ≤
      δ_ann * ∫ U, χ_c U * B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀)))
  hann_f_l1 : ∀ j : Fin (K + 1),
    let B_cf := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun V' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
          R'_true_f j V'))
    let χ_m := coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀))
      F.wilsonPlaq (16000 * W.δ_cut)
    let χ_c := coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀)) F.wilsonPlaq δ'_cut
    ∫ V, (χ_m V - χ_c V) * B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))) ≤
      (2 * δ_ann) * ∫ V, χ_c V * B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀)))
  hboot_bd : ∀ j : Fin (K + 1),
    let C_mis : ℝ := (haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ * Real.exp (-305 * a₀ * W.δ_cut)
    let ε_h : ℝ := 24 * (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀))) : ℝ) * C_mis
    let ε_f : ℝ := 24 * (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀))) : ℝ) * C_mis
    let δ_step : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
    ε_h < 1 ∧
    ε_f < 1 ∧
    (δ_sf + δ_ann + ε_h) / (1 - ε_h) ≤ δ_step ∧
    (2 * δ_sf + 2 * δ_ann + ε_f) / (1 - ε_f) ≤ 2 * δ_step

/-- **`BTZC4e` (`cutoffBanachTower_bareWilson_base`):**
    Unconditional `k = 0` inhabitation of `CutoffBanachPolymerTower` from bare `wilsonBoltzmann4D`
    for any even `M₀ = 2 * n₀`, discharging `E_lf_0 = (1 - χ_{δ_0}) * wilsonBoltzmann4D` via 4D
    chessboard RP (`BTZC3`, `bareWilson_initialCutoff_l1_le`). -/
theorem cutoffBanachTower_bareWilson_base
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ (M₀ : ℕ) [NeZero M₀], (∃ n₀ : ℕ, M₀ = 2 * n₀) →
      ∀ (K : ℕ) {B_Φ B_poly β_lo β_hi C_rect β_bare δ_0 η_0 : ℝ},
        0 ≤ B_Φ → 0 ≤ B_poly → 0 ≤ C_rect →
        1 ≤ β_bare → β_lo ≤ β_bare → β_bare ≤ β_hi → 0 < δ_0 → 0 ≤ η_0 →
        (let ε_top : ℝ := 6 * (16 * (((2 ^ K * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
            β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0));
          ε_top < 1 ∧ ε_top / (1 - ε_top) ≤ 2 * η_0) →
        ∃ W₀ : CutoffBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect 0 η_0 M₀ K,
          W₀.β_bare = β_bare ∧
          W₀.sharpnesses = [] ∧
          W₀.β_eff = β_bare ∧
          W₀.c_rect = 0 ∧
          W₀.δ_cut = δ_0 := by
  obtain ⟨C_rate, hC_pos, hinit⟩ := bareWilson_initialCutoff_l1_le G F
  refine ⟨C_rate, hC_pos, fun M₀ _ hM_even K {B_Φ B_poly β_lo β_hi C_rect β_bare δ_0 η_0}
      hBΦ hBp hCr hβ1 hβ_lo hβ_hi hδ0 hη0 hε_top ↦ ?_⟩
  rcases hM_even with ⟨n₀, hn₀⟩
  have hs := F.continuous_wilsonPlaq
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hrect0 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      dressedBoltzmann4D F.wilsonPlaq β_bare 0 (fun U' ↦ localPatchAction4D
        (fun _ : PatchLinkIdx 6 → G ↦ (0 : ℝ)) U' + ((∑ _Γ : Finset (Site4D N), (0 : ℝ)) + 0)) U =
        wilsonBoltzmann4D F.wilsonPlaq β_bare U := by
    intro N _ U
    unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
    simp
  let mkLev : ∀ j : Fin (K + 1), CutoffBanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j.val * M₀) :=
    fun j ↦
      let L := 2 ^ j.val * M₀
      { sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β_bare
        β_eff := β_bare
        c_rect := 0
        Φ_loc := fun _ ↦ 0
        hΦ_cont := continuous_const
        hΦ_gi := fun _ _ ↦ rfl
        β_bare := β_bare
        hβ_bare := hβ_nn
        sharpnesses := []
        hsharp_pos := fun _ ha ↦ absurd ha (List.not_mem_nil)
        hpush := rfl
        z_half := 1
        hz_half_pos := zero_lt_one
        δ_cut := δ_0
        hδ_cut_pos := hδ0
        W_poly_h := fun _ _ ↦ 0
        K_poly_h := fun _ ↦ 0
        W_poly_f := fun _ _ ↦ 0
        K_poly_f := fun _ ↦ 0
        R_true_h := fun _ ↦ 0
        R_true_f := fun _ ↦ 0
        E_lf_h := fun U ↦ (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare U
        E_lf_f := fun V ↦ (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare V
        hWp_h_cont := fun _ ↦ continuous_const
        hWp_f_cont := fun _ ↦ continuous_const
        hRt_h_cont := continuous_const
        hRt_f_cont := continuous_const
        hE_h_cont := (continuous_const.sub (coarseSmallFieldCutoff_gaugeInv_and_union_le
          (Nc := boxHalf4D L) hs (wilsonPlaq_conj_btzc F) hδ0).1).mul
          (continuous_wilsonBoltzmann4D G hs β_bare)
        hE_f_cont := (continuous_const.sub (coarseSmallFieldCutoff_gaugeInv_and_union_le
          (Nc := boxFull4D L) hs (wilsonPlaq_conj_btzc F) hδ0).1).mul
          (continuous_wilsonBoltzmann4D G hs β_bare)
        hdensity_half := fun U ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β_bare U = _
          rw [hrect0 (boxHalf4D L) U]; ring
        hdensity_full := fun V ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β_bare V = _
          rw [hrect0 (boxFull4D L) V]; ring }
  have htube_j : ∀ j : Fin (K + 1),
      InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect 0 η_0 (mkLev j) := fun j ↦ by
    let L := 2 ^ j.val * M₀
    have hj_le : j.val ≤ K := Nat.lt_succ_iff.mp j.isLt
    have hL_le : (L : ℝ) ≤ ((2 ^ K * M₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right two_pos hj_le)
    have hL4_le : (L : ℝ) ^ 4 ≤ ((2 ^ K * M₀ : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 4
    have hK0_norm : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        sitePolymerNorm kappaBanachUV N (fun _ ↦ (0 : ℝ)) ≤ B_poly := fun N _ ↦ by
      unfold sitePolymerNorm polymerBanachNorm; simp [hBp]
    have hNh_even : ∃ n : Fin 4 → ℕ, ∀ μ : Fin 4, boxHalf4D L μ = 2 * n μ := by
      refine ⟨fun μ ↦ if μ = 0 then 2 ^ j.val * n₀ else L, fun μ ↦ ?_⟩
      fin_cases μ
      · have hL2 : L = 2 * (2 ^ j.val * n₀) := by dsimp only [L]; rw [hn₀]; ring
        exact hL2
      · simp [boxHalf4D]
      · simp [boxHalf4D]
      · simp [boxHalf4D]
    have hNf_even : ∃ n : Fin 4 → ℕ, ∀ μ : Fin 4, boxFull4D L μ = 2 * n μ := by
      refine ⟨fun _ ↦ L, fun μ ↦ by fin_cases μ <;> simp [boxFull4D]⟩
    rcases hNh_even with ⟨nh, hnh⟩
    rcases hNf_even with ⟨nf, hnf⟩
    have hbh := hinit nh hnh hβ1 hδ0
    have hbf := hinit nf hnf hβ1 hδ0
    set F_fac : ℝ := C_rate * β_bare ^ (8 * Module.finrank ℝ F.lieAlg) *
      Real.exp (-(β_bare * δ_0))
    have hF_nn : 0 ≤ F_fac := by dsimp [F_fac]; positivity
    set ε_top : ℝ := 6 * (16 * (((2 ^ K * M₀ : ℕ) : ℝ) ^ 4)) * F_fac
    set ε_h : ℝ := 6 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * F_fac
    set ε_f : ℝ := 6 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) * F_fac
    have hεf_le_top : ε_f ≤ ε_top := by
      dsimp only [ε_f, ε_top]
      rw [(card_boxHalf_and_Full_eq_btzc L).2]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL4_le (by norm_num : (0 : ℝ) ≤ 6 * 16)) hF_nn
      linarith
    have hεh_half : 2 * ε_h = ε_f := by
      dsimp only [ε_h, ε_f]
      rw [(card_boxHalf_and_Full_eq_btzc L).1, (card_boxHalf_and_Full_eq_btzc L).2]; ring
    have hεh_nn : 0 ≤ ε_h := by dsimp [ε_h]; positivity
    have hε_top' : ε_top < 1 ∧ ε_top / (1 - ε_top) ≤ 2 * η_0 := by
      have hεeq : ε_top = 6 * (16 * (((2 ^ K * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
          β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0)) := by
        dsimp only [ε_top, F_fac]; ring
      rw [hεeq]; exact hε_top
    have hεf_lt1 : ε_f < 1 := lt_of_le_of_lt hεf_le_top hε_top'.1
    have hεh_lt1 : ε_h < 1 := by linarith
    have hrat_f : ε_f / (1 - ε_f) ≤ 2 * η_0 := by
      have hmono : ε_f / (1 - ε_f) ≤ ε_top / (1 - ε_top) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith [hε_top'.1])]
        nlinarith [hεf_le_top]
      exact hmono.trans hε_top'.2
    have hrat_h : ε_h / (1 - ε_h) ≤ η_0 := by
      have h1 : 2 * (ε_h / (1 - ε_h)) ≤ ε_f / (1 - ε_f) := by
        rw [← hεh_half, mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [sq_nonneg ε_h]
      linarith
    have hcut_h_01 := (coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxHalf4D L) hs
      (wilsonPlaq_conj_btzc F) hδ0).2.2.1
    have hcut_f_01 := (coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxFull4D L) hs
      (wilsonPlaq_conj_btzc F) hδ0).2.2.1
    refine
      { hBΦ_nn := hBΦ
        hBp_nn := hBp
        hηw_nn := le_rfl
        hηl1_nn := hη0
        hβ_lo := hβ_lo
        hβ_hi := hβ_hi
        hrect_bd := by simpa [mkLev] using hCr
        hΦ_bd := fun _ ↦ by simpa [mkLev] using hBΦ
        hWK_h := fun _ _ ↦ by simp [mkLev]
        hWK_f := fun _ _ ↦ by simp [mkLev]
        hKp_h_norm := hK0_norm (boxHalf4D L)
        hKp_f_norm := hK0_norm (boxFull4D L)
        hRt_h_bd := fun _ ↦ by simp [mkLev]
        hRt_f_bd := fun _ ↦ by simp [mkLev]
        hElf_h_l1 := ?_
        hElf_f_l1 := ?_ }
    · change ∫ U, |(1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare U| ∂(linkHaar4D G (boxHalf4D L)) ≤
        η_0 * (1 * ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U *
          dressedBoltzmann4D F.wilsonPlaq β_bare 0 (fun U' ↦ localPatchAction4D
            (fun _ : PatchLinkIdx 6 → G ↦ (0 : ℝ)) U' +
              ((∑ _Γ : Finset (Site4D (boxHalf4D L)), (0 : ℝ)) + 0)) U
          ∂(linkHaar4D G (boxHalf4D L)))
      simp_rw [hrect0 (boxHalf4D L)]
      rw [one_mul]
      have habs : ∀ U, |(1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare U| =
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U) *
            wilsonBoltzmann4D F.wilsonPlaq β_bare U := fun U ↦
        abs_of_nonneg (mul_nonneg (by linarith [(hcut_h_01 U).2]) (Real.exp_pos _).le)
      simp_rw [habs]
      have hZ_nn : 0 ≤ ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U *
          wilsonBoltzmann4D F.wilsonPlaq β_bare U ∂(linkHaar4D G (boxHalf4D L)) :=
        MeasureTheory.integral_nonneg fun U ↦ mul_nonneg (hcut_h_01 U).1 (Real.exp_pos _).le
      have hbh2 : ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U) *
            wilsonBoltzmann4D F.wilsonPlaq β_bare U ∂(linkHaar4D G (boxHalf4D L)) ≤
          (ε_h / (1 - ε_h)) * ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq δ_0 U *
            wilsonBoltzmann4D F.wilsonPlaq β_bare U ∂(linkHaar4D G (boxHalf4D L)) := by
        have := hbh.2 (by simpa only [ε_h, F_fac, mul_assoc] using hεh_lt1)
        simpa only [ε_h, F_fac, mul_assoc] using this
      exact hbh2.trans (mul_le_mul_of_nonneg_right hrat_h hZ_nn)
    · change ∫ V, |(1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare V| ∂(linkHaar4D G (boxFull4D L)) ≤
        (2 * η_0) * ((1 : ℝ) ^ 2 * ∫ V,
          coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V *
          dressedBoltzmann4D F.wilsonPlaq β_bare 0 (fun V' ↦ localPatchAction4D
            (fun _ : PatchLinkIdx 6 → G ↦ (0 : ℝ)) V' +
              ((∑ _Γ : Finset (Site4D (boxFull4D L)), (0 : ℝ)) + 0)) V
          ∂(linkHaar4D G (boxFull4D L)))
      simp_rw [hrect0 (boxFull4D L)]
      rw [one_pow, one_mul]
      have habs : ∀ V, |(1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V) *
          wilsonBoltzmann4D F.wilsonPlaq β_bare V| =
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V) *
            wilsonBoltzmann4D F.wilsonPlaq β_bare V := fun V ↦
        abs_of_nonneg (mul_nonneg (by linarith [(hcut_f_01 V).2]) (Real.exp_pos _).le)
      simp_rw [habs]
      have hZ_nn : 0 ≤ ∫ V, coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V *
          wilsonBoltzmann4D F.wilsonPlaq β_bare V ∂(linkHaar4D G (boxFull4D L)) :=
        MeasureTheory.integral_nonneg fun V ↦ mul_nonneg (hcut_f_01 V).1 (Real.exp_pos _).le
      have hbf2 : ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V) *
            wilsonBoltzmann4D F.wilsonPlaq β_bare V ∂(linkHaar4D G (boxFull4D L)) ≤
          (ε_f / (1 - ε_f)) * ∫ V, coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq δ_0 V *
            wilsonBoltzmann4D F.wilsonPlaq β_bare V ∂(linkHaar4D G (boxFull4D L)) := by
        have := hbf.2 (by simpa only [ε_f, F_fac, mul_assoc] using hεf_lt1)
        simpa only [ε_f, F_fac, mul_assoc] using this
      exact hbf2.trans (mul_le_mul_of_nonneg_right hrat_f hZ_nn)
  exact ⟨{ β_bare := β_bare
           β_eff := β_bare
           c_rect := 0
           Φ_loc := fun _ ↦ 0
           δ_cut := δ_0
           hδ_cut_pos := hδ0
           sharpnesses := []
           level := mkLev
           hbare_eq := fun _ ↦ rfl
           hsharp_eq := fun _ ↦ rfl
           heff_eq := fun _ ↦ rfl
           hrect_eq := fun _ ↦ rfl
           hΦ_eq := fun _ ↦ rfl
           hδ_eq := fun _ ↦ rfl
           htube := htube_j }, rfl, rfl, rfl, rfl, rfl⟩

/-- **`BTZC4f` (`cutoffBanachTower_threeZone_step`):**
    Downward contraction step `CutoffBanachPolymerTower ... (K + 1) → K` discharging outer
    mismatch unconditionally via `BTZC2` (`-305 * a₀ * W.δ_cut`), three-zone `L¹` bootstrap via
    `BTZC1c` (zero `hflf`), and `< 1 / 2` polymer Banach contraction via `SPLR3c'`. -/
theorem cutoffBanachTower_threeZone_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀] (K : ℕ)
    {B_Φ B_poly β_lo β_target β_hi C_rect η_wrap η_l1 κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hβt_pos : 0 < β_target) (hCr_nn : 0 ≤ C_rect) (hBΦ_nn : 0 ≤ B_Φ) (hBp_nn : 0 ≤ B_poly)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hA2_nn : 0 ≤ A_2) (hA0_nn : 0 ≤ A_0)
    (W : CutoffBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀ (K + 1))
    (hhot : β_target < W.β_eff)
    (S : ThreeZoneSmallFieldStepWitness G F M₀ K B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1
      κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)
    (hkp_le : C_kp * Real.exp (-c_lf * W.β_eff) ≤ B_poly)
    (hβ'_lo : β_lo ≤ S.β'_eff) (hβ'_hi : S.β'_eff ≤ β_hi)
    (hrect_cap : C_r1 / β_target ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / β_target + C_p2 / β_target ^ 2 ≤ (1 - ρ_p) * B_Φ) :
    let Φ'_loc : (PatchLinkIdx 6 → G) → ℝ :=
      fun p ↦ S.Φ_reblock p + patchFromFineCubeRule 6 S.w_cube p
    let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
    let δ_l1 : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
    ∃ W' : CutoffBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect
        η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) M₀ K,
      W'.β_bare = W.β_bare ∧
      W'.sharpnesses = W.sharpnesses ++ [S.a₀] ∧
      W'.β_eff = S.β'_eff ∧
      W'.c_rect = S.c'_rect ∧
      W'.Φ_loc = Φ'_loc ∧
      W'.δ_cut = S.δ'_cut := by
  intro Φ'_loc η'_w δ_l1
  have hη'w_nn : 0 ≤ η'_w := by dsimp [η'_w]; positivity
  have hδl1_nn : 0 ≤ δ_l1 := by dsimp [δ_l1]; positivity
  obtain ⟨hc_cont, hc_gi, hc_sup⟩ :=
    continuous_and_gaugeInv_patchFromFineCubeRule 6 S.hw_cont S.hw_gi S.hw_bd
  have hrect_in : |W.c_rect| ≤ C_rect := by
    rw [← W.hrect_eq ⟨0, Nat.zero_lt_succ _⟩]; exact (W.htube ⟨0, Nat.zero_lt_succ _⟩).hrect_bd
  obtain ⟨hc'_bd, hpatch_two⟩ :=
    symanzikRect_and_patch_twoChannel_contraction hβt_pos hhot hCr_nn hBΦ_nn
      hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hrect_in S.hrect_step hrect_cap
  have hΦ'_cont : Continuous Φ'_loc := S.hreb_cont.add hc_cont
  have hΦ'_gi : IsPatchGaugeInvariant Φ'_loc := fun g P ↦ by
    dsimp [Φ'_loc]; rw [S.hreb_gi g P, hc_gi g P]
  have hΦ'_bd : ∀ p : PatchLinkIdx 6 → G, |Φ'_loc p| ≤ B_Φ :=
    hpatch_two S.Φ_reblock (patchFromFineCubeRule 6 S.w_cube) S.hreb_bd
      (fun p ↦ (hc_sup p).trans S.hk_new) hpatch_cap
  have hwrap_h_j : ∀ (j : Fin (K + 1)) (U : Link4D (boxHalf4D (2 ^ j.val * M₀)) → G),
      |S.R'_true_h j U| ≤ η'_w := fun j U ↦ by
    have hct := S.hRt'_h_ct j U
    rw [(card_boxHalf_and_Full_eq_btzc (2 ^ j.val * M₀)).1] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j.val
    have heq : 8 * (((2 ^ j.val * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ)) =
        8 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j.val := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  have hwrap_f_j : ∀ (j : Fin (K + 1)) (V : Link4D (boxFull4D (2 ^ j.val * M₀)) → G),
      |S.R'_true_f j V| ≤ 2 * η'_w := fun j V ↦ by
    have hct := S.hRt'_f_ct j V
    rw [(card_boxHalf_and_Full_eq_btzc (2 ^ j.val * M₀)).2] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j.val
    have heq : 16 * (((2 ^ j.val * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ)) =
        16 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j.val := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  have hex_j : ∀ j : Fin (K + 1),
      ∃ T'_j : CutoffBanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j.val * M₀),
        T'_j.β_bare = W.β_bare ∧
        T'_j.sharpnesses = W.sharpnesses ++ [S.a₀] ∧
        T'_j.β_eff = S.β'_eff ∧
        T'_j.c_rect = S.c'_rect ∧
        T'_j.Φ_loc = Φ'_loc ∧
        T'_j.δ_cut = S.δ'_cut ∧
        InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect
          η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T'_j := fun j ↦ by
    let L := 2 ^ j.val * M₀
    let Tf := W.level j.succ
    have hTf_tb := W.htube j.succ
    have hpow_succ : 2 * L = 2 ^ (j.val + 1) * M₀ := by dsimp [L]; ring
    let W'_p_h : Finset (Site4D (boxHalf4D L)) → (Link4D (boxHalf4D L) → G) → ℝ :=
      fun Γ_c U ↦ reblockPolymerActivity (S.hNf_h j) 7 (fun γ ↦ S.W_tot_h j γ U) Γ_c
    let K'_p_h : Finset (Site4D (boxHalf4D L)) → ℝ :=
      reblockPolymerActivity (S.hNf_h j) 7 (fun γ ↦ |S.K_tot_h j γ|)
    let W'_p_f : Finset (Site4D (boxFull4D L)) → (Link4D (boxFull4D L) → G) → ℝ :=
      fun Γ_c V ↦ reblockPolymerActivity (S.hNf_f j) 7 (fun γ ↦ S.W_tot_f j γ V) Γ_c
    let K'_p_f : Finset (Site4D (boxFull4D L)) → ℝ :=
      reblockPolymerActivity (S.hNf_f j) 7 (fun γ ↦ |S.K_tot_f j γ|)
    have hW'p_h_cont : ∀ Γ_c, Continuous (W'_p_h Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_h]; unfold reblockPolymerActivity; split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ S.hWt_h_cont j γ
      · exact continuous_const
    have hW'p_f_cont : ∀ Γ_c, Continuous (W'_p_f Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_f]; unfold reblockPolymerActivity; split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ S.hWt_f_cont j γ
      · exact continuous_const
    have hWK'_h : ∀ Γ_c U, |W'_p_h Γ_c U| ≤ |K'_p_h Γ_c| := fun Γ_c U ↦ by
      dsimp [W'_p_h, K'_p_h]; unfold reblockPolymerActivity; split_ifs
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ S.hWKt_h j γ U).trans (le_abs_self _))
      · simp
    have hWK'_f : ∀ Γ_c V, |W'_p_f Γ_c V| ≤ |K'_p_f Γ_c| := fun Γ_c V ↦ by
      dsimp [W'_p_f, K'_p_f]; unfold reblockPolymerActivity; split_ifs
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ S.hWKt_f j γ V).trans (le_abs_self _))
      · simp
    have hK'p_h_norm : sitePolymerNorm kappaBanachUV (boxHalf4D L) K'_p_h ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (S.hNf_h j) (fun γ ↦ |S.K_tot_h j γ|)).2
      have habs : sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀))
          (fun γ ↦ |S.K_tot_h j γ|) =
          sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀)) (S.K_tot_h j) := by
        unfold sitePolymerNorm polymerBanachNorm; simp only [abs_abs]
      rw [habs] at hc; linarith [S.hKt_h_norm j]
    have hK'p_f_norm : sitePolymerNorm kappaBanachUV (boxFull4D L) K'_p_f ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (S.hNf_f j) (fun γ ↦ |S.K_tot_f j γ|)).2
      have habs : sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀))
          (fun γ ↦ |S.K_tot_f j γ|) =
          sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀)) (S.K_tot_f j) := by
        unfold sitePolymerNorm polymerBanachNorm; simp only [abs_abs]
      rw [habs] at hc; linarith [S.hKt_f_norm j]
    have hstep_L : ∀ {Mf : ℕ} [NeZero Mf] (hMf : Mf = 2 * L)
        (T_f : CutoffBanachPolymerExitTheory G d F B_Φ B_poly Mf)
        (hδ_Tf : T_f.δ_cut = W.δ_cut)
        (hNfh : ∀ μ : Fin 4, boxHalf4D Mf μ = 2 * boxHalf4D L μ)
        (hNff : ∀ μ : Fin 4, boxFull4D Mf μ = 2 * boxFull4D L μ),
        (∫ U, |T_f.E_lf_h U| ∂(linkHaar4D G (boxHalf4D Mf)) ≤
          η_l1 * (T_f.z_half * ∫ U,
            coarseSmallFieldCutoff (Nc := boxHalf4D Mf) F.wilsonPlaq T_f.δ_cut U *
              dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                (fun U' ↦ localPatchAction4D T_f.Φ_loc U' +
                  ((∑ Γ, T_f.W_poly_h Γ U') + T_f.R_true_h U')) U
            ∂(linkHaar4D G (boxHalf4D Mf)))) →
        (∫ V, |T_f.E_lf_f V| ∂(linkHaar4D G (boxFull4D Mf)) ≤
          (2 * η_l1) * (T_f.z_half ^ 2 * ∫ V,
            coarseSmallFieldCutoff (Nc := boxFull4D Mf) F.wilsonPlaq T_f.δ_cut V *
              dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                (fun V' ↦ localPatchAction4D T_f.Φ_loc V' +
                  ((∑ Γ, T_f.W_poly_f Γ V') + T_f.R_true_f V')) V
            ∂(linkHaar4D G (boxFull4D Mf)))) →
        (∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq (16000 * W.δ_cut) U *
            |stepStapledWeight G (Nf := boxHalf4D Mf) (Nc := boxHalf4D L) F.wilsonPlaq S.a₀
                (fun Uf ↦ coarseSmallFieldCutoff (Nc := boxHalf4D Mf) F.wilsonPlaq W.δ_cut Uf *
                  dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                    (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' +
                      ((∑ Γ, T_f.W_poly_h Γ Uf') + T_f.R_true_h Uf')) Uf) U -
              S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
                dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                  (fun U' ↦ localPatchAction4D Φ'_loc U' +
                    ((∑ Γ_c, W'_p_h Γ_c U') + S.R'_true_h j U')) U|
            ∂(linkHaar4D G (boxHalf4D L)) ≤
          S.δ_sf * (S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ'_cut U *
              dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                (fun U' ↦ localPatchAction4D Φ'_loc U' +
                  ((∑ Γ_c, W'_p_h Γ_c U') + S.R'_true_h j U')) U
              ∂(linkHaar4D G (boxHalf4D L)))) →
        (∫ V, coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq (16000 * W.δ_cut) V *
            |stepStapledWeight G (Nf := boxFull4D Mf) (Nc := boxFull4D L) F.wilsonPlaq S.a₀
                (fun Vf ↦ coarseSmallFieldCutoff (Nc := boxFull4D Mf) F.wilsonPlaq W.δ_cut Vf *
                  dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                    (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' +
                      ((∑ Γ, T_f.W_poly_f Γ Vf') + T_f.R_true_f Vf')) Vf) V -
              S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
                dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                  (fun V' ↦ localPatchAction4D Φ'_loc V' +
                    ((∑ Γ_c, W'_p_f Γ_c V') + S.R'_true_f j V')) V|
            ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * S.δ_sf) * (S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            ∫ V, coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ'_cut V *
              dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                (fun V' ↦ localPatchAction4D Φ'_loc V' +
                  ((∑ Γ_c, W'_p_f Γ_c V') + S.R'_true_f j V')) V
              ∂(linkHaar4D G (boxFull4D L)))) →
        ∃ T_c : CutoffBanachPolymerExitTheory G d F B_Φ B_poly L,
          T_c.β_bare = T_f.β_bare ∧
          T_c.sharpnesses = T_f.sharpnesses ++ [S.a₀] ∧
          T_c.β_eff = S.β'_eff ∧
          T_c.c_rect = S.c'_rect ∧
          T_c.Φ_loc = Φ'_loc ∧
          T_c.δ_cut = S.δ'_cut ∧
          InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect
            η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T_c := by
      intro Mf _ hMf T_f hδ_Tf hNfh hNff hEf_h hEf_f hsm_h hsm_f
      subst hMf
      have hs := F.continuous_wilsonPlaq
      let B_fh := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' +
          ((∑ Γ, T_f.W_poly_h Γ Uf') + T_f.R_true_h Uf'))
      let B_ff := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' +
          ((∑ Γ, T_f.W_poly_f Γ Vf') + T_f.R_true_f Vf'))
      let B_ch := dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
        (fun U' ↦ localPatchAction4D Φ'_loc U' + ((∑ Γ_c, W'_p_h Γ_c U') + S.R'_true_h j U'))
      let B_cf := dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
        (fun V' ↦ localPatchAction4D Φ'_loc V' + ((∑ Γ_c, W'_p_f Γ_c V') + S.R'_true_f j V'))
      have hBfh_cont : Continuous B_fh :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add
                ((continuous_finsetSum _ fun Γ _ ↦ T_f.hWp_h_cont Γ).add T_f.hRt_h_cont))))
      have hBff_cont : Continuous B_ff :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add
                ((continuous_finsetSum _ fun Γ _ ↦ T_f.hWp_f_cont Γ).add T_f.hRt_f_cont))))
      have hBch_cont : Continuous B_ch :=
        (continuous_wilsonBoltzmann4D G hs S.β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add
                ((continuous_finsetSum _ fun Γ_c _ ↦ hW'p_h_cont Γ_c).add (S.hRt'_h_cont j)))))
      have hBcf_cont : Continuous B_cf :=
        (continuous_wilsonBoltzmann4D G hs S.β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add
                ((continuous_finsetSum _ fun Γ_c _ ↦ hW'p_f_cont Γ_c).add (S.hRt'_f_cont j)))))
      have hBfh_nn : ∀ U, 0 ≤ B_fh U := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBff_nn : ∀ V, 0 ≤ B_ff V := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBch_nn : ∀ U, 0 ≤ B_ch U := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBcf_nn : ∀ V, 0 ≤ B_cf V := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      -- Discharge outer mismatch unconditionally via `BTZC2` (`-305 * S.a₀ * W.δ_cut`).
      have hmis_h := stapled_cutoffWeight_outerMismatch_l1_le G F hNfh S.ha₀.le W.hδ_cut_pos
        hBfh_cont hBfh_nn
      have hmis_f := stapled_cutoffWeight_outerMismatch_l1_le G F hNff S.ha₀.le W.hδ_cut_pos
        hBff_cont hBff_nn
      obtain ⟨hεh_lt1, hεf_lt1, hεh_bd, hεf_bd⟩ := S.hboot_bd j
      have hCmis_nn : 0 ≤ (haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ *
          Real.exp (-305 * S.a₀ * W.δ_cut) :=
        mul_nonneg (inv_nonneg.mpr (haarBumpMass_pos G F (Real.sqrt_pos.mpr W.hδ_cut_pos)).le)
          (Real.exp_pos _).le
      have hεh_nn : 0 ≤ 24 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) *
          ((haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ * Real.exp (-305 * S.a₀ * W.δ_cut)) := by
        positivity
      have hεf_nn : 0 ≤ 24 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) *
          ((haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ * Real.exp (-305 * S.a₀ * W.δ_cut)) := by
        positivity
      have hmis_h' : ∫ U,
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq (16000 * W.δ_cut) U) *
            stepStapledWeight G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) F.wilsonPlaq S.a₀
              (fun Uf ↦ coarseSmallFieldCutoff (Nc := boxHalf4D (2 * L)) F.wilsonPlaq W.δ_cut Uf *
                B_fh Uf) U ∂(linkHaar4D G (boxHalf4D L)) ≤
          (24 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) *
            ((haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ * Real.exp (-305 * S.a₀ * W.δ_cut))) *
          ∫ Uf, coarseSmallFieldCutoff (Nc := boxHalf4D (2 * L)) F.wilsonPlaq W.δ_cut Uf *
            B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) := by
        simpa only [mul_assoc] using hmis_h
      have hmis_f' : ∫ V,
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq (16000 * W.δ_cut) V) *
            stepStapledWeight G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) F.wilsonPlaq S.a₀
              (fun Vf ↦ coarseSmallFieldCutoff (Nc := boxFull4D (2 * L)) F.wilsonPlaq W.δ_cut Vf *
                B_ff Vf) V ∂(linkHaar4D G (boxFull4D L)) ≤
          (24 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) *
            ((haarBumpMass G F (Real.sqrt W.δ_cut))⁻¹ * Real.exp (-305 * S.a₀ * W.δ_cut))) *
          ∫ Vf, coarseSmallFieldCutoff (Nc := boxFull4D (2 * L)) F.wilsonPlaq W.δ_cut Vf *
            B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) := by
        simpa only [mul_assoc] using hmis_f
      -- Apply `BTZC1c` (`threeZone_stapled_l1_bootstrap`) on half and full boxes!
      obtain ⟨hΔEh_cont, hpush_h, hΔEh_l1_raw⟩ := threeZone_stapled_l1_bootstrap G F
        W.hδ_cut_pos S.hδ'_pos S.hδ'_le S.hz_cell hεh_nn hεh_lt1 hBfh_cont hBfh_nn
        hBch_cont hBch_nn hsm_h (S.hann_h_l1 j) hmis_h'
      obtain ⟨hΔEf_cont, hpush_f, hΔEf_l1_raw⟩ := threeZone_stapled_l1_bootstrap G F
        W.hδ_cut_pos S.hδ'_pos S.hδ'_le S.hz_cell hεf_nn hεf_lt1 hBff_cont hBff_nn
        hBcf_cont hBcf_nn hsm_f (S.hann_f_l1 j) hmis_f'
      let χ_fh := coarseSmallFieldCutoff (Nc := boxHalf4D (2 * L)) F.wilsonPlaq W.δ_cut
      let χ_ff := coarseSmallFieldCutoff (Nc := boxFull4D (2 * L)) F.wilsonPlaq W.δ_cut
      let χ_mh := coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq (16000 * W.δ_cut)
      let χ_mf := coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq (16000 * W.δ_cut)
      let χ_ch := coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ'_cut
      let χ_cf := coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ'_cut
      let W_sh := stepStapledWeight G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
        F.wilsonPlaq S.a₀ (fun Uf ↦ χ_fh Uf * B_fh Uf)
      let W_sf := stepStapledWeight G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
        F.wilsonPlaq S.a₀ (fun Vf ↦ χ_ff Vf * B_ff Vf)
      let zVh := S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L)))
      let zVf := S.z_cell ^ (Fintype.card (Site4D (boxFull4D L)))
      let ΔE_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        χ_mh U * (W_sh U - zVh * B_ch U) + (χ_mh U - χ_ch U) * (zVh * B_ch U) +
          (1 - χ_mh U) * W_sh U
      let ΔE_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        χ_mf V * (W_sf V - zVf * B_cf V) + (χ_mf V - χ_cf V) * (zVf * B_cf V) +
          (1 - χ_mf V) * W_sf V
      have hΔEh_cont : Continuous ΔE_h := hΔEh_cont
      have hΔEf_cont : Continuous ΔE_f := hΔEf_cont
      have hpush_h : ∀ U, W_sh U = χ_ch U * (zVh * B_ch U) + ΔE_h U := hpush_h
      have hpush_f : ∀ V, W_sf V = χ_cf V * (zVf * B_cf V) + ΔE_f V := hpush_f
      have hχfh_cont : Continuous χ_fh := (coarseSmallFieldCutoff_gaugeInv_and_union_le
        (Nc := boxHalf4D (2 * L)) hs (wilsonPlaq_conj_btzc F) W.hδ_cut_pos).1
      have hχff_cont : Continuous χ_ff := (coarseSmallFieldCutoff_gaugeInv_and_union_le
        (Nc := boxFull4D (2 * L)) hs (wilsonPlaq_conj_btzc F) W.hδ_cut_pos).1
      have hχch_cont : Continuous χ_ch := (coarseSmallFieldCutoff_gaugeInv_and_union_le
        (Nc := boxHalf4D L) hs (wilsonPlaq_conj_btzc F) S.hδ'_pos).1
      have hχcf_cont : Continuous χ_cf := (coarseSmallFieldCutoff_gaugeInv_and_union_le
        (Nc := boxFull4D L) hs (wilsonPlaq_conj_btzc F) S.hδ'_pos).1
      have hχch_01 := (coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxHalf4D L) hs
        (wilsonPlaq_conj_btzc F) S.hδ'_pos).2.2.1
      have hχcf_01 := (coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxFull4D L) hs
        (wilsonPlaq_conj_btzc F) S.hδ'_pos).2.2.1
      have hZch_nn : 0 ≤ zVh * ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L)) :=
        mul_nonneg (pow_pos S.hz_cell _).le
          (MeasureTheory.integral_nonneg fun U ↦ mul_nonneg (hχch_01 U).1 (hBch_nn U))
      have hZcf_nn : 0 ≤ zVf * ∫ V, χ_cf V * B_cf V ∂(linkHaar4D G (boxFull4D L)) :=
        mul_nonneg (pow_pos S.hz_cell _).le
          (MeasureTheory.integral_nonneg fun V ↦ mul_nonneg (hχcf_01 V).1 (hBcf_nn V))
      have hΔEh_l1 : ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
          δ_l1 * (zVh * ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L))) :=
        hΔEh_l1_raw.trans (mul_le_mul_of_nonneg_right hεh_bd hZch_nn)
      have hΔEf_l1 : ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * δ_l1) * (zVf * ∫ V, χ_cf V * B_cf V ∂(linkHaar4D G (boxFull4D L))) :=
        hΔEf_l1_raw.trans (mul_le_mul_of_nonneg_right hεf_bd hZcf_nn)
      obtain ⟨hKEh_cont, _, hKEh_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs S.a₀ T_f.hE_h_cont
      obtain ⟨hKEf_cont, _, hKEf_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs S.a₀ T_f.hE_f_cont
      let z_coarse : ℝ := T_f.z_half * zVh
      have hzc_pos : 0 < z_coarse := mul_pos T_f.hz_half_pos (pow_pos S.hz_cell _)
      have hzc_sq : z_coarse ^ 2 = T_f.z_half ^ 2 * zVf :=
        (boxFull4D_site_card_eq_two_mul_boxHalf4D L).2 T_f.z_half S.z_cell
      let E'_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        T_f.z_half * ΔE_h U +
          ∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
              F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))
      let E'_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        T_f.z_half ^ 2 * ΔE_f V +
          ∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf ∂(linkHaar4D G (boxFull4D (2 * L)))
      let T_c : CutoffBanachPolymerExitTheory G d F B_Φ B_poly L :=
        { sideTheory := GradedBridgeReduction4D.blockTheory G hs S.a₀ T_f.sideTheory
          β_eff := S.β'_eff
          c_rect := S.c'_rect
          Φ_loc := Φ'_loc
          hΦ_cont := hΦ'_cont
          hΦ_gi := hΦ'_gi
          β_bare := T_f.β_bare
          hβ_bare := T_f.hβ_bare
          sharpnesses := T_f.sharpnesses ++ [S.a₀]
          hsharp_pos := fun a ha ↦ by
            rcases List.mem_append.mp ha with h1 | h2
            · exact T_f.hsharp_pos a h1
            · rw [List.mem_singleton.mp h2]; exact S.ha₀
          hpush := by rw [T_f.hpush, blockTheory_blockAlong_eq_append_btzc hs S.a₀]
          z_half := z_coarse
          hz_half_pos := hzc_pos
          δ_cut := S.δ'_cut
          hδ_cut_pos := S.hδ'_pos
          W_poly_h := W'_p_h
          K_poly_h := K'_p_h
          W_poly_f := W'_p_f
          K_poly_f := K'_p_f
          R_true_h := S.R'_true_h j
          R_true_f := S.R'_true_f j
          E_lf_h := E'_h
          E_lf_f := E'_f
          hWp_h_cont := hW'p_h_cont
          hWp_f_cont := hW'p_f_cont
          hRt_h_cont := S.hRt'_h_cont j
          hRt_f_cont := S.hRt'_f_cont j
          hE_h_cont := (continuous_const.mul hΔEh_cont).add hKEh_cont
          hE_f_cont := (continuous_const.mul hΔEf_cont).add hKEf_cont
          hdensity_half := fun U ↦ by
            change (∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                F.wilsonPlaq S.a₀ Uf U * (T_f.sideTheory (2 * L)).half Uf
                ∂(linkHaar4D G (boxHalf4D (2 * L)))) = _
            have hpt : ∀ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                F.wilsonPlaq S.a₀ Uf U * (T_f.sideTheory (2 * L)).half Uf =
                T_f.z_half * (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                  F.wilsonPlaq S.a₀ Uf U * (χ_fh Uf * B_fh Uf)) +
                  stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                    F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf := fun Uf ↦ by
              rw [T_f.hdensity_half Uf, hδ_Tf]; dsimp [χ_fh, B_fh]; ring
            simp_rw [hpt]
            have hK_left := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
              (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs S.a₀ U
            have hi1 : MeasureTheory.Integrable (fun Uf ↦ T_f.z_half *
                (stapledBlockKer G F.wilsonPlaq S.a₀ Uf U * (χ_fh Uf * B_fh Uf)))
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G
                (continuous_const.mul (hK_left.mul (hχfh_cont.mul hBfh_cont)))
            have hi2 : MeasureTheory.Integrable
                (fun Uf ↦ stapledBlockKer G F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf)
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_h_cont)
            rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul]
            change T_f.z_half * W_sh U + _ = _
            rw [hpush_h U]; dsimp only [z_coarse, E'_h, χ_ch, B_ch]; ring
          hdensity_full := fun V ↦ by
            change (∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                F.wilsonPlaq S.a₀ Vf V * (T_f.sideTheory (2 * L)).full Vf
                ∂(linkHaar4D G (boxFull4D (2 * L)))) = _
            have hpt : ∀ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                F.wilsonPlaq S.a₀ Vf V * (T_f.sideTheory (2 * L)).full Vf =
                T_f.z_half ^ 2 * (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                  F.wilsonPlaq S.a₀ Vf V * (χ_ff Vf * B_ff Vf)) +
                  stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                    F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf := fun Vf ↦ by
              rw [T_f.hdensity_full Vf, hδ_Tf]; dsimp [χ_ff, B_ff]; ring
            simp_rw [hpt]
            have hK_left := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
              (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs S.a₀ V
            have hi1 : MeasureTheory.Integrable (fun Vf ↦ T_f.z_half ^ 2 *
                (stapledBlockKer G F.wilsonPlaq S.a₀ Vf V * (χ_ff Vf * B_ff Vf)))
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G
                (continuous_const.mul (hK_left.mul (hχff_cont.mul hBff_cont)))
            have hi2 : MeasureTheory.Integrable
                (fun Vf ↦ stapledBlockKer G F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf)
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_f_cont)
            rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul]
            change T_f.z_half ^ 2 * W_sf V + _ = _
            rw [hpush_f V, hzc_sq]; dsimp only [E'_f, χ_cf, B_cf]; ring }
      -- Propagate `L¹` bounds from `η_l1` and `δ_l1` to `η_l1 + δ_l1 + 2 * η_l1 * δ_l1`.
      have hZf_h_le : ∫ Uf, χ_fh Uf * B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) ≤
          (1 + δ_l1) * (zVh * ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L))) := by
        have hj : Continuous fun p :
            (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D (2 * L)) → G) ↦
            stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * (χ_fh p.2 * B_fh p.2) :=
          ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs S.a₀).comp
            (continuous_snd.prodMk continuous_fst)).mul
            ((hχfh_cont.mul hBfh_cont).comp continuous_snd)
        have hswap : ∫ Uf, χ_fh Uf * B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) =
            ∫ U, W_sh U ∂(linkHaar4D G (boxHalf4D L)) := by
          dsimp only [W_sh, stepStapledWeight]
          rw [MeasureTheory.integral_integral_swap
            (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Uf ↦ ?_)
          dsimp only
          rw [MeasureTheory.integral_mul_const,
            CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs S.a₀ Uf, one_mul]
        have hWeq : ∫ U, W_sh U ∂(linkHaar4D G (boxHalf4D L)) =
            ∫ U, (χ_ch U * (zVh * B_ch U) + ΔE_h U) ∂(linkHaar4D G (boxHalf4D L)) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpush_h)
        have hi1 : MeasureTheory.Integrable (fun U ↦ χ_ch U * (zVh * B_ch U))
            (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G (hχch_cont.mul (continuous_const.mul hBch_cont))
        rw [hswap, hWeq,
          MeasureTheory.integral_add hi1 (integrable_continuous_linkHaar4D G hΔEh_cont)]
        have hpull : ∫ U, χ_ch U * (zVh * B_ch U) ∂(linkHaar4D G (boxHalf4D L)) =
            zVh * ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L)) := by
          have hr : (fun U ↦ χ_ch U * (zVh * B_ch U)) = fun U ↦ zVh * (χ_ch U * B_ch U) := by
            funext U; ring
          rw [hr, MeasureTheory.integral_const_mul]
        have hle : ∫ U, ΔE_h U ∂(linkHaar4D G (boxHalf4D L)) ≤
            ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) :=
          MeasureTheory.integral_mono
            (integrable_continuous_linkHaar4D G hΔEh_cont)
            (integrable_continuous_linkHaar4D G hΔEh_cont.abs) (fun U ↦ le_abs_self (ΔE_h U))
        linarith
      have hZf_f_le : ∫ Vf, χ_ff Vf * B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) ≤
          (1 + 2 * δ_l1) * (zVf * ∫ V, χ_cf V * B_cf V ∂(linkHaar4D G (boxFull4D L))) := by
        have hj : Continuous fun p :
            (Link4D (boxFull4D L) → G) × (Link4D (boxFull4D (2 * L)) → G) ↦
            stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * (χ_ff p.2 * B_ff p.2) :=
          ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs S.a₀).comp
            (continuous_snd.prodMk continuous_fst)).mul
            ((hχff_cont.mul hBff_cont).comp continuous_snd)
        have hswap : ∫ Vf, χ_ff Vf * B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) =
            ∫ V, W_sf V ∂(linkHaar4D G (boxFull4D L)) := by
          dsimp only [W_sf, stepStapledWeight]
          rw [MeasureTheory.integral_integral_swap
            (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Vf ↦ ?_)
          dsimp only
          rw [MeasureTheory.integral_mul_const,
            CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs S.a₀ Vf, one_mul]
        have hWeq : ∫ V, W_sf V ∂(linkHaar4D G (boxFull4D L)) =
            ∫ V, (χ_cf V * (zVf * B_cf V) + ΔE_f V) ∂(linkHaar4D G (boxFull4D L)) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpush_f)
        have hi1 : MeasureTheory.Integrable (fun V ↦ χ_cf V * (zVf * B_cf V))
            (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G (hχcf_cont.mul (continuous_const.mul hBcf_cont))
        rw [hswap, hWeq,
          MeasureTheory.integral_add hi1 (integrable_continuous_linkHaar4D G hΔEf_cont)]
        have hpull : ∫ V, χ_cf V * (zVf * B_cf V) ∂(linkHaar4D G (boxFull4D L)) =
            zVf * ∫ V, χ_cf V * B_cf V ∂(linkHaar4D G (boxFull4D L)) := by
          have hr : (fun V ↦ χ_cf V * (zVf * B_cf V)) = fun V ↦ zVf * (χ_cf V * B_cf V) := by
            funext V; ring
          rw [hr, MeasureTheory.integral_const_mul]
        have hle : ∫ V, ΔE_f V ∂(linkHaar4D G (boxFull4D L)) ≤
            ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) :=
          MeasureTheory.integral_mono
            (integrable_continuous_linkHaar4D G hΔEf_cont)
            (integrable_continuous_linkHaar4D G hΔEf_cont.abs) (fun V ↦ le_abs_self (ΔE_f V))
        linarith
      have hTc_l1_h : ∫ U, |T_c.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
          (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) *
            (T_c.z_half * ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L))) := by
        have htri := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G T_c.hE_h_cont.abs)
          ((integrable_continuous_linkHaar4D G (continuous_const.mul hΔEh_cont).abs).add
            (integrable_continuous_linkHaar4D G hKEh_cont.abs))
          (fun U ↦ abs_add_le _ _)
        rw [MeasureTheory.integral_add'
          (integrable_continuous_linkHaar4D G (continuous_const.mul hΔEh_cont).abs)
          (integrable_continuous_linkHaar4D G hKEh_cont.abs)] at htri
        simp only [Pi.mul_apply] at htri
        have h1 : ∫ U, |T_f.z_half * ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) =
            T_f.z_half * ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) := by
          simp_rw [abs_mul, abs_of_pos T_f.hz_half_pos]; exact MeasureTheory.integral_const_mul _ _
        rw [h1] at htri
        have h2 := mul_le_mul_of_nonneg_left hΔEh_l1 T_f.hz_half_pos.le
        have hEf_h' : ∫ Uf, |T_f.E_lf_h Uf| ∂(linkHaar4D G (boxHalf4D (2 * L))) ≤
            η_l1 * (T_f.z_half * ∫ Uf, χ_fh Uf * B_fh Uf
              ∂(linkHaar4D G (boxHalf4D (2 * L)))) := by
          rw [hδ_Tf] at hEf_h; exact hEf_h
        have h3 := hKEh_l1.trans hEf_h'
        have h4 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZf_h_le T_f.hz_half_pos.le) hTf_tb.hηl1_nn
        have hηδ_nn : 0 ≤ η_l1 * δ_l1 * (z_coarse *
            ∫ U, χ_ch U * B_ch U ∂(linkHaar4D G (boxHalf4D L))) :=
          mul_nonneg (mul_nonneg hTf_tb.hηl1_nn hδl1_nn)
            (mul_nonneg hzc_pos.le
              (MeasureTheory.integral_nonneg fun U ↦ mul_nonneg (hχch_01 U).1 (hBch_nn U)))
        dsimp only [T_c, z_coarse] at htri h2 h3 h4 hηδ_nn ⊢
        linarith
      have hTc_l1_f : ∫ V, |T_c.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * (η_l1 + δ_l1 + 2 * η_l1 * δ_l1)) *
            (T_c.z_half ^ 2 * ∫ V, χ_cf V * B_cf V ∂(linkHaar4D G (boxFull4D L))) := by
        have htri := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G T_c.hE_f_cont.abs)
          ((integrable_continuous_linkHaar4D G (continuous_const.mul hΔEf_cont).abs).add
            (integrable_continuous_linkHaar4D G hKEf_cont.abs))
          (fun V ↦ abs_add_le _ _)
        rw [MeasureTheory.integral_add'
          (integrable_continuous_linkHaar4D G (continuous_const.mul hΔEf_cont).abs)
          (integrable_continuous_linkHaar4D G hKEf_cont.abs)] at htri
        simp only [Pi.mul_apply] at htri
        have h1 : ∫ V, |T_f.z_half ^ 2 * ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) =
            T_f.z_half ^ 2 * ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) := by
          simp_rw [abs_mul, abs_of_pos (pow_pos T_f.hz_half_pos 2)]
          exact MeasureTheory.integral_const_mul _ _
        rw [h1] at htri
        have h2 := mul_le_mul_of_nonneg_left hΔEf_l1 (pow_pos T_f.hz_half_pos 2).le
        have hEf_f' : ∫ Vf, |T_f.E_lf_f Vf| ∂(linkHaar4D G (boxFull4D (2 * L))) ≤
            (2 * η_l1) * (T_f.z_half ^ 2 * ∫ Vf, χ_ff Vf * B_ff Vf
              ∂(linkHaar4D G (boxFull4D (2 * L)))) := by
          rw [hδ_Tf] at hEf_f; exact hEf_f
        have h3 := hKEf_l1.trans hEf_f'
        have h4 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZf_f_le (pow_pos T_f.hz_half_pos 2).le)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hTf_tb.hηl1_nn)
        dsimp only [T_c] at htri h2 h3 h4 ⊢
        rw [hzc_sq]
        linarith
      exact ⟨T_c, rfl, rfl, rfl, rfl, rfl, rfl,
        { hBΦ_nn := hBΦ_nn
          hBp_nn := hBp_nn
          hηw_nn := hη'w_nn
          hηl1_nn := add_nonneg (add_nonneg hTf_tb.hηl1_nn hδl1_nn)
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hTf_tb.hηl1_nn) hδl1_nn)
          hβ_lo := hβ'_lo
          hβ_hi := hβ'_hi
          hrect_bd := hc'_bd
          hΦ_bd := hΦ'_bd
          hWK_h := hWK'_h
          hWK_f := hWK'_f
          hKp_h_norm := hK'p_h_norm
          hKp_f_norm := hK'p_f_norm
          hRt_h_bd := hwrap_h_j j
          hRt_f_bd := hwrap_f_j j
          hElf_h_l1 := hTc_l1_h
          hElf_f_l1 := hTc_l1_f }⟩
    obtain ⟨T_c, hcb, hcs, hce, hcr, hcΦ, hcδ, hctb⟩ :=
      hstep_L hpow_succ.symm Tf (W.hδ_eq j.succ) (S.hNf_h j) (S.hNf_f j)
        hTf_tb.hElf_h_l1 hTf_tb.hElf_f_l1 (S.hsmall_h_l1 j) (S.hsmall_f_l1 j)
    exact ⟨T_c, hcb.trans (W.hbare_eq j.succ), by rw [hcs, W.hsharp_eq j.succ],
      hce, hcr, hcΦ, hcδ, hctb⟩
  choose lev hlev_b hlev_sh hlev_eff hlev_rect hlev_Φ hlev_δ hlev_tb using hex_j
  exact ⟨{ β_bare := W.β_bare
           β_eff := S.β'_eff
           c_rect := S.c'_rect
           Φ_loc := Φ'_loc
           δ_cut := S.δ'_cut
           hδ_cut_pos := S.hδ'_pos
           sharpnesses := W.sharpnesses ++ [S.a₀]
           level := lev
           hbare_eq := hlev_b
           hsharp_eq := hlev_sh
           heff_eq := hlev_eff
           hrect_eq := hlev_rect
           hΦ_eq := hlev_Φ
           hδ_eq := hlev_δ
           htube := hlev_tb }, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma inv_add_log2_sq_le_four_sub_inv_sqrt_btzc {x : ℝ} (hx : 2 ≤ x) :
    1 / (x + Real.log 2) ^ 2 ≤ 4 * (1 / Real.sqrt x - 1 / Real.sqrt (x + Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le zero_lt_two).mpr he1
  set y := x + Real.log 2
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsy_le : Real.sqrt y ≤ y := by
    have hy1 : 1 ≤ y := by dsimp [y]; linarith
    have hsq : y ≤ y ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hy_pos.le)
  have hsum_le : Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt y := by
    have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt (by dsimp [y]; linarith)
    linarith
  have hmul_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  have hdiff_id : 1 / Real.sqrt x - 1 / Real.sqrt y =
      Real.log 2 / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hsq_diff : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = Real.log 2 := by
      rw [Real.sq_sqrt hy_pos.le, Real.sq_sqrt hx_pos.le]; dsimp [y]; ring
    field_simp [hsx.ne', hsy.ne', (add_pos hsx hsy).ne']
    nlinarith [hsq_diff]
  have hden_le : Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) ≤ 2 * y ^ 2 := by
    have h1 : Real.sqrt x * Real.sqrt y ≤ y := by
      have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt (by dsimp [y]; linarith)
      calc Real.sqrt x * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
            mul_le_mul_of_nonneg_right hle hsy.le
        _ = y := Real.mul_self_sqrt hy_pos.le
    calc Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)
        ≤ y * (2 * Real.sqrt y) := mul_le_mul h1 hsum_le (add_pos hsx hsy).le hy_pos.le
      _ ≤ y * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
      _ = 2 * y ^ 2 := by ring
  rw [hdiff_id]
  have h4log : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith
  have hfrac : (2 : ℝ) / (2 * y ^ 2) ≤ (4 * Real.log 2) /
      (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    calc (2 : ℝ) / (2 * y ^ 2)
        ≤ (4 * Real.log 2) / (2 * y ^ 2) := div_le_div_of_nonneg_right h4log (by positivity)
      _ ≤ (4 * Real.log 2) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) :=
          div_le_div_of_nonneg_left (by positivity) hmul_pos hden_le
  have hsimp : (2 : ℝ) / (2 * y ^ 2) = 1 / y ^ 2 := by field_simp [hy_pos.ne']
  have hsimp2 : 4 * (Real.log 2 / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))) =
      (4 * Real.log 2) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by ring
  linarith

private lemma twoLoop_oneStep_advance_core_btzc
    {c₁ c₂ C_pos β_k β'_eff : ℝ} {u B : ℕ → ℝ} (j m : ℕ)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2)
    (hC_nn : 0 ≤ C_pos)
    (hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2)
    (hu_ge2 : ∀ n : ℕ, 2 ≤ u n)
    (hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n)
    (hBj_le_Bm : B j ≤ B m)
    (href_j :
      |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))))
    (hcap : (8 * c₁ + 16 * C_pos / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁)
    (hprev :
      |β_k - B (j + 1)| ≤
        (8 * c₁ + 16 * C_pos / c₁ ^ 2) *
          (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)))
    (hstep :
      |β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)| ≤ C_pos / β_k ^ 2) :
    let M_err : ℝ := 8 * c₁ + 16 * C_pos / c₁ ^ 2
    |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) ∧
    0 ≤ β'_eff ∧
    β'_eff ≤ B m + c₁ := by
  intro M_err
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  have hu0_le : ∀ n : ℕ, u 0 ≤ u n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hu_step n]; linarith
  have hinv_le : ∀ n : ℕ,
      1 / Real.sqrt (u n) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := fun n ↦ by
    have h1 : 1 / Real.sqrt (u n) ≤ 1 / Real.sqrt (u 0) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
        (Real.sqrt_le_sqrt (hu0_le n))
    have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
    linarith
  have herr_qtr : |β_k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β_k - B (j + 1)|
        ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le (j + 1)) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
    have h1 : c₁ * 2 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
    linarith [hB_ge (j + 1)]
  have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ β_k := by
    linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
  have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
  have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) (hB_ge (j + 1))
  have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ β_k :=
    (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
  have hβ_pos : 0 < β_k := lt_of_lt_of_le (by positivity) hβ_cu
  have hr3_raw := inv_add_log2_sq_le_four_sub_inv_sqrt_btzc (hu_ge2 j)
  rw [← hu_step j] at hr3_raw
  let Δs : ℝ := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hr3 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := hr3_raw
  have hlip : |c₂ * (1 / B (j + 1) - 1 / β_k)| ≤ 4 * c₁ * Δs := by
    have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / β_k) =
        c₂ * (β_k - B (j + 1)) / (B (j + 1) * β_k) := by
      field_simp [hBj1_pos.ne', hβ_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hc₂_pos,
      abs_of_pos (mul_pos hBj1_pos hβ_pos)]
    have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * β_k := by
      have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
      linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
        (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hnum : c₂ * |β_k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
      have herr_c1 : |β_k - B (j + 1)| ≤ c₁ := by linarith
      calc c₂ * |β_k - B (j + 1)| ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
            mul_le_mul hc₂_le herr_c1 (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
    have hs1 : c₂ * |β_k - B (j + 1)| / (B (j + 1) * β_k) ≤
        ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        c₁ * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
  have hrem_bd : C_pos / β_k ^ 2 ≤ (16 * C_pos / c₁ ^ 2) * Δs := by
    have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ β_k ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
      linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
        (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hs1 : C_pos / β_k ^ 2 ≤ C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      div_le_div_of_nonneg_left hC_nn (by positivity) hsq
    have hsimp : C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        (4 * C_pos / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring))
  let r_step := β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)
  let δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
  have hdecomp : β'_eff - B j =
      (β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step + δ_ref := by
    dsimp [r_step, δ_ref]; ring
  have htri : |β'_eff - B j| ≤
      |β_k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / β_k)| + |r_step| + |δ_ref| := by
    rw [hdecomp]
    linarith [abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step) δ_ref,
      abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k)) r_step,
      abs_add_le (β_k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / β_k))]
  have hmain : |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
    calc |β'_eff - B j|
        ≤ |β_k - B (j + 1)| + M_err * Δs := by
          dsimp [M_err]; linarith [htri, hlip, hstep, hrem_bd, href_j]
      _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
          linarith [hprev]
      _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by dsimp [Δs]; ring
  have herr'_qtr : |β'_eff - B j| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β'_eff - B j|
        ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := hmain
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le j) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj_ge2c : 2 * c₁ ≤ B j := by
    have h1 : c₁ * 2 ≤ c₁ * u j := mul_le_mul_of_nonneg_left (hu_ge2 j) hc₁.le
    linarith [hB_ge j]
  exact ⟨hmain, by linarith [(abs_le.mp herr'_qtr).1, hBj_ge2c],
    by linarith [(abs_le.mp herr'_qtr).2, hBj_le_Bm]⟩

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`BTZC4g` (`iterated_threeZone_twoLoop_from_bareWilson`):**
    Iterates `cutoffBanachTower_threeZone_step` (`BTZC4f`) from the unconditional 4D chessboard RP
    bare-Wilson base (`BTZC4e`) at finite height `m` down to `M₀` (`j = 0`), landing in
    `[β_center - c₁ / 2, β_center + c₁ / 2]` with `η_l1 m ≤ 1 / 10240` (leaving `1 / 10240`
    budget for single-exit cutoff removal to clear `1 / 5120`). -/
theorem iterated_threeZone_twoLoop_from_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    (hM_even : ∃ n₀ : ℕ, M₀ = 2 * n₀)
    {B_Φ C_rect κ B_banach β_sc₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hβ1 : 1 ≤ β_sc₀)
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀)
    (hcap : (8 * faithfulOneLoopSlope F +
        16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
        Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤ (1 / 4 : ℝ) * faithfulOneLoopSlope F)
    (hrect_cap : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ)
    (hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 48000)
    (hstep_rg : ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
      (W : CutoffBanachPolymerTower G d F B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
      β_uv_min < W.β_eff →
      Nonempty (ThreeZoneSmallFieldStepWitness G F M₀ K B_Φ B_poly 0 β_top C_rect η_w η_l1
        κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)) :
    let c₁ := faithfulOneLoopSlope F
    let β_center := faithfulTwoLoopTargetCenter F β_sc₀
    let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
    ∃ (T_exit : ℕ → CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀)
      (η_w η_l1 : ℕ → ℝ),
      (∀ m : ℕ, (T_exit m).β_bare = faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m) ∧
      (∀ m : ℕ, (T_exit m).sharpnesses.length = m) ∧
      (∀ m : ℕ, η_w m ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))) ∧
      (∀ m : ℕ, η_l1 m ≤ 1 / 10240) ∧
      (∀ m : ℕ,
        InCutoffBanachPolymerTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect (η_w m) (η_l1 m) (T_exit m)) := by
  intro c₁ β_center B_poly
  obtain ⟨C_rate, hC_pos, hbase_rp⟩ := cutoffBanachTower_bareWilson_base G F
  have hc₁ : 0 < c₁ := by dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift_pos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hβ0_pos : 0 < β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  have hBp_nn : 0 ≤ B_poly := by dsimp [B_poly]; positivity
  let c₂ : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hd_hi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hp2 := pow_le_pow_left₀ (by norm_num) ha 2
    have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hp2
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
    dsimp [c₂]
    have m1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
    exact m1.trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁))
  let u : ℕ → ℝ := fun n ↦ β_sc₀ / c₁ + (n : ℝ) * Real.log 2
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
  let M_err : ℝ := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  let η_w_ceil : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
  have hηw_ceil_nn : 0 ≤ η_w_ceil := by dsimp [η_w_ceil]; positivity
  obtain ⟨href, _, _⟩ := faithfulTwoLoop_step_drift_telescope F hβ0 0
  have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
  have hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2 := fun n ↦ by
    dsimp [u]; push_cast; ring
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have h0 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hB_ge_cu : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    dsimp [B, u]; unfold faithfulTwoLoopBetaSchedule; dsimp only
    have hln : 0 < Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h1 : c₁ * (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) =
        β_sc₀ + (n : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_left_comm]
    linarith
  have hB_ge : ∀ n : ℕ, β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F ≤ B n := fun n ↦ by
    have h1 := hB_ge_cu n
    have h2 : c₁ * u n = β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F := by
      dsimp [u]; unfold faithfulOneLoopShift2
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne']; ring
    linarith
  have hB_mono : ∀ {j m : ℕ}, j ≤ m → B j ≤ B m := fun {j m} hjm ↦ by
    dsimp [B]; unfold faithfulTwoLoopBetaSchedule; dsimp only
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    have h1 : (j : ℝ) * (c₁ * Real.log 2) ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_le_mul_of_nonneg_right hj_le_m (by positivity)
    have huj_pos : 0 < β_sc₀ / c₁ + (j : ℝ) * Real.log 2 := lt_of_lt_of_le zero_lt_two (hu_ge2 j)
    have hln_le : Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_le_log huj_pos (by
        have := mul_le_mul_of_nonneg_right hj_le_m hlog2.le; linarith)
    have h2 : c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hln_le (by positivity)
    linarith
  have hcap_u0 : (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁ := by
    rwa [hu0_eq]
  have hex_m : ∀ m : ℕ,
      ∃ (T_m : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀) (ηw_m ηl1_m : ℝ),
        T_m.β_bare = B m ∧
        T_m.sharpnesses.length = m ∧
        ηw_m ≤ η_w_ceil ∧
        ηl1_m ≤ 1 / 10240 ∧
        InCutoffBanachPolymerTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect ηw_m ηl1_m T_m := fun m ↦ by
    let β_bare := B m
    let B_top := β_bare + c₁
    have hβ_bare_ge : β_sc₀ ≤ β_bare := by
      have h := hB_ge m
      have hn : 0 ≤ (m : ℝ) * faithfulOneLoopShift2 F :=
        mul_nonneg (Nat.cast_nonneg m) hshift_pos.le
      dsimp [β_bare]; linarith
    have hβ_bare_ge1 : 1 ≤ β_bare := by linarith
    have hβ_bare_nn : 0 ≤ β_bare := by linarith
    have hbare_le_top : β_bare ≤ B_top := by dsimp [B_top]; linarith
    -- Choose initial cutoff `δ_0` unconditionally so `ε_top ≤ 1 / 96000` (`ε/(1-ε) ≤ 2/48000`).
    let A_top : ℝ := 6 * (16 * (((2 ^ m * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
      β_bare ^ (8 * Module.finrank ℝ F.lieAlg)
    have hAtop_pos : 0 < A_top := by
      have hM_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
      have hpow_pos : (0 : ℝ) < ((2 ^ m * M₀ : ℕ) : ℝ) := by positivity
      dsimp [A_top]; positivity
    let δ_0 : ℝ := (Real.log (96000 * A_top + 1) + 1) / β_bare
    have hδ0_pos : 0 < δ_0 := by
      have hl : 0 ≤ Real.log (96000 * A_top + 1) := Real.log_nonneg (by linarith)
      dsimp [δ_0]; positivity
    have hεtop_le : A_top * Real.exp (-(β_bare * δ_0)) ≤ 1 / 96000 := by
      have hmul : β_bare * δ_0 = Real.log (96000 * A_top + 1) + 1 := by
        dsimp [δ_0]; field_simp [(by linarith : (0 : ℝ) < β_bare).ne']
      rw [hmul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hexp_ge : 96000 * A_top + 1 ≤ Real.exp (Real.log (96000 * A_top + 1) + 1) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      linarith
    have hεtop_cond :
        (let ε_top : ℝ := 6 * (16 * (((2 ^ m * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
            β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0));
          ε_top < 1 ∧ ε_top / (1 - ε_top) ≤ 2 * (1 / 48000 : ℝ)) := by
      dsimp only
      have h1 : 6 * (16 * (((2 ^ m * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
          β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0)) ≤ 1 / 96000 :=
        hεtop_le
      refine ⟨by linarith, ?_⟩
      rw [div_le_iff₀ (by linarith)]; linarith
    obtain ⟨W₀, hW₀b, hW₀sh, hW₀eff, _, _⟩ :=
      hbase_rp M₀ hM_even m hBΦ_pos.le hBp_nn hCr_pos.le hβ_bare_ge1 hβ_bare_nn hbare_le_top
        hδ0_pos (by norm_num : (0 : ℝ) ≤ 1 / 48000) hεtop_cond
    have hind : ∀ k ≤ m,
        ∃ (βseq : ℕ → ℝ) (ηseq : ℕ → ℝ) (η_w η_l : ℝ)
          (W : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w η_l M₀ (m - k)),
          η_l = ηseq k ∧
          ηseq 0 = 1 / 48000 ∧
          (∀ s ≤ k, 0 ≤ ηseq s) ∧
          (∀ s < k,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq s ∧
            ηseq (s + 1) ≤ ηseq s +
              (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
              2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) ∧
          W.β_bare = β_bare ∧
          W.sharpnesses.length = k ∧
          W.β_eff = βseq k ∧
          η_w ≤ η_w_ceil ∧
          |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ β_bare, fun _ ↦ 1 / 48000, 0, 1 / 48000, W₀, rfl, rfl,
          fun _ _ ↦ by norm_num,
          fun _ hs ↦ absurd hs (Nat.not_lt_zero _), hW₀b,
          by rw [hW₀sh, List.length_nil], hW₀eff,
          hηw_ceil_nn, by dsimp [β_bare]; simp⟩
      | succ k ih =>
        intro hk1
        have hkm : k < m := Nat.lt_of_succ_le hk1
        obtain ⟨βseq, ηseq, η_w, η_l, W_raw, hηl, hη0, hη_nn, hhist, hWb, hWlen, hWeff, _, hprev⟩ :=
          ih hkm.le
        subst hηl
        set j := m - (k + 1)
        have hjm : j < m := by dsimp [j]; omega
        have hmk : m - k = j + 1 := by dsimp [j]; omega
        rw [hmk] at hprev
        have hcast_in : ∀ {K₁ K₂ : ℕ} (hK : K₁ = K₂)
            (T : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ K₁),
            T.β_bare = β_bare → T.sharpnesses.length = k → T.β_eff = βseq k →
            ∃ T' : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ K₂,
              T'.β_bare = β_bare ∧ T'.sharpnesses.length = k ∧ T'.β_eff = βseq k := by
          intro K₁ K₂ hK T hb hl he; subst hK; exact ⟨T, hb, hl, he⟩
        obtain ⟨W, hWb', hWlen', hWeff'⟩ := hcast_in hmk W_raw hWb hWlen hWeff
        have hu0_le : u 0 ≤ u (j + 1) := by
          dsimp [u]
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
          linarith
        have hinv_j1 : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := by
          have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
              (Real.sqrt_le_sqrt hu0_le)
          have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
          linarith
        have herr_qtr : |βseq k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
          calc |βseq k - B (j + 1)|
              ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
            _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left hinv_j1 hM_nn
            _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
            _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
        have hBj1_gt : β_sc₀ + faithfulOneLoopShift2 F ≤ B (j + 1) := by
          have h := hB_ge (j + 1)
          have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          have hm1 := mul_le_mul_of_nonneg_right hj_ge1 hshift_pos.le
          linarith
        have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by linarith
        have hβk_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
          linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
        have hhot_half : (1 / 2 : ℝ) * β_sc₀ < W.β_eff := by
          rw [hWeff']; linarith [hBj1_gt, hβk_half, hshift_pos]
        have hhot_uv : β_uv_min < W.β_eff := lt_of_le_of_lt huv hhot_half
        obtain ⟨S⟩ := hstep_rg W hhot_uv
        have hdrift_max : |S.β'_eff - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)| ≤
            max C_rem 0 / (βseq k) ^ 2 := by
          rw [← hWeff']
          exact S.hβ_drift.trans
            (div_le_div_of_nonneg_right (le_max_left C_rem 0) (sq_nonneg W.β_eff))
        obtain ⟨hnext_drift, hβ'_nn, hβ'_top⟩ :=
          twoLoop_oneStep_advance_core_btzc j m hc₁ hc₂_pos hc₂_le (le_max_right C_rem 0)
            hu_step hu_ge2 hB_ge_cu (hB_mono hjm.le) (href j) hcap_u0 hprev hdrift_max
        let δ_k : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
        have hkp_le : C_kp * Real.exp (-c_lf * W.β_eff) ≤ B_poly := by
          dsimp [B_poly]
          have hexp_le : Real.exp (-c_lf * W.β_eff) ≤ Real.exp (-(c_lf / 2) * β_sc₀) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h1 := mul_le_mul_of_nonneg_left hexp_le hC_kp
          have hnn : 0 ≤ C_kp * Real.exp (-(c_lf / 2) * β_sc₀) := by positivity
          linarith
        obtain ⟨W', hW'b, hW'sh, hW'eff, _, _, _⟩ :=
          cutoffBanachTower_threeZone_step G F M₀ j
            hκ hB_ban h4_le hhalf_pos hCr_pos.le hBΦ_pos.le hBp_nn
            hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hA2 hA0
            W hhot_half S hkp_le hβ'_nn hβ'_top hrect_cap hpatch_cap
        let βseq' : ℕ → ℝ := fun n ↦ if n ≤ k then βseq n else S.β'_eff
        let η_next : ℝ := ηseq k + δ_k + 2 * ηseq k * δ_k
        let ηseq' : ℕ → ℝ := fun n ↦ if n ≤ k then ηseq n else η_next
        have hη'0 : ηseq' 0 = 1 / 48000 := by simp [ηseq', hη0]
        have hη'_k1 : ηseq' (k + 1) = η_next := by
          dsimp [ηseq']; rw [ite_eq_right (by omega)]
        have hβ'_k1 : βseq' (k + 1) = S.β'_eff := by
          dsimp [βseq']; rw [ite_eq_right (by omega)]
        have hδ_nn : 0 ≤ δ_k := by dsimp [δ_k]; positivity
        have hη_next_nn : 0 ≤ η_next := by
          dsimp [η_next]; have := hη_nn k le_rfl; positivity
        have hη'_nn : ∀ s ≤ k + 1, 0 ≤ ηseq' s := fun s hs ↦ by
          dsimp [ηseq']; split_ifs with hle
          · exact hη_nn s hle
          · exact hη_next_nn
        have hhist' : ∀ s < k + 1,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq' s ∧
            ηseq' (s + 1) ≤ ηseq' s +
              (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) +
              2 * ηseq' s * (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
          · have h1 : s ≤ k := hlt.le
            have h2 : s + 1 ≤ k := hlt
            have hs_old := hhist s hlt
            simp only [βseq', ηseq', ite_eq_left h1, ite_eq_left h2]
            exact hs_old
          · rw [hsk]
            have hk_le : k ≤ k := le_rfl
            have hβk : βseq' k = βseq k := by dsimp [βseq']; rw [ite_eq_left hk_le]
            have hηk : ηseq' k = ηseq k := by dsimp [ηseq']; rw [ite_eq_left hk_le]
            have hδ_eq : δ_k = A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) := by
              dsimp [δ_k]; rw [hWeff']
            rw [hη'_k1, hβk, hηk]
            refine ⟨by rw [hmk]; exact hβk_half, le_of_eq ?_⟩
            dsimp only [η_next]
            rw [hδ_eq]
        have hW'len : W'.sharpnesses.length = k + 1 := by
          rw [hW'sh, List.length_append, hWlen']; rfl
        have hη_cast : ηseq k + δ_k + 2 * ηseq k * δ_k = ηseq' (k + 1) := hη'_k1.symm
        refine ⟨βseq', ηseq', η_w_ceil, _, W', hη_cast, hη'0, hη'_nn, hhist', hW'b.trans hWb',
          hW'len, ?_, le_rfl, ?_⟩
        · rw [hβ'_k1]; exact hW'eff
        · rw [hβ'_k1]; exact hnext_drift
    obtain ⟨βseq, ηseq, η_w, η_l, W_m, hηl, hη0, _, hhist, hWmb, hWmlen, hWmeff, hηw_bd,
      hm_drift⟩ := hind m le_rfl
    subst hηl
    simp only [Nat.sub_self] at hm_drift
    have hcenter_eq : B 0 = β_center := rfl
    rw [hcenter_eq] at hm_drift
    have hm_qtr : |βseq m - β_center| ≤ (1 / 4 : ℝ) * c₁ := by
      have hum_nn : 0 ≤ 1 / Real.sqrt (u m) := by positivity
      calc |βseq m - β_center|
          ≤ M_err * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm_drift
        _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
        _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
        _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
    have hlo_m : β_center - (1 / 2 : ℝ) * c₁ ≤ W_m.β_eff := by
      linarith [(abs_le.mp hm_qtr).1, hc₁]
    have hhi_m : W_m.β_eff ≤ β_center + (1 / 2 : ℝ) * c₁ := by
      linarith [(abs_le.mp hm_qtr).2, hc₁]
    -- Shift Gronwall by 1 step to include `ηseq 0 = 1 / 48000` (`total ≤ 1/24000 → ≤ 1/10240`).
    let δseq : ℕ → ℝ := fun s ↦ A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)
    let η_sh : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => ηseq k
    let δ_sh : ℕ → ℝ := fun n ↦ match n with | 0 => 1 / 48000 | k + 1 => δseq k
    have hδsh_nn : ∀ k < m + 1, 0 ≤ δ_sh k := fun k _ ↦ by
      cases k with
      | zero => dsimp [δ_sh]; norm_num
      | succ k => dsimp [δ_sh, δseq]; positivity
    have hstep_sh : ∀ k < m + 1, η_sh (k + 1) ≤ η_sh k + δ_sh k + 2 * η_sh k * δ_sh k := by
      intro k hk
      cases k with
      | zero => dsimp [η_sh, δ_sh]; linarith [hη0]
      | succ k => exact (hhist k (Nat.succ_lt_succ_iff.mp hk)).2
    have hgron := nonlinear_l1_step_gronwall_le η_sh δ_sh (m + 1) rfl hδsh_nn hstep_sh
    have hsum_δ_le : (∑ s ∈ Finset.range m, δseq s) ≤ 1 / 48000 :=
      (twoLoop_schedule_tube_sum_invSq_and_exp_le F hβ0 hα hA2 hA0 m βseq
        (fun s hs ↦ (hhist s hs).1)).trans hl1_cap
    have hsum_sh : (∑ k ∈ Finset.range (m + 1), δ_sh k) ≤ 1 / 24000 := by
      rw [Finset.sum_range_succ']
      change (∑ s ∈ Finset.range m, δseq s) + (1 / 48000 : ℝ) ≤ 1 / 24000
      linarith
    have hηm_le : ηseq m ≤ 1 / 10240 := by
      have hexp_b : 1 + 2 * ηseq m ≤ Real.exp (1 / 12000 : ℝ) := by
        have h1 : 1 + 2 * η_sh (m + 1) ≤ Real.exp (2 * ∑ k ∈ Finset.range (m + 1), δ_sh k) :=
          hgron.1.trans hgron.2.1
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_inv : (11999 / 12000 : ℝ) ≤ Real.exp (-(1 / 12000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 12000 : ℝ))]
      have hexp_mul : Real.exp (1 / 12000 : ℝ) * Real.exp (-(1 / 12000 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp_ub : Real.exp (1 / 12000 : ℝ) ≤ 12000 / 11999 := by
        nlinarith [Real.exp_pos (1 / 12000 : ℝ)]
      linarith
    let j0 : Fin (m - m + 1) := ⟨0, Nat.zero_lt_succ _⟩
    let T₀ : CutoffBanachPolymerExitTheory G d F B_Φ B_poly (2 ^ 0 * M₀) := W_m.level j0
    have hT₀_tb : InCutoffBanachPolymerTube G F B_Φ B_poly
        (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
        C_rect η_w (ηseq m) T₀ :=
      { hBΦ_nn := (W_m.htube j0).hBΦ_nn
        hBp_nn := (W_m.htube j0).hBp_nn
        hηw_nn := (W_m.htube j0).hηw_nn
        hηl1_nn := (W_m.htube j0).hηl1_nn
        hβ_lo := (W_m.heff_eq j0).symm ▸ hlo_m
        hβ_hi := (W_m.heff_eq j0).symm ▸ hhi_m
        hrect_bd := (W_m.htube j0).hrect_bd
        hΦ_bd := (W_m.htube j0).hΦ_bd
        hWK_h := (W_m.htube j0).hWK_h
        hWK_f := (W_m.htube j0).hWK_f
        hKp_h_norm := (W_m.htube j0).hKp_h_norm
        hKp_f_norm := (W_m.htube j0).hKp_f_norm
        hRt_h_bd := (W_m.htube j0).hRt_h_bd
        hRt_f_bd := (W_m.htube j0).hRt_f_bd
        hElf_h_l1 := (W_m.htube j0).hElf_h_l1
        hElf_f_l1 := (W_m.htube j0).hElf_f_l1 }
    have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
    have hcast_bp : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
        (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly L),
        T.β_bare = B m → T.sharpnesses.length = m →
        InCutoffBanachPolymerTube G F B_Φ B_poly
          (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
          C_rect η_w (ηseq m) T →
        ∃ T_m : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀,
          T_m.β_bare = B m ∧ T_m.sharpnesses.length = m ∧
          InCutoffBanachPolymerTube G F B_Φ B_poly
            (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
            C_rect η_w (ηseq m) T_m := by
      intro L _ hL T hb hlen htb; subst hL; exact ⟨T, hb, hlen, htb⟩
    obtain ⟨T_m, hTmb, hTmlen, hTm_tb⟩ := hcast_bp hpow0 T₀
      ((W_m.hbare_eq j0).trans hWmb)
      (by rw [W_m.hsharp_eq j0, hWmlen])
      hT₀_tb
    exact ⟨T_m, η_w, ηseq m, hTmb, hTmlen, hηw_bd, hηm_le, hTm_tb⟩
  exact ⟨fun m ↦ (hex_m m).choose,
    fun m ↦ (hex_m m).choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.2⟩

/-- **`BTZC4h` (`cutoffExit_to_generalRangeExit`):**
    Removes Balaban's cutoff `χ_exit` **once** at the single exit scale `M₀`: given
    `∫ (1 - χ_exit) * B_h ≤ ε_ex * Z_h` and `∫ (1 - χ_exit) * B_f ≤ (2 * ε_ex) * Z_f`, converts
    `CutoffBanachPolymerExitTheory` directly into `BanachPolymerExitTheory` in
    `InBanachPolymerGradedTube ... η_w (η_l1 + ε_ex)`. -/
theorem cutoffExit_to_generalRangeExit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 ε_ex : ℝ} (hε_nn : 0 ≤ ε_ex)
    (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀)
    (htube : InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 T)
    (hrem_h :
      let B_h := dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
      ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) * B_h U
        ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        ε_ex * ∫ U, B_h U ∂(linkHaar4D G (boxHalf4D M₀)))
    (hrem_f :
      let B_f := dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
      ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) * B_f V
        ∂(linkHaar4D G (boxFull4D M₀)) ≤
        (2 * ε_ex) * ∫ V, B_f V ∂(linkHaar4D G (boxFull4D M₀))) :
    ∃ T_out : BanachPolymerExitTheory G d F B_Φ B_poly M₀,
      T_out.base.sideTheory = T.sideTheory ∧
      T_out.base.β_bare = T.β_bare ∧
      T_out.base.sharpnesses = T.sharpnesses ∧
      T_out.base.β_eff = T.β_eff ∧
      T_out.base.c_rect = T.c_rect ∧
      T_out.base.Φ_loc = T.Φ_loc ∧
      InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap (η_l1 + ε_ex) T_out := by
  have hs := F.continuous_wilsonPlaq
  let R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ (∑ Γ, T.W_poly_h Γ U) + T.R_true_h U
  let R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ (∑ Γ, T.W_poly_f Γ V) + T.R_true_f V
  have hRh_cont : Continuous R_tot_h :=
    (continuous_finsetSum _ fun Γ _ ↦ T.hWp_h_cont Γ).add T.hRt_h_cont
  have hRf_cont : Continuous R_tot_f :=
    (continuous_finsetSum _ fun Γ _ ↦ T.hWp_f_cont Γ).add T.hRt_f_cont
  let B_h := dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
    (fun U' ↦ localPatchAction4D T.Φ_loc U' + R_tot_h U')
  let B_f := dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect
    (fun V' ↦ localPatchAction4D T.Φ_loc V' + R_tot_f V')
  have hBh_cont : Continuous B_h :=
    (continuous_wilsonBoltzmann4D G hs T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T.hΦ_cont).add hRh_cont)))
  have hBf_cont : Continuous B_f :=
    (continuous_wilsonBoltzmann4D G hs T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T.hΦ_cont).add hRf_cont)))
  have hBh_nn : ∀ U, 0 ≤ B_h U := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hBf_nn : ∀ V, 0 ≤ B_f V := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  obtain ⟨hχh_cont, _, hχh_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxHalf4D M₀) hs
      (wilsonPlaq_conj_btzc F) T.hδ_cut_pos
  obtain ⟨hχf_cont, _, hχf_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := boxFull4D M₀) hs
      (wilsonPlaq_conj_btzc F) T.hδ_cut_pos
  let E_new_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
    T.E_lf_h U - T.z_half *
      ((1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) * B_h U)
  let E_new_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
    T.E_lf_f V - T.z_half ^ 2 *
      ((1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) * B_f V)
  let T_base : GeneralRangeCoupledExitTheory G d F 6 B_Φ M₀ :=
    { sideTheory := T.sideTheory
      β_eff := T.β_eff
      c_rect := T.c_rect
      Φ_loc := T.Φ_loc
      hΦ_cont := T.hΦ_cont
      hΦ_gi := T.hΦ_gi
      β_bare := T.β_bare
      hβ_bare := T.hβ_bare
      sharpnesses := T.sharpnesses
      hsharp_pos := T.hsharp_pos
      hpush := T.hpush
      z_half := T.z_half
      hz_half_pos := T.hz_half_pos
      R_wrap_h := R_tot_h
      R_wrap_f := R_tot_f
      E_lf_h := E_new_h
      E_lf_f := E_new_f
      hR_h_cont := hRh_cont
      hR_f_cont := hRf_cont
      hE_h_cont := T.hE_h_cont.sub
        (continuous_const.mul ((continuous_const.sub hχh_cont).mul hBh_cont))
      hE_f_cont := T.hE_f_cont.sub
        (continuous_const.mul ((continuous_const.sub hχf_cont).mul hBf_cont))
      hdensity_half := fun U ↦ by
        rw [T.hdensity_half U]; dsimp only [E_new_h, B_h, R_tot_h]; ring
      hdensity_full := fun V ↦ by
        rw [T.hdensity_full V]; dsimp only [E_new_f, B_f, R_tot_f]; ring }
  let T_out : BanachPolymerExitTheory G d F B_Φ B_poly M₀ :=
    { base := T_base
      W_poly_h := T.W_poly_h
      K_poly_h := T.K_poly_h
      W_poly_f := T.W_poly_f
      K_poly_f := T.K_poly_f
      R_true_h := T.R_true_h
      R_true_f := T.R_true_f
      hWp_h_cont := T.hWp_h_cont
      hWp_f_cont := T.hWp_f_cont
      hRt_h_cont := T.hRt_h_cont
      hRt_f_cont := T.hRt_f_cont
      hR_split_h := rfl
      hR_split_f := rfl }
  have hZh_cut_le : ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U * B_h U
        ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      ∫ U, B_h U ∂(linkHaar4D G (boxHalf4D M₀)) :=
    MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G (hχh_cont.mul hBh_cont))
      (integrable_continuous_linkHaar4D G hBh_cont)
      (fun U ↦ (mul_le_mul_of_nonneg_right (hχh_01 U).2 (hBh_nn U)).trans_eq (one_mul _))
  have hZf_cut_le : ∫ V, coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V * B_f V
        ∂(linkHaar4D G (boxFull4D M₀)) ≤
      ∫ V, B_f V ∂(linkHaar4D G (boxFull4D M₀)) :=
    MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G (hχf_cont.mul hBf_cont))
      (integrable_continuous_linkHaar4D G hBf_cont)
      (fun V ↦ (mul_le_mul_of_nonneg_right (hχf_01 V).2 (hBf_nn V)).trans_eq (one_mul _))
  have hl1_h : ∫ U, |E_new_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      (η_l1 + ε_ex) * (T.z_half * ∫ U, B_h U ∂(linkHaar4D G (boxHalf4D M₀))) := by
    have htri := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G T_base.hE_h_cont.abs)
      ((integrable_continuous_linkHaar4D G T.hE_h_cont.abs).add
        (integrable_continuous_linkHaar4D G
          (continuous_const.mul ((continuous_const.sub hχh_cont).mul hBh_cont))))
      (fun U ↦ by
        have h1 := abs_sub (T.E_lf_h U) (T.z_half *
          ((1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) * B_h U))
        have hnn : 0 ≤ T.z_half *
            ((1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) * B_h U) :=
          mul_nonneg T.hz_half_pos.le (mul_nonneg (by linarith [(hχh_01 U).2]) (hBh_nn U))
        rw [abs_of_nonneg hnn] at h1; exact h1)
    rw [MeasureTheory.integral_add' (integrable_continuous_linkHaar4D G T.hE_h_cont.abs)
      (integrable_continuous_linkHaar4D G
        (continuous_const.mul ((continuous_const.sub hχh_cont).mul hBh_cont)))] at htri
    simp only [Pi.mul_apply, Pi.sub_apply] at htri
    rw [MeasureTheory.integral_const_mul] at htri
    have htri' : ∫ U, |E_new_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        (∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀))) +
          T.z_half * ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) *
            B_h U ∂(linkHaar4D G (boxHalf4D M₀)) := htri
    have h1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        η_l1 * (T.z_half * ∫ U, B_h U ∂(linkHaar4D G (boxHalf4D M₀))) :=
      htube.hElf_h_l1.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZh_cut_le T.hz_half_pos.le)
          htube.hηl1_nn)
    have h2 : T.z_half * ∫ U,
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) *
          B_h U ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        T.z_half * (ε_ex * ∫ U, B_h U ∂(linkHaar4D G (boxHalf4D M₀))) :=
      mul_le_mul_of_nonneg_left hrem_h T.hz_half_pos.le
    linarith
  have hl1_f : ∫ V, |E_new_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      (2 * (η_l1 + ε_ex)) * (T.z_half ^ 2 * ∫ V, B_f V ∂(linkHaar4D G (boxFull4D M₀))) := by
    have htri := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G T_base.hE_f_cont.abs)
      ((integrable_continuous_linkHaar4D G T.hE_f_cont.abs).add
        (integrable_continuous_linkHaar4D G
          (continuous_const.mul ((continuous_const.sub hχf_cont).mul hBf_cont))))
      (fun V ↦ by
        have h1 := abs_sub (T.E_lf_f V) (T.z_half ^ 2 *
          ((1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) * B_f V))
        have hnn : 0 ≤ T.z_half ^ 2 *
            ((1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) * B_f V) :=
          mul_nonneg (pow_pos T.hz_half_pos 2).le
            (mul_nonneg (by linarith [(hχf_01 V).2]) (hBf_nn V))
        rw [abs_of_nonneg hnn] at h1; exact h1)
    rw [MeasureTheory.integral_add' (integrable_continuous_linkHaar4D G T.hE_f_cont.abs)
      (integrable_continuous_linkHaar4D G
        (continuous_const.mul ((continuous_const.sub hχf_cont).mul hBf_cont)))] at htri
    simp only [Pi.mul_apply, Pi.sub_apply] at htri
    rw [MeasureTheory.integral_const_mul] at htri
    have htri' : ∫ V, |E_new_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
        (∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀))) +
          T.z_half ^ 2 * ∫ V,
            (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) *
            B_f V ∂(linkHaar4D G (boxFull4D M₀)) := htri
    have h1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
        (2 * η_l1) * (T.z_half ^ 2 * ∫ V, B_f V ∂(linkHaar4D G (boxFull4D M₀))) :=
      htube.hElf_f_l1.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZf_cut_le (pow_pos T.hz_half_pos 2).le)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htube.hηl1_nn))
    have h2 : T.z_half ^ 2 * ∫ V,
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) *
          B_f V ∂(linkHaar4D G (boxFull4D M₀)) ≤
        T.z_half ^ 2 * ((2 * ε_ex) * ∫ V, B_f V ∂(linkHaar4D G (boxFull4D M₀))) :=
      mul_le_mul_of_nonneg_left hrem_f (pow_pos T.hz_half_pos 2).le
    linarith
  exact ⟨T_out, rfl, rfl, rfl, rfl, rfl, rfl,
    { hBΦ_nn := htube.hBΦ_nn
      hBp_nn := htube.hBp_nn
      hηw_nn := htube.hηw_nn
      hηl1_nn := add_nonneg htube.hηl1_nn hε_nn
      hβ_lo := htube.hβ_lo
      hβ_hi := htube.hβ_hi
      hrect_bd := htube.hrect_bd
      hΦ_bd := htube.hΦ_bd
      hWK_h := htube.hWK_h
      hWK_f := htube.hWK_f
      hKp_h_norm := htube.hKp_h_norm
      hKp_f_norm := htube.hKp_f_norm
      hRt_h_bd := htube.hRt_h_bd
      hRt_f_bd := htube.hRt_f_bd
      hElf_h_l1 := hl1_h
      hElf_f_l1 := hl1_f }⟩

private lemma explicit_exitSide_heatBath_bound_btzc
    (d M₀ : ℕ) {B_Φ β_max C_rect γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect) (hγ₀ : 0 < γ₀)
    (hM_ge_K1 : Real.exp 1 + (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ) ≤
      (M₀ : ℝ))
    (hM_ge_sq :
      (8 * max (500 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8))
        (1000 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) / γ₀)) ^ 2 ≤ (M₀ : ℝ))
    {β_eff c_rect : ℝ} (hβ : |β_eff| ≤ β_max) (hcr : |c_rect| ≤ C_rect) :
    500 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
    1000 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  have hΔ_pos : 0 < Δ_6 := by dsimp [Δ_6]; positivity
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  have hCc_pos : 0 < C_coeff := lt_max_of_lt_left (by positivity)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ)
  have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
  have hM_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  set s := Real.sqrt (M₀ : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM_pos.le
  have h8C_le_s : 8 * C_coeff ≤ s := by
    have h1 := Real.sqrt_le_sqrt hM_ge_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C_coeff)] at h1
  have hK_cur_le : (6 : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤ K_amp := by
    dsimp [K_amp]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ)),
      mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))]
  let Λ : ℝ := Real.exp 1 +
    ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]
    have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
        (M₀ : ℝ) ^ 3 := by positivity
    linarith [Real.exp_pos 1]
  have hΛ_le_s8 : Λ ≤ s ^ 8 := by
    have hM3_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM_ge1
    have h1 : Λ ≤ (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 := by
      dsimp only [Λ]
      have hK' : ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤
          K_amp := by simpa using hK_cur_le
      have hm := mul_le_mul_of_nonneg_right hK' (by positivity : (0 : ℝ) ≤ (M₀ : ℝ) ^ 3)
      have he_le : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hM3_ge1
      linarith
    have h2 : (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 ≤ (M₀ : ℝ) ^ 4 := by
      calc (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3
          ≤ (M₀ : ℝ) * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_ge_K1 (by positivity)
        _ = (M₀ : ℝ) ^ 4 := by ring
    have hs8 : (M₀ : ℝ) ^ 4 = s ^ 8 := by
      calc (M₀ : ℝ) ^ 4 = (s ^ 2) ^ 4 := by rw [hs_sq]
        _ = s ^ 8 := by ring
    linarith
  have hlogΛ_le : Real.log Λ ≤ 8 * s := by
    have hl1 : Real.log Λ ≤ Real.log (s ^ 8) := Real.log_le_log hΛ_pos hΛ_le_s8
    rw [Real.log_pow] at hl1
    have hl2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    push_cast at hl1; linarith
  have hlog_nn : 0 ≤ Real.log Λ := by
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp only [Λ]
      have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by positivity
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg hΛ_ge1
  have hmain_Cc : C_coeff * Real.log Λ ≤ (M₀ : ℝ) := by
    calc C_coeff * Real.log Λ
        ≤ C_coeff * (8 * s) := mul_le_mul_of_nonneg_left hlogΛ_le hCc_pos.le
      _ = (8 * C_coeff) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right h8C_le_s hs_pos.le
      _ = (M₀ : ℝ) := by rw [← sq, hs_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : 500 * ((6 : ℕ) : ℝ) * Δ_6 ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 hlog_nn).trans hmain_Cc
  · rw [div_le_iff₀ hM_pos]
    have hc2 : 1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_right _ _
    have hm := (mul_le_mul_of_nonneg_right hc2 hlog_nn).trans hmain_Cc
    have hm' := mul_le_mul_of_nonneg_right hm hγ₀.le
    have hlhs : (1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ * Real.log Λ) * γ₀ =
        1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ := by field_simp [hγ₀.ne']
    have hgoal : 1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ ≤ γ₀ * (M₀ : ℝ) :=
      hlhs.symm.le.trans (hm'.trans_eq (mul_comm _ _))
    exact hgoal

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`BTZC4i` (`faithful_threeZone_formB_and_momentumCold_weld`):**
    Top-level Layer-1A synthesis on `[SimplyConnectedSpace G_sc]` and
    `F_sc : FaithfulGaugeCarrier G_sc d_sc` using Balaban's three-zone cutoff-carrying Banach
    polymer descent (**zero `hflf_*`**, **zero `hmis_*`**, **zero `1568^m` amplification**,
    unconditional 4D chessboard RP base at `k = 0`, single exit-scale cutoff removal on `M₀`),
    welding directly to `IOBS4` (`10 ≤ M₀ * m_gap`, 6-species momentum-summed cold box, `Form B`,
    and `UnboundedCold`, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`). -/
theorem faithful_threeZone_formB_and_momentumCold_weld
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {B_Φ C_rect κ B_banach m_gap γ₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hm_gap : 0 < m_gap) (hγ₀ : 0 < γ₀)
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hstep_rg : ∀ (M₀ : ℕ) [NeZero M₀],
      48 ≤ M₀ →
      4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
        (W : CutoffBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
        β_uv_min < W.β_eff →
        Nonempty (ThreeZoneSmallFieldStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top C_rect
          η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W))
    (hexit_cut_rem : ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
      ∀ {B_poly β_lo β_hi η_w η_l1 : ℝ}
        (T : CutoffBanachPolymerExitTheory G_sc d_sc F_sc B_Φ B_poly M₀),
        InCutoffBanachPolymerTube G_sc F_sc B_Φ B_poly β_lo β_hi C_rect η_w η_l1 T →
        (let B_h := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
        ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F_sc.wilsonPlaq T.δ_cut U) * B_h U
          ∂(linkHaar4D G_sc (boxHalf4D M₀)) ≤
          (1 / 10240 : ℝ) * ∫ U, B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀))) ∧
        (let B_f := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
        ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F_sc.wilsonPlaq T.δ_cut V) * B_f V
          ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
          (2 * (1 / 10240 : ℝ)) * ∫ V, B_f V ∂(linkHaar4D G_sc (boxFull4D M₀))))
    (hexit_poinc : ∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
      ∃ β_sc₀ : ℝ,
        β_min ≤ β_sc₀ ∧
        ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {β_eff c_rect : ℝ},
            faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤
              β_eff →
            β_eff ≤
              faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
            |c_rect| ≤ C_rect →
            ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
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
      10 ≤ (M₀ : ℝ) * m_gap ∧
      (∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80) ∧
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
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  obtain ⟨β_min₀, hβmin₀_ge, hcaps₀⟩ :=
    exists_twoLoop_exitCoupling_for_drift_and_caps F_sc
      (C_r1 := C_r1) (C_p1 := C_p1) (C_rem := C_rem) (β_uv_min := β_uv_min)
      (A_2 := 4 * A_2) (A_0 := 4 * A_0)
      hBΦ_pos hCr_pos hρr_lt1 hρp_lt1 hCp2_nn hα (by linarith) (by linarith)
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 5120)
  let M_corr : ℕ := max 1 (Nat.ceil (10 / m_gap))
  have hMc_pos : 0 < M_corr := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  let C_const : ℝ := 2 * ((M_corr : ℝ) + (M_wrap : ℝ) + 50 + Real.exp 1 + (8 * C_coeff) ^ 2 +
    72 * (d_sc : ℝ) * C_rect + 6 * B_Φ)
  let C_lin : ℝ := C_const + 216 * (d_sc : ℝ)
  have hClin_pos : 0 < C_lin := by dsimp [C_lin, C_const, C_coeff, Δ_6]; positivity
  let α_lf : ℝ := c_lf / 2
  have hα_lf : 0 < α_lf := half_pos hc_lf
  let β_abs_req : ℝ := 5120 * (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) + 1
  let β_min : ℝ := max β_min₀ (max 1 β_abs_req)
  have hβmin_ge : 2 * faithfulOneLoopSlope F_sc ≤ β_min := hβmin₀_ge.trans (le_max_left _ _)
  obtain ⟨β_sc₀, hβ_ge, hwin_poinc⟩ := hexit_poinc β_min hβmin_ge
  have hβ_ge0 : β_min₀ ≤ β_sc₀ := (le_max_left _ _).trans hβ_ge
  have hβ_ge1 : (1 : ℝ) ≤ β_sc₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_ge_abs : β_abs_req ≤ β_sc₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_pos : 0 < β_sc₀ := by linarith
  obtain ⟨hβ0, huv, hcap, hrect_cap, hpatch_cap, hl1_cap4⟩ := hcaps₀ hβ_ge0
  have hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2))) ≤ 1 / 48000 := by
    have hrew :
        (4 * A_2) * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
          (4 * A_0) * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2))) =
        4 * (A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
          A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2)))) := by ring
    linarith
  set β_floor := faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  set β_target := faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  have hβ_max_le : max (|β_floor|) (|β_target|) ≤ 3 * β_sc₀ := by
    have hlog_le : Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
        β_sc₀ / faithfulOneLoopSlope F_sc :=
      (Real.log_le_sub_one_of_pos (div_pos hβ_pos hc₁)).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) :=
      Real.log_nonneg (by
        have h2 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr hβ0
        linarith)
    have hctr_hi : faithfulTwoLoopTargetCenter F_sc β_sc₀ ≤ 2 * β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hm1 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
          faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) * (β_sc₀ / faithfulOneLoopSlope F_sc) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            (β_sc₀ / faithfulOneLoopSlope F_sc) = (51 / 121 : ℝ) * β_sc₀ := by
        field_simp [hc₁.ne']
      linarith
    have hctr_lo : β_sc₀ ≤ faithfulTwoLoopTargetCenter F_sc β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hnn : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) := by positivity
      linarith
    have hfl_nn : 0 ≤ β_floor := by dsimp [β_floor]; linarith
    have htg_nn : 0 ≤ β_target := by dsimp [β_target]; linarith
    rw [max_le_iff, abs_of_nonneg hfl_nn, abs_of_nonneg htg_nn]
    exact ⟨by dsimp [β_floor]; linarith, by dsimp [β_target]; linarith⟩
  let β_max : ℝ := max (|β_floor|) (|β_target|)
  have hβ_max_nn : 0 ≤ β_max := le_trans (abs_nonneg _) (le_max_left _ _)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d_sc : ℝ) * β_max + 12 * (d_sc : ℝ) * C_rect + B_Φ)
  let X_thresh : ℝ := max (Real.exp 1 + K_amp) ((8 * C_coeff) ^ 2)
  let M_hb : ℕ := max 48 (Nat.ceil X_thresh + 1)
  let M_base : ℕ := max M_corr (max M_wrap M_hb)
  let M₀ : ℕ := 2 * M_base
  have hM_even : ∃ n₀ : ℕ, M₀ = 2 * n₀ := ⟨M_base, rfl⟩
  have hMb_le_M₀ : M_base ≤ M₀ := by dsimp [M₀]; omega
  have hM₀_ge_corr : M_corr ≤ M₀ := (le_max_left _ _).trans hMb_le_M₀
  have hM₀_ge_wrap : M_wrap ≤ M₀ :=
    (le_trans (le_max_left M_wrap M_hb) (le_max_right _ _)).trans hMb_le_M₀
  have hM₀_ge_hb : M_hb ≤ M₀ :=
    (le_trans (le_max_right M_wrap M_hb) (le_max_right _ _)).trans hMb_le_M₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMc_pos hM₀_ge_corr
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h48_M₀ : 48 ≤ M₀ := (le_max_left 48 _).trans hM₀_ge_hb
  have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
    have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
    exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
  have hM_ge_X : X_thresh ≤ (M₀ : ℝ) := by
    have hceil : Nat.ceil X_thresh + 1 ≤ M₀ := (le_max_right 48 _).trans hM₀_ge_hb
    exact (Nat.le_ceil X_thresh).trans (by exact_mod_cast (by omega : Nat.ceil X_thresh ≤ M₀))
  have hM_ge_K1 : Real.exp 1 + K_amp ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM_ge_X
  have hM_ge_sq : (8 * C_coeff) ^ 2 ≤ (M₀ : ℝ) := (le_max_right _ _).trans hM_ge_X
  have hM₀_le_lin : (M₀ : ℝ) ≤ C_lin * β_sc₀ := by
    have hX_nn : 0 ≤ X_thresh := le_trans (sq_nonneg (8 * C_coeff)) (le_max_right _ _)
    have hK_le : K_amp ≤ 108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [K_amp]
      have hm := mul_le_mul_of_nonneg_left hβ_max_le (by positivity : (0 : ℝ) ≤ 6 * (d_sc : ℝ))
      linarith
    have hX_le : X_thresh ≤ Real.exp 1 + (8 * C_coeff) ^ 2 +
        108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [X_thresh]
      have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
      exact max_le (by linarith [sq_nonneg (8 * C_coeff)])
        (by linarith [Real.exp_pos 1, hK_nn, hK_le])
    have hceil_lt : (Nat.ceil X_thresh : ℝ) < X_thresh + 1 := Nat.ceil_lt_add_one hX_nn
    have hMhb_le : (M_hb : ℝ) ≤ max 48 (X_thresh + 2) := by
      dsimp [M_hb]; push_cast; exact max_le_max_left 48 (by linarith)
    have hMb_le_sum : (M_base : ℝ) ≤ (M_corr : ℝ) + (M_wrap : ℝ) + 50 + X_thresh := by
      have hm1 : (M_base : ℝ) = max (M_corr : ℝ) (max (M_wrap : ℝ) (M_hb : ℝ)) := by
        dsimp [M_base]; push_cast; rfl
      rw [hm1]
      refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) M_wrap]) (max_le ?_ ?_)
      · linarith [Nat.cast_nonneg (α := ℝ) M_corr]
      · have hc_nn : (0 : ℝ) ≤ (M_corr : ℝ) := Nat.cast_nonneg M_corr
        have hw_nn : (0 : ℝ) ≤ (M_wrap : ℝ) := Nat.cast_nonneg M_wrap
        exact hMhb_le.trans (max_le (by linarith) (by linarith))
    have hM0_2 : (M₀ : ℝ) = 2 * (M_base : ℝ) := by dsimp [M₀]; push_cast; ring
    have h1 : (M₀ : ℝ) ≤ C_const + 216 * (d_sc : ℝ) * β_sc₀ := by
      rw [hM0_2]; dsimp [C_const]; linarith
    have hCc_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
    have hCc_mul : C_const ≤ C_const * β_sc₀ := le_mul_of_one_le_right hCc_nn hβ_ge1
    dsimp [C_lin]; linarith
  let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
  have hpoly_abs_le : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤ 1 / 5120 := by
    have hM4 : (M₀ : ℝ) ^ 4 ≤ (C_lin * β_sc₀) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le_lin 4
    have hq := quartic_mul_exp_neg_le_inv_side hα_lf hβ_pos
    have hstep1 : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤
        16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) := by
      dsimp [B_poly, α_lf]
      have hexp_nn : 0 ≤ Real.exp (-(c_lf / 2) * β_sc₀) := (Real.exp_pos _).le
      have hrew1 : 8 * (M₀ : ℝ) ^ 4 * (2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (M₀ : ℝ) ^ 4 := by ring
      have hrew2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (C_lin * β_sc₀) ^ 4 := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hM4 (by positivity)
    have hstep2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) ≤
        (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ :=
      (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
    have hstep3 : (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ ≤ 1 / 5120 := by
      rw [div_le_iff₀ hβ_pos]; dsimp [β_abs_req] at hβ_ge_abs; linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 5120 := by
    have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
    have hcard_M₀ : (Fintype.card (Site4D (boxHalf4D (2 ^ 0 * M₀))) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
      simpa using (card_boxHalf_and_Full_eq_btzc M₀).1
    have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
    rwa [hcard_M₀, hpow0_r] at h0
  have h10_mass : 10 ≤ (M₀ : ℝ) * m_gap := by
    have h1 : (Nat.ceil (10 / m_gap) : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hM₀_ge_corr
    have h2 : 10 / m_gap ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans h1
    exact (div_le_iff₀ hm_gap).mp h2
  have h6_mom : ∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80 :=
    fun K ↦ boxMomentumRenyi2Cube_cold_one_and_six_species.2.2 K h10_mass
  obtain ⟨T_cut, η_w, η_l1, hTbare, hTlen, hηw_bd, hηl1_bd, hT_tb⟩ :=
    iterated_threeZone_twoLoop_from_bareWilson G_sc F_sc M₀ hM_even
      hκ hB_ban h4_M₀ hBΦ_pos hCr_pos hρr_nn hρr_lt1 hCr1_nn
      hρp_nn hρp_lt1 hCp1_nn hCp2_nn hα hA2 hA0 hc_lf hC_kp hβ_ge1
      hβ0 huv hcap hrect_cap hpatch_cap hl1_cap (hstep_rg M₀ h48_M₀ h4_M₀)
  have hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ (fun _ : ℕ ↦ (0 : ℝ)) m :=
    fun _ ↦ by linarith
  have hδ_zero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc
    (hℓ := zero_lt_one) hM₀_pos hβ0 hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m :=
    hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0)) atTop atTop :=
    hasymp.2.2.1
  have hrung : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := fun m ↦ by
    obtain ⟨hrem_h, hrem_f⟩ := hexit_cut_rem M₀ h48_M₀ (T_cut m) (hT_tb m)
    obtain ⟨T_m, _, hTm_bare, hTm_sh, _, _, _, hTm_tb⟩ :=
      cutoffExit_to_generalRangeExit G_sc F_sc M₀ (by norm_num : (0 : ℝ) ≤ 1 / 10240)
        (T_cut m) (hT_tb m) hrem_h hrem_f
    have habs_m : 8 * (M₀ : ℝ) ^ 4 * B_poly + η_w m ≤ 1 / 2560 := by
      have hw_m : η_w m ≤ 1 / 5120 := (hηw_bd m).trans hηw_M₀
      linarith
    have hl1_tot : η_l1 m + (1 / 10240 : ℝ) ≤ 1 / 5120 := by linarith [hηl1_bd m]
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc 6 B_Φ β_floor β_target C_rect
        T_m.base :=
      (banachPolymer_exit_absorption_to_gradedBudget G_sc F_sc M₀ T_m hTm_tb habs_m).2
        le_rfl hl1_tot
    have hβ_abs : |T_m.base.β_eff| ≤ β_max := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ β_max := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ β_max := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := explicit_exitSide_heatBath_bound_btzc d_sc M₀
      hBΦ_pos.le hβ_max_nn hCr_pos.le hγ₀ hM_ge_K1 hM_ge_sq hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h48_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd T_m.base.hΦ_cont T_m.base.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc 6 M₀ T_m.base hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hdm_pos : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀_pos m
    have hside_eq : 2 ^ T_m.base.sharpnesses.length * M₀ = dyadicConfBase M₀ m := by
      rw [hTm_sh, hTlen m]; rfl
    have : NeZero (2 ^ T_m.base.sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.base.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) := by
      rw [T_m.base.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.base.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.base.hβ_bare (2 ^ T_m.base.sharpnesses.length * M₀),
        hTm_bare, hTbare m, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      (hsched_pos m).le hdm_pos hbridge).1
    exact ⟨hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨m₁, hm₁⟩ := (hsched_top.eventually_ge_atTop B_min).exists
    exact ⟨faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m₁, hm₁,
      dyadicConfBase M₀ m₁, dyadicConfBase_pos hM₀_pos m₁, (hrung m₁).1⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hnot_so3, 1, zero_lt_one, M₀, inferInstance, β_sc₀, fun _ ↦ 0,
    h10_mass, h6_mom, hβ0, hδ_lo, hδ_zero, hrung, hunb_swap, hunb_cub⟩

end BTZC4

end

end Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
