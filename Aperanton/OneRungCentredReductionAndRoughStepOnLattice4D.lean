/-
  Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
  The two rules of a tower of conditional expectations, on the lattice's one-rung conditional
  means at a fixed coarse field: the centred reduction on the clean innermost group (root 910
  through roots 912 and 914), and the split of a rough step on an annular group (root 913
  through roots 912 and 914).
-/
import Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
import Aperanton.OneRungNestedSetsClassTower4D

/-!
# The centred reduction and the rough step, on the one-rung conditional means of the lattice

The objects: `stepSetCondExpect S f Vc U` (root 894), the conditional mean of `f` over the links
of a set `S` of the fine lattice given the coarse field `Vc` and the fine links off `S`; an
increasing family `S m` of sets of fine links, a set `S_top` that holds them all and a
reference configuration `U_ref` (the tower of root 914).

WHAT THE MODULE PROVES.

* `LRS1` (`concentricBlockBall_oneRung_centred_reduction`). THE FIRST REDUCTION ON THE LATTICE.
  Under the hypotheses of root 910 (the ball of `n + 2` shells with its buffer, the set `K` of
  buffer values with the collar conditions, a continuous bounded pickup `Ψ_in` of the centre
  block that is `L_G`-Lipschitz in the chart coordinates of the centre block), for a family
  whose set `S 1` is the set of the non-tree links of the whole region, and a reference
  configuration `U₀` at which the one-rung integral of the cutoff `χ = 1_B κh` is positive:
  with `μ = I(Ψ χ; U₀) / I(χ; U₀)`, `Φ = Ψ_in ∘ carrier` and the residual
  `Ψres = (Φ - μ)(1 - χ)`,
  `|μ| ≤ BΨ`, `Ψres` is measurable, `|Ψres| ≤ 2 BΨ (1 - χ)`, and for every `M ≥ 1` and every
  fine configuration `U`

      |(E_{S M}[Φ](U) - E_{S_top}[Φ](U_ref)) - (E_{S M}[Ψres](U) - E_{S_top}[Ψres](U_ref))|
        ≤ 2 ε,     ε = L_G * chainSlopeConst κ ℓ_c lam n / κ,
      |E_{S M}[Φ](U) - E_{S_top}[Φ](U_ref)|
        ≤ 2 ε + 2 BΨ (E_{S M}[1 - χ](U) + E_{S_top}[1 - χ](U_ref)).

  The second line: the centred one-rung mean of the pickup is at most `2 ε` plus `2 BΨ` times
  the weights, at the two configurations, of the complement of the cutoff of the group.
* `LRS0` (`abs_stepSetCondExpect_le_of_abs_le`, `abs_le_of_centred_residual`). Two tools: the
  mean of a function dominated by `w` is at most the mean of `w`; the arithmetic of the second
  line.

* `LRS2` (`concentricBlockAnnulus_oneRung_roughStep_split`). THE ROUGH STEP ON THE LATTICE.
  Under the hypotheses of root 913's annular rule (an annulus `Γ` of `n + 2` shells at the
  inner radius `r_in`, a bounded measurable `F ≥ 0` invariant under the gauge turns inside the
  blocks that reads the hole of `Γ`), for a family whose set `S m` holds the non-tree links of
  `Γ` and its hole, a reference configuration `U₀` at which the one-rung integral over `S m` of
  the cutoff `χ_Γ` is positive, and `1/2 ≤ E_{S_top}[χ_Γ](U_ref)`: with
  `μ₀ = I(F χ_Γ; U₀) / I(χ_Γ; U₀)`, `0 ≤ Ω_n`, `0 ≤ μ₀ ≤ 2 exp(2 Ω_n) E_{S_top}[F](U_ref)`, and
  for every `M ≥ m` and every fine configuration `U`

      |(E_{S M}[F](U) - E_top[F]) - ((E_{S M}[F (1 - χ_Γ)](U) - E_top[F (1 - χ_Γ)])
          - μ₀ (E_{S M}[1 - χ_Γ](U) - E_top[1 - χ_Γ]))|
        ≤ 4 exp(2 Ω_n) (exp(2 Ω_n) - 1) E_top[F],      E_top[f] = E_{S_top}[f](U_ref).

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group on its matrix carrier,
every doubled 4D torus `Nf = 2 Nc`, `a_ker ∈ (0, 1 / (10^17 d^2)]`, `β ≥ 0`, the smallness
conditions of root 897; every increasing family of decidable sets of fine links with the
stated set at the index 1 (`LRS1`) or holding the group and its hole at the index `m`
(`LRS2`); the reference configuration `U₀` as stated.
-/

set_option autoImplicit false

namespace Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D

noncomputable section

/-! ## Section 0 (`LRS0`). Two tools -/

/-- **`LRS0` (`abs_stepSetCondExpect_le_of_abs_le`).** The one-rung conditional mean of a
    bounded measurable function dominated by a bounded measurable `w` is at most the mean of
    `w`, in absolute value. -/
theorem abs_stepSetCondExpect_le_of_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f w : (Link4D Nf → G) → ℝ} (hf : Measurable f) (hw : Measurable w)
    {Bf Bw : ℝ} (hfb : ∀ U, |f U| ≤ Bf) (hwb : ∀ U, |w U| ≤ Bw)
    (hle : ∀ U, |f U| ≤ w U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U| ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S w Vc U := by
  have hup := stepSetCondExpect_mono G hs a β S hf hw hfb hwb
    (fun U' ↦ (le_abs_self _).trans (hle U')) Vc U
  have hnw_b : ∀ U' : Link4D Nf → G, |(-1 : ℝ) * w U'| ≤ Bw := fun U' ↦ by
    rw [neg_one_mul, abs_neg]
    exact hwb U'
  have hlo := stepSetCondExpect_mono G hs a β S (hw.const_mul (-1)) hf hnw_b hfb
    (fun U' ↦ (neg_one_mul (w U')).le.trans (neg_le_of_abs_le (hle U'))) Vc U
  rw [stepSetCondExpect_const_mul] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- A centred value within `e` of the centred value of a residual whose two means are at most
    `c eM` and `c eT` is at most `e + (c eM + c eT)`. -/
theorem abs_le_of_centred_residual {A C Dd e eM eT c : ℝ} (h1 : |A - (C - Dd)| ≤ e)
    (h2 : |C| ≤ c * eM) (h3 : |Dd| ≤ c * eT) : |A| ≤ e + (c * eM + c * eT) := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 1 (`LRS1`). The first reduction on the lattice -/

/-- **`LRS1` (`concentricBlockBall_oneRung_centred_reduction`).** THE CENTRED REDUCTION OF THE
    ONE-RUNG CONDITIONAL MEANS ON THE CLEAN INNERMOST GROUP: the centred value of the pickup
    differs from the centred value of its residual off the cutoff by at most `2 ε`, at every
    later set of the family and every fine configuration. -/
theorem concentricBlockBall_oneRung_centred_reduction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (Λ_buf : Finset (Site4D Nc))
        (Λ_rest : Finset (Site4D Nc))
        (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
        (_hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
        (S_top : Link4D Nf → Prop) [DecidablePred S_top]
        (_htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
        (U_ref U₀ : Link4D Nf → G),
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf →
        MeasurableSet K →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) → G,
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ
                (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf b W))) p).1.1 -
              1) ≤ 2 * r_plaq) →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) → G,
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ
                  (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf b W)))
                ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) Λ_rest →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let F₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        let G₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
        (∀ e : Link4D Nf,
          S 1 e ↔ regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) e) →
        0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ →
        let μ : ℝ :=
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀
        let Φ : (Link4D Nf → G) → ℝ := fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))
        let Ψres : (Link4D Nf → G) → ℝ := fun U ↦ (Φ U - μ) * (1 - G₁ U)
        |μ| ≤ BΨ ∧ Measurable Ψres ∧
        (∀ U : Link4D Nf → G, |Ψres U| ≤ 2 * BΨ * (1 - G₁ U)) ∧
        (∀ {M : ℕ}, 1 ≤ M → ∀ U : Link4D Nf → G,
          |((stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S M) Φ Vc U -
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top Φ Vc U_ref) -
              (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S M) Ψres Vc U -
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top Ψres Vc U_ref))| ≤ 2 * ε) ∧
        (∀ {M : ℕ}, 1 ≤ M → ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (S M) Φ Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S_top Φ Vc U_ref| ≤
            2 * ε + 2 * BΨ *
              (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S M) (fun U' ↦ 1 - G₁ U') Vc U +
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top (fun U' ↦ 1 - G₁ U') Vc U_ref)) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hball⟩ :=
    concentricBlockBall_stepSetCondExpect_centred_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ L_G W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    S _ hmono S_top _ htop U_ref U₀
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc hdisj2 hΨ_inv
    Λ_ann D κ ℓ_c lam ε F₁ G₁ hΨ_lip hS1 hpos μ Φ Ψres
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hGreg_m, _, _, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  -- root 910 at the reference configuration
  have h910all := hball hNf z₀ n W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in hdisj hK_m ha_pos ha_max hβ
    hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc
    hdisj2 hΨ_inv hΨ_lip
  have h910 : ∀ U : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U -
          μ * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U| ≤
        ε * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U :=
    h910all.2 U₀ hpos
  -- the pickup and the cutoff as functions of the fine configuration
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_m : Measurable Φ := hΦ_c.measurable
  have hΦ_b : ∀ U : Link4D Nf → G, |Φ U| ≤ BΨ := fun U ↦ hΨ_bd _
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hind_m : Measurable ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
      (fun _ : Link4D Nf → G ↦ (1 : ℝ))) := measurable_const.indicator hGreg_m
  have hG₁_m : Measurable G₁ := (hind_m.mul hκ_m).mul measurable_const
  have hG₁_01 : ∀ U : Link4D Nf → G, 0 ≤ G₁ U ∧ G₁ U ≤ 1 := fun U ↦ by
    have ha : (0 : ℝ) ≤ (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun _ ↦ (1 : ℝ)) U ∧
        (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U ≤
          1 := by
      by_cases h : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem h]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩
    have hb : (0 : ℝ) ≤ K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) ∧
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) ≤ 1 := by
      by_cases h : bufferValuesOf hNf Λ_buf U ∈ K
      · rw [Set.indicator_of_mem h]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩
    constructor
    · exact mul_nonneg (mul_nonneg ha.1 hb.1) zero_le_one
    · calc G₁ U
          = (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) := mul_one _
        _ ≤ 1 * 1 := mul_le_mul ha.2 hb.2 hb.1 zero_le_one
        _ = 1 := one_mul 1
  have hG₁_abs : ∀ U : Link4D Nf → G, |G₁ U| ≤ 1 := fun U ↦
    abs_le.mpr ⟨by linarith [(hG₁_01 U).1], (hG₁_01 U).2⟩
  have hF₁ : ∀ U : Link4D Nf → G, F₁ U = Φ U * G₁ U := fun U ↦ by
    change (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ) =
      Ψ_in (fun e ↦ carrierOnto L (U e)) *
        ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ))
    by_cases h : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      ring
  have hF₁_eq : F₁ = fun U ↦ Φ U * G₁ U := funext hF₁
  have hF₁_m : Measurable F₁ := by
    rw [hF₁_eq]
    exact hΦ_m.mul hG₁_m
  have hF₁_b : ∀ U : Link4D Nf → G, |F₁ U| ≤ BΨ := fun U ↦ by
    rw [hF₁ U, abs_mul]
    calc |Φ U| * |G₁ U| ≤ BΨ * 1 := mul_le_mul (hΦ_b U) (hG₁_abs U) (abs_nonneg _) hB0
      _ = BΨ := mul_one BΨ
  -- the number `μ` is at most the bound of the pickup
  have hμ_abs : |μ| ≤ BΨ := by
    have hup := stepSetIntegral_mono G hs (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest))
      (h₁ := F₁) (h₂ := fun U ↦ BΨ * G₁ U) hF₁_m (hG₁_m.const_mul BΨ) hF₁_b
      (B₂ := BΨ) (fun U ↦ by
        rw [abs_mul, abs_of_nonneg hB0]
        exact mul_le_of_le_one_right hB0 (hG₁_abs U))
      (fun U ↦ by
        rw [hF₁ U]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΦ_b U)) (hG₁_01 U).1)
      Vc U₀
    have hlo := stepSetIntegral_mono G hs (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest))
      (h₁ := fun U ↦ (-BΨ) * G₁ U) (h₂ := F₁) (hG₁_m.const_mul (-BΨ)) hF₁_m
      (B₁ := BΨ) (fun U ↦ by
        rw [abs_mul, abs_neg, abs_of_nonneg hB0]
        exact mul_le_of_le_one_right hB0 (hG₁_abs U))
      hF₁_b
      (fun U ↦ by
        rw [hF₁ U]
        exact mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hΦ_b U)) (hG₁_01 U).1)
      Vc U₀
    rw [stepSetIntegral_const_mul] at hup hlo
    change |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀| ≤ BΨ
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- the constant `ε` is nonnegative
  have hE₀pos : 0 < stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
      (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ := by
    rw [stepSetCondExpect_eq_div]
    exact div_pos hpos (stepSetPartition_pos G hs (a_ker * β) β _ Vc U₀)
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have hneg' : ε < 0 := lt_of_not_ge hneg
    exact absurd ((abs_nonneg _).trans (h910 U₀))
      (not_le.mpr (mul_neg_of_neg_of_pos hneg' hE₀pos))
  -- root 910 on the set `S 1`
  have htwo : ∀ U : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S 1)
            (fun U' ↦ Φ U' * G₁ U') Vc U -
          μ * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (S 1) G₁ Vc U| ≤
        ε * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (S 1) G₁ Vc U := fun U ↦ by
    have h := h910 U
    rw [hF₁_eq] at h
    rw [stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S 1)
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) hS1 (fun U' ↦ Φ U' * G₁ U') Vc U,
      stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S 1)
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) hS1 G₁ Vc U]
    exact h
  -- the two rules of the tower on the class
  have hclean := abs_E_centred_le_of_two_sided
    (stepSetClassTower G hs (a_ker * β) β Vc S hmono S_top htop U_ref) 1
    (Φ := Φ) (χ := G₁) (c := μ) (ε := ε)
    ⟨hΦ_m, BΨ, hΦ_b⟩ ⟨hG₁_m, 1, hG₁_abs⟩ hG₁_01 hε0 htwo
  obtain ⟨hadm, hbd, hmain⟩ := cleanGroup_centered_reduction_on_class
    (stepSetClassTower G hs (a_ker * β) β Vc S hmono S_top htop U_ref)
    (Φ := Φ) (χ₁ := G₁) (B := BΨ) (c := μ) (ε₁ := ε)
    ⟨hΦ_m, BΨ, hΦ_b⟩ ⟨hG₁_m, 1, hG₁_abs⟩ hΦ_b hμ_abs hG₁_01 hclean
  -- the means of the residual are at most `2 BΨ` times the means of `1 - χ`
  have hw_m : Measurable (fun U' : Link4D Nf → G ↦ 2 * BΨ * (1 - G₁ U')) :=
    (measurable_const.sub hG₁_m).const_mul (2 * BΨ)
  have hw_b : ∀ U' : Link4D Nf → G, |2 * BΨ * (1 - G₁ U')| ≤ 2 * BΨ := fun U' ↦ by
    have h01 := hG₁_01 U'
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  have hres_b : ∀ U' : Link4D Nf → G, |Ψres U'| ≤ 2 * BΨ := fun U' ↦ by
    have h01 := hG₁_01 U'
    exact (hbd U').trans (mul_le_of_le_one_right (by linarith) (by linarith))
  have hEres : ∀ (S' : Link4D Nf → Prop) [DecidablePred S'] (U : Link4D Nf → G),
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          S' Ψres Vc U| ≤
        2 * BΨ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S' (fun U' ↦ 1 - G₁ U') Vc U := fun S' _ U ↦ by
    have h := abs_stepSetCondExpect_le_of_abs_le G hs (a_ker * β) β S'
      (f := Ψres) (w := fun U' ↦ 2 * BΨ * (1 - G₁ U')) hadm.1 hw_m hres_b hw_b hbd Vc U
    rw [stepSetCondExpect_const_mul] at h
    exact h
  refine ⟨hμ_abs, hadm.1, hbd, fun {M} hM U ↦ hmain hM U, fun {M} hM U ↦ ?_⟩
  refine (abs_le_of_centred_residual (hmain hM U) (hEres (S M) U)
    (hEres S_top U_ref)).trans (le_of_eq ?_)
  ring

/-! ## Section 2 (`LRS2`). The rough step on the lattice -/

/-- **`LRS2` (`concentricBlockAnnulus_oneRung_roughStep_split`).** THE SPLIT OF A ROUGH STEP OF
    THE ONE-RUNG CONDITIONAL MEANS ON AN ANNULAR GROUP: for a nonnegative bounded measurable
    function that reads the hole of the annulus, the centred value differs from the centred
    value off the group's cutoff, minus `μ₀` times the centred value of the complement of the
    cutoff, by at most `4 exp(2 Ω_n) (exp(2 Ω_n) - 1)` times its mean. -/
theorem concentricBlockAnnulus_oneRung_roughStep_split
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ)
        {a_ker β r_sf r_plaq r_align BF : ℝ}
        (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (Vc : Link4D Nc → G)
        (F : (Link4D Nf → G) → ℝ)
        (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
        (_hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
        (S_top : Link4D Nf → Prop) [DecidablePred S_top]
        (_htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
        (U_ref U₀ : Link4D Nf → G) (m : ℕ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Measurable F →
        (∀ U' : Link4D Nf → G, |F U'| ≤ BF) →
        (∀ U' : Link4D Nf → G, 0 ≤ F U') →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G, F (gaugeTransform4D γ U') = F U') →
        (∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
          (W_i : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G)
          (W_o W_o' : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ r_in (n + 1) ∪ annulusHoleBlocks4D z₀ r_in) → G),
          F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_m
            (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
              (annulusHoleBlocks4D z₀ r_in) W_i W_o))) =
            F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_m'
              (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
                (annulusHoleBlocks4D z₀ r_in) W_i W_o')))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ r_in (n + 1) ∪ annulusHoleBlocks4D z₀ r_in) e →
          S m e) →
        let Γ := concentricBlockAnnulus4D z₀ r_in (n + 1)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let χ_Γ : (Link4D Nf → G) → ℝ := fun U' ↦
          (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
            annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U' *
            annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U'
        let f_Γ : (Link4D Nf → G) → ℝ := fun U' ↦ F U' * χ_Γ U'
        0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (S m) χ_Γ Vc U₀ →
        (1 / 2 : ℝ) ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S_top χ_Γ Vc U_ref →
        let μ₀ : ℝ :=
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (S m) f_Γ Vc U₀ /
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (S m) χ_Γ Vc U₀
        0 ≤ Ω_n ∧ 0 ≤ μ₀ ∧
        μ₀ ≤ 2 * Real.exp (2 * Ω_n) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S_top F Vc U_ref ∧
        (∀ {M : ℕ}, m ≤ M → ∀ U : Link4D Nf → G,
          |((stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (S M) F Vc U -
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S_top F Vc U_ref) -
              ((stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (S M) (fun U' ↦ F U' * (1 - χ_Γ U')) Vc U -
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    S_top (fun U' ↦ F U' * (1 - χ_Γ U')) Vc U_ref) -
                μ₀ *
                  (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
                      (a_ker * β) β (S M) (fun U' ↦ 1 - χ_Γ U') Vc U -
                    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
                      (a_ker * β) β S_top (fun U' ↦ 1 - χ_Γ U') Vc U_ref)))| ≤
            4 * Real.exp (2 * Ω_n) * (Real.exp (2 * Ω_n) - 1) *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S_top F Vc U_ref) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hann⟩ :=
    concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n a_ker β r_sf r_plaq r_align BF W_bg_Γ Vc F
    S _ hmono S_top _ htop U_ref U₀ m
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hF_m hF_b hF_nn hF_inv hF_loc hS_sub
    Γ D κ_mod ℓ_c lam Ω_n χ_Γ f_Γ hpos hχ_half μ₀
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hΓ_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ (a_ker * β) β W_bg_Γ
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκin_m, hκout_m, hκin_b, hκout_b, hκin_nn, hκout_nn, _, _, _, _⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align
  -- the cutoff of the group
  have hind_m : Measurable ((regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator
      (fun _ : Link4D Nf → G ↦ (1 : ℝ))) := measurable_const.indicator hΓ_m
  have hχ_m : Measurable χ_Γ := (hind_m.mul hκin_m).mul hκout_m
  have hκin_lift_nn : ∀ U : Link4D Nf → G,
      0 ≤ annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U :=
    fun U ↦ hκin_nn (fun u ↦ treeGaugeFixedNonTree hNf U u.1)
  have hκout_lift_nn : ∀ U : Link4D Nf → G,
      0 ≤ annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U :=
    fun U ↦ hκout_nn (fun u ↦ treeGaugeFixedNonTree hNf U u.1)
  have hχ_01 : ∀ U : Link4D Nf → G, 0 ≤ χ_Γ U ∧ χ_Γ U ≤ 1 := fun U ↦ by
    have ha : (0 : ℝ) ≤ (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator
          (fun _ ↦ (1 : ℝ)) U ∧
        (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
      by_cases h : U ∈ regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf
      · rw [Set.indicator_of_mem h]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩
    have hb1 := hκin_lift_nn U
    have hb2 := (abs_le.mp (hκin_b U)).2
    have hc1 := hκout_lift_nn U
    have hc2 := (abs_le.mp (hκout_b U)).2
    constructor
    · exact mul_nonneg (mul_nonneg ha.1 hb1) hc1
    · calc χ_Γ U ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul ha.2 hb2 hb1 zero_le_one) hc2 hc1 (by norm_num)
        _ = 1 := by norm_num
  have hχ_abs : ∀ U : Link4D Nf → G, |χ_Γ U| ≤ 1 := fun U ↦
    abs_le.mpr ⟨by linarith [(hχ_01 U).1], (hχ_01 U).2⟩
  -- the product `F χ_Γ`
  have hBF0 : 0 ≤ BF := (abs_nonneg _).trans (hF_b U₀)
  have hfΓ_m : Measurable f_Γ := hF_m.mul hχ_m
  have hfΓ_b : ∀ U : Link4D Nf → G, |f_Γ U| ≤ BF := fun U ↦ by
    change |F U * χ_Γ U| ≤ BF
    rw [abs_mul]
    calc |F U| * |χ_Γ U| ≤ BF * 1 := mul_le_mul (hF_b U) (hχ_abs U) (abs_nonneg _) hBF0
      _ = BF := mul_one BF
  have hfΓ_nn : ∀ U : Link4D Nf → G, 0 ≤ f_Γ U := fun U ↦
    mul_nonneg (hF_nn U) (hχ_01 U).1
  -- the constants are nonnegative
  have hκ_pos : 0 < κ_mod := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hℓ0 : 0 ≤ ℓ_c := by
    have hc := (cleanStapledKerCrossConst_pos L).le
    change 0 ≤ 54 * Real.sqrt (L.repDim : ℝ) * β + 18 * cleanStapledKerCrossConst L *
      (a_ker * β)
    positivity
  have hlam0 : 0 ≤ lam := by
    change 0 ≤ (72 * Real.sqrt (L.repDim : ℝ) * β +
      480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
    positivity
  have hΩ0 : 0 ≤ Ω_n :=
    mul_nonneg (chainSlopeConst_nonneg hκ_pos hℓ0 hlam0 n)
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  -- the number `μ₀` is nonnegative
  have hIf0 : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      (S m) f_Γ Vc U₀ := by
    have h := stepSetIntegral_mono G hs (a_ker * β) β (S m)
      (h₁ := fun _ ↦ (0 : ℝ)) (h₂ := f_Γ) measurable_const hfΓ_m
      (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hfΓ_b hfΓ_nn Vc U₀
    rw [stepSetIntegral_const, mul_zero] at h
    exact h
  have hμ0 : 0 ≤ μ₀ := div_nonneg hIf0 hpos.le
  -- root 913's two-sided ratio on the set `S m`
  have hratio := hann hNf z₀ r_in n W_bg_Γ Vc F (S m) ha_pos ha_max hβ hrsf_pos hrplaq hralign
    hrm_le hr_cap hcollar_cap hF_m hF_b hF_nn hF_inv hF_loc hS_sub U₀ hpos
  have hhi : ∀ U : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
          (fun U' ↦ F U' * χ_Γ U') Vc U ≤
        Real.exp (2 * Ω_n) * μ₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            χ_Γ Vc U := fun U ↦ (hratio U).1
  have hlo : ∀ U : Link4D Nf → G,
      Real.exp (-(2 * Ω_n)) * μ₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            χ_Γ Vc U ≤
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
          (fun U' ↦ F U' * χ_Γ U') Vc U := fun U ↦ by
    have h2 : μ₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            χ_Γ Vc U ≤
        Real.exp (2 * Ω_n) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            (fun U' ↦ F U' * χ_Γ U') Vc U := (hratio U).2
    calc Real.exp (-(2 * Ω_n)) * μ₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            χ_Γ Vc U
        = Real.exp (-(2 * Ω_n)) * (μ₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            χ_Γ Vc U) := by ring
      _ ≤ Real.exp (-(2 * Ω_n)) * (Real.exp (2 * Ω_n) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            (fun U' ↦ F U' * χ_Γ U') Vc U) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β (S m)
            (fun U' ↦ F U' * χ_Γ U') Vc U := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  -- the rule of the tower on the class
  have hmain := multiplicativeRoughStep_split_bound_on_class
    (stepSetClassTower G hs (a_ker * β) β Vc S hmono S_top htop U_ref) m
    (g := F) (χ := χ_Γ) (μ_g := μ₀) (δ := 2 * Ω_n)
    ⟨hF_m, BF, hF_b⟩ ⟨hχ_m, 1, hχ_abs⟩ hμ0 (by linarith) hF_nn hχ_01 hχ_half hlo hhi
  exact ⟨hΩ0, hμ0, hmain.1, fun {M} hM U ↦ hmain.2 hM U⟩

end

end Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
