/-
  Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
  The centred form of the one-rung conditional mean on the clean innermost group, at every
  fine configuration, with a constant that does not grow with the coupling: root 909's additive
  shell rule carried through the chart identity (root 901), the buffer (a bilinear form of root
  905's step) and the passage to the fine links (root 904).
-/
import Aperanton.ConcentricBallBufferedFourPointRatio4D
import Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D

/-!
# The clean innermost group: the centred one-rung mean, with a constant free of `β`

Root 891's first reduction (`cleanShellGroup_centered_reduction`) asks, for a pickup `Φ`, a
number `c` and a cutoff `χ₁` of the first group: `|E_1[(Φ - c) χ₁]| ≤ ε₁` at every point. This
module proves it for the one-rung conditional mean `stepSetCondExpect` over the non-tree links
of any region that contains the ball of `n + 2` shells and its buffer, for a pickup of the
centre block that is Lipschitz in the chart coordinates, the cutoff `χ = 1_B κh` of root 907,
and `ε = L_G * chainSlopeConst κ ℓ_c lam n / κ` (root 909's constant: at most a number free of
`β` times `sqrt(q_clean^n)`, by root 909's `LPM2`).

WHAT THE MODULE PROVES.

* `CCB0` (`integrable_regTreeGauge_of_measurable`, `regTreeGaugeIntegral_add_const_mul`,
  `regTreeGaugeIntegral_bilinear_buffer`). For bounded measurable functions the regional
  integral of root 904 is linear, and THE BILINEAR BUFFER STEP: if for all buffer values
  `b, b'` in the support of the cutoff and all exterior data
  `T_B(f₁; b, W) T_B(g₁; b', W') ≤ T_B(f₂; b', W') T_B(g₂; b, W)`, then
  `T'(f₁ κh; W) T'(g₁ κh; W') ≤ T'(f₂ κh; W') T'(g₂ κh; W)` over the union at every two
  exterior data (root 905's step is the case `f₂ = C f₁`, `g₂ = g₁`).
* `CCB1` (`concentricBlockBall_chartEvent_additive_bilinear`). On the ball `B` at two exteriors
  with the collar conditions, for a continuous pickup `Ψ_in` of the centre block that is
  `L_G`-Lipschitz in the chart coordinates of the centre block:
  `T_B(Ψ 1_B; W₁) T_B(1_B; W₀) ≤ T_B((Ψ + ε) 1_B; W₀) T_B(1_B; W₁)`.
* `CCB2` (`concentricBlockBall_stepSetCondExpect_centred_le`). With the buffer and the set `K`
  of root 907, any further region `Λ_rest`, `S` the non-tree links of
  `(B ∪ Λ_buf) ∪ Λ_rest`, `F₁ = Ψ 1_B κh`, `G₁ = 1_B κh`: for every two fine configurations

      I_S(F₁; U) I_S(G₁; U₀) ≤ I_S(F₁; U₀) I_S(G₁; U) + ε I_S(G₁; U₀) I_S(G₁; U),

  and for a reference configuration `U₀` with `I_S(G₁; U₀) > 0`, `μ = I_S(F₁; U₀) / I_S(G₁; U₀)`,
  at EVERY fine configuration `U`:

      |E_U[F₁] - μ E_U[G₁]| ≤ ε E_U[G₁],        E_U = stepSetCondExpect S · Vc U.

THE DOMAIN OF THE THEOREMS. `CCB0`: every compact group with its Haar measure, every doubled 4D
torus, every pair of disjoint regions of blocks, bounded measurable functions. `CCB1`, `CCB2`:
every compact connected simple Lie group on its matrix carrier, every doubled 4D torus
`Nf = 2 Nc`, every centre block and number `n` of shells, `a_ker ∈ (0, 1 / (10^17 d^2)]`,
`β ≥ 0`, the smallness conditions of root 897; in `CCB2` every buffer region disjoint from the
ball with a measurable set `K` of its values on which the collar conditions hold for every
exterior beyond, every further region disjoint from both, and every continuous pickup with
`|Ψ_in| ≤ BΨ` that reads the centre block only, is invariant under the gauge turns inside the
blocks, and is `L_G`-Lipschitz in the chart coordinates of the centre block around the
background. The theorem does not say how large `E_U[G₁]` is.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D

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

open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D

noncomputable section

private lemma dite_pos_bcf {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_bcf {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

/-! ## Section 0 (`CCB0`). Linearity on bounded measurable functions; the bilinear buffer step -/

/-- For a bounded measurable `h` the integrand of the regional integral is integrable. -/
theorem integrable_regTreeGauge_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    Integrable (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        h (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hfield : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    (continuous_extendTreeOne_field G).comp
      ((continuous_patchNonTree_pair G hNf Λ).comp (continuous_id.prodMk continuous_const))
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U') :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hwp : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out))) :=
    hw.comp hfield
  have hdom : Integrable (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out))) * Bh)
      (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    (hwp.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        h (extendTreeOne (patchNonTree hNf Λ W_in W_out))) :=
    hwp.measurable.mul (hh_m.comp hfield.measurable)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun W_in ↦ ?_)
  have hwpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hwpos]
  exact mul_le_mul_of_nonneg_left (hh_b _) hwpos.le

/-- **`CCB0` (`regTreeGaugeIntegral_add_const_mul`).** The regional integral is linear on
    bounded measurable functions. -/
theorem regTreeGaugeIntegral_add_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂) (c : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeIntegral G hNf Λ s a β (fun U ↦ h₁ U + c * h₂ U) Vc W_out =
      regTreeGaugeIntegral G hNf Λ s a β h₁ Vc W_out +
        c * regTreeGaugeIntegral G hNf Λ s a β h₂ Vc W_out := by
  have hi₁ := integrable_regTreeGauge_of_measurable G hNf Λ hs a β hh₁ hb₁ Vc W_out
  have hi₂ := integrable_regTreeGauge_of_measurable G hNf Λ hs a β hh₂ hb₂ Vc W_out
  unfold regTreeGaugeIntegral
  calc (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            (h₁ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
              c * h₂ (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ))
      = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            h₁ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
          c * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            h₂ (extendTreeOne (patchNonTree hNf Λ W_in W_out))))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ) :=
        integral_congr_ae (Eventually.of_forall fun W_in ↦ by ring)
    _ = (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            h₁ (extendTreeOne (patchNonTree hNf Λ W_in W_out))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) +
        ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          c * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
            wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
            h₂ (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := integral_add hi₁ (hi₂.const_mul c)
    _ = _ := by rw [integral_const_mul]

/-- **`CCB0` (`regTreeGaugeIntegral_bilinear_buffer`).** THE BILINEAR BUFFER STEP. -/
theorem regTreeGaugeIntegral_bilinear_buffer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B Λ_buf : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_B Λ_buf)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {f₁ g₁ f₂ g₂ κh : (Link4D Nf → G) → ℝ}
    (hf₁_m : Measurable f₁) (hg₁_m : Measurable g₁) (hf₂_m : Measurable f₂)
    (hg₂_m : Measurable g₂) (hκ_m : Measurable κh)
    {Bf₁ Bg₁ Bf₂ Bg₂ Bκ : ℝ} (hf₁_b : ∀ U, |f₁ U| ≤ Bf₁) (hg₁_b : ∀ U, |g₁ U| ≤ Bg₁)
    (hf₂_b : ∀ U, |f₂ U| ≤ Bf₂) (hg₂_b : ∀ U, |g₂ U| ≤ Bg₂) (hκ_b : ∀ U, |κh U| ≤ Bκ)
    (κ : (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ)
    (hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ κ b)
    (hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_B → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      κh (extendTreeOne (patchNonTree hNf Λ_B W_B (regGlueOut hNf Λ_B Λ_buf b W))) = κ b)
    (Vc : Link4D Nc → G)
    (hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G), 0 < κ b → 0 < κ b' →
      ∀ (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_B s a β f₁ Vc (regGlueOut hNf Λ_B Λ_buf b W) *
          regTreeGaugeIntegral G hNf Λ_B s a β g₁ Vc (regGlueOut hNf Λ_B Λ_buf b' W') ≤
        regTreeGaugeIntegral G hNf Λ_B s a β f₂ Vc (regGlueOut hNf Λ_B Λ_buf b' W') *
          regTreeGaugeIntegral G hNf Λ_B s a β g₂ Vc (regGlueOut hNf Λ_B Λ_buf b W))
    (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) :
    regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f₁ U * κh U) Vc W *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g₁ U * κh U) Vc W' ≤
      regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f₂ U * κh U) Vc W' *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g₂ U * κh U) Vc W := by
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_buf) := by
    unfold nonTreeInHaar4D; infer_instance
  -- the inner integral of `h · κh` is `κ(b)` times the inner integral of `h`
  have hpull : ∀ (h : (Link4D Nf → G) → ℝ) (V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      regTreeGaugeIntegral G hNf Λ_B s a β (fun U ↦ h U * κh U) Vc
          (regGlueOut hNf Λ_B Λ_buf b V) =
        κ b * regTreeGaugeIntegral G hNf Λ_B s a β h Vc (regGlueOut hNf Λ_B Λ_buf b V) := by
    intro h V b
    unfold regTreeGaugeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_B ↦ ?_)
    change _ * _ * (h _ * κh (extendTreeOne (patchNonTree hNf Λ_B W_B
      (regGlueOut hNf Λ_B Λ_buf b V)))) = κ b * (_ * _ * h _)
    rw [hκ_eq W_B b V]
    ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((Link4D Nf → G) → ℝ) →
      (NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ, Φ = fun h V b ↦
      κ b * regTreeGaugeIntegral G hNf Λ_B s a β h Vc (regGlueOut hNf Λ_B Λ_buf b V) :=
    ⟨_, rfl⟩
  have hΦ_apply : ∀ (h : (Link4D Nf → G) → ℝ)
      (V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      Φ h V b = κ b * regTreeGaugeIntegral G hNf Λ_B s a β h Vc
        (regGlueOut hNf Λ_B Λ_buf b V) := fun h V b ↦ by rw [hΦ]
  have key : ∀ (h : (Link4D Nf → G) → ℝ), Measurable h → ∀ (B : ℝ), (∀ U, |h U| ≤ B) →
      ∀ V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      Integrable (Φ h V) (nonTreeInHaar4D G Nc Nf hNf Λ_buf) ∧
      regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ h U * κh U) Vc V =
        ∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, Φ h V b
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf) := by
    intro h hh_m B hh_b V
    have hb' : ∀ U : Link4D Nf → G, |h U * κh U| ≤ |B| * |Bκ| := fun U ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hh_b U).trans (le_abs_self B)) ((hκ_b U).trans (le_abs_self Bκ))
        (abs_nonneg _) (abs_nonneg _)
    have h1 := regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_B Λ_buf hdisj hs a β
      (show Measurable (fun U ↦ h U * κh U) from hh_m.mul hκ_m) hb' Vc V
    have hfun : (fun b : NonTreeIn4D Nc Nf hNf Λ_buf → G ↦
        regTreeGaugeIntegral G hNf Λ_B s a β (fun U ↦ h U * κh U) Vc
          (regGlueOut hNf Λ_B Λ_buf b V)) = Φ h V := by
      funext b
      rw [hΦ_apply h V b]
      exact hpull h V b
    rw [hfun] at h1
    exact h1
  -- the pointwise inequality
  have hpt : ∀ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
      Φ f₁ W z.1 * Φ g₁ W' z.2 ≤ Φ g₂ W z.1 * Φ f₂ W' z.2 := fun z ↦ by
    rw [hΦ_apply f₁ W z.1, hΦ_apply g₁ W' z.2, hΦ_apply g₂ W z.1, hΦ_apply f₂ W' z.2]
    rcases (hκ0 z.1).eq_or_lt with h1 | h1
    · rw [← h1]
      simp
    · rcases (hκ0 z.2).eq_or_lt with h2 | h2
      · rw [← h2]
        simp
      · have h := hfour z.1 z.2 h1 h2 W W'
        have hk : 0 ≤ κ z.1 * κ z.2 := mul_nonneg h1.le h2.le
        have h' := mul_le_mul_of_nonneg_left h hk
        calc κ z.1 * regTreeGaugeIntegral G hNf Λ_B s a β f₁ Vc
                (regGlueOut hNf Λ_B Λ_buf z.1 W) *
              (κ z.2 * regTreeGaugeIntegral G hNf Λ_B s a β g₁ Vc
                (regGlueOut hNf Λ_B Λ_buf z.2 W'))
            = κ z.1 * κ z.2 *
                (regTreeGaugeIntegral G hNf Λ_B s a β f₁ Vc (regGlueOut hNf Λ_B Λ_buf z.1 W) *
                  regTreeGaugeIntegral G hNf Λ_B s a β g₁ Vc
                    (regGlueOut hNf Λ_B Λ_buf z.2 W')) := by ring
          _ ≤ κ z.1 * κ z.2 *
                (regTreeGaugeIntegral G hNf Λ_B s a β f₂ Vc
                    (regGlueOut hNf Λ_B Λ_buf z.2 W') *
                  regTreeGaugeIntegral G hNf Λ_B s a β g₂ Vc
                    (regGlueOut hNf Λ_B Λ_buf z.1 W)) := h'
          _ = κ z.1 * regTreeGaugeIntegral G hNf Λ_B s a β g₂ Vc
                  (regGlueOut hNf Λ_B Λ_buf z.1 W) *
                (κ z.2 * regTreeGaugeIntegral G hNf Λ_B s a β f₂ Vc
                  (regGlueOut hNf Λ_B Λ_buf z.2 W')) := by ring
  obtain ⟨hi_f₁, he_f₁⟩ := key f₁ hf₁_m Bf₁ hf₁_b W
  obtain ⟨hi_g₁, he_g₁⟩ := key g₁ hg₁_m Bg₁ hg₁_b W'
  obtain ⟨hi_f₂, he_f₂⟩ := key f₂ hf₂_m Bf₂ hf₂_b W'
  obtain ⟨hi_g₂, he_g₂⟩ := key g₂ hg₂_m Bg₂ hg₂_b W
  have hL : (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, Φ f₁ W b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) *
      (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, Φ g₁ W' b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
        Φ f₁ W z.1 * Φ g₁ W' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) :=
    (MeasureTheory.integral_prod_mul (Φ f₁ W) (Φ g₁ W')).symm
  have hR : (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, Φ f₂ W' b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) *
      (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, Φ g₂ W b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
        Φ g₂ W z.1 * Φ f₂ W' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) := by
    rw [mul_comm]
    exact (MeasureTheory.integral_prod_mul (Φ g₂ W) (Φ f₂ W')).symm
  rw [he_f₁, he_g₁, he_f₂, he_g₂, hL, hR]
  exact integral_mono (hi_f₁.mul_prod hi_g₁) (hi_g₂.mul_prod hi_f₂) hpt

/-! ## Section 1 (`CCB1`). The ball at two clean exteriors: the additive form -/

/-- **`CCB1` (`concentricBlockBall_chartEvent_additive_bilinear`).** ON THE BALL OF `n + 2`
    SHELLS AT TWO EXTERIORS WITH THE COLLAR CONDITIONS, FOR A PICKUP OF THE CENTRE BLOCK THAT IS
    `L_G`-LIPSCHITZ IN THE CHART COORDINATES:
    `T_B(Ψ 1_B; W₁) T_B(1_B; W₀) ≤ T_B((Ψ + ε) 1_B; W₀) T_B(1_B; W₁)`,
    `ε = L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricBlockBall_chartEvent_additive_bilinear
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
        {a_ker β r_sf r_plaq r_align L_G : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (V : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        0 ≤ L_G →
        Continuous Ψ_in →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε := L_G * chainSlopeConst κ ℓ_c lam n / κ
        (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) V W_out₁ *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun _ ↦ (1 : ℝ)) V W_out₀ ≤
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e)) + ε) V W_out₀ *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun _ ↦ (1 : ℝ)) V W_out₁ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbox_thm⟩ :=
    concentricBlockBall_boxProbExpect_lipschitzPickup_twoExteriors_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align L_G W_bg_Λ W_out₁ W_out₀ V Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hLG hΨ_c hΨ_loc
    Λ_ann D κ ℓ_c lam ε hΨ_lip
  have hlt : -r_sf < r_sf := by linarith
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hΦ_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V) :=
    fun W ↦ (hZbox_props W V).2
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  -- the regional integrals on the chart event as box integrals (root 901)
  have hTΨ : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
          ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) V W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                (embedRegChartVec L hNf Λ_ann x_Λ)) *
              Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ)) :=
    fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
      hr_lt_chart W V hΨ_c
  have hTε : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
          ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e)) + ε) V W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦
              (Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) *
              Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ)) :=
    fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
      hr_lt_chart W V (Ψ := fun U_H ↦ Ψ_in U_H + ε) (hΨ_c.add continuous_const)
  have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
          ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            fun _ ↦ (1 : ℝ)) V W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ)) :=
    fun W ↦ by
      have h : regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) V W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦ (1 : ℝ) * Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ)) :=
        regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
          hr_lt_chart W V (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦ (1 : ℝ) * Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ)) =
          fun x_Λ ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W V x_Λ) := by
        funext x_Λ
        rw [one_mul]
      rw [hfun] at h
      exact h
  rw [hTΨ W_out₁, hT1 W_out₀, hTε W_out₀, hT1 W_out₁]
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
  let G_in : (Fin (D (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀
      (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y))
  have hGin_c : Continuous G_in := by
    dsimp only [G_in]; unfold embedSingleShellVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_bcf he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_bcf he]; exact continuous_const
    exact hΨ_c.comp (hbf_c.comp (embedRegChartVec_laws L hNf _).1)
  have hΨ_eq_Gin : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) := fun W_out x_Λ ↦ by
    refine hΨ_loc fun ef hef_z0 ↦ ?_
    have hz0_ann : z₀ ∈ Λ_ann := by
      simp [Λ_ann, concentricBlockAnnulus4D, siteInfDist_self]
    have hz0_sh : z₀ ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) := by
      rw [annulusBlockShell_zero_n_eq_singleton]; exact Finset.mem_singleton_self z₀
    have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := hef_z0 ▸ hz0_ann
    have hef_sh : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) :=
      hef_z0 ▸ hz0_sh
    have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef = V_bg₀ ef := by
      dsimp only [V_bg₀]
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_bcf hnt, dite_pos_bcf hnt]; dsimp only
        rw [dite_pos_bcf hef_ann, dite_pos_bcf hef_ann]
      · rw [dite_neg_bcf hnt, dite_neg_bcf hnt]
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedSingleShellVec
      rw [dite_pos_bcf hnt, dite_pos_bcf hnt, hbg_ef,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
        coordBlockSlice_embedRegChartVec_in L hNf _ _ ⟨ef, hnt⟩ hef_sh]
      congr 3; funext r
      have hcp : ∀ (Λ' : Finset (Site4D Nc))
          (w : Fin (regBlockFibreDim L hNf Λ') → ℝ)
          (u : NonTreeIn4D Nc Nf hNf Λ') (s : Fin (blockFibreLieDim L)),
          coordBlockSlice w (regNonTreeIndexEquiv hNf Λ' u) s =
            w (annulusCoordPairEquiv4D L hNf Λ' (u, s)) := by
        intro Λ' w u s
        unfold annulusCoordPairEquiv4D regNonTreeIndexEquiv coordBlockSlice
        rfl
      rw [hcp, hcp]
      let hef_ann' : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1) := hef_ann
      let p_ann : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_ann'⟩, r)
      let p_sh : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_sh⟩, r)
      have he_eq : e (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
          Fin.castAdd (flatDim D n)
            (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh) := by
        dsimp only [e, annulusChartEquivFlatDim]
        have h1 : (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm
            (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
            p_ann :=
          (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm_apply_apply p_ann
        rw [Equiv.trans_apply, h1]
        dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, p_ann, p_sh]
        generalize hw_out_pf :
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 (n + 1)).2.symm ▸ hef_ann' = hout_pf
        change finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ 0 (n + 1) (n + 1))).sumCongr _)
            (Equiv.sumProdDistrib _ _ _
              ((if h1 : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) then
                  Sum.inl ⟨⟨ef, hnt⟩, h1⟩
                else Sum.inr _), r))) = _
        rw [dite_pos_bcf hef_sh]
        rfl
      change x_Λ (annulusCoordPairEquiv4D L hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
        x_Λ (e.symm (Fin.castAdd (flatDim D n)
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh)))
      rw [← he_eq, e.symm_apply_apply]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_bcf hnt, dite_neg_bcf hnt, hbg_ef]
  -- the pickup as a function of the chart coordinates of the whole ball
  have hfn : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) :=
    fun W ↦ funext (hΨ_eq_Gin W)
  have hhead_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
    hGin_c.comp ((continuous_flatHead D (n + 1)).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j)))
  have hΨdec_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
          (embedRegChartVec L hNf Λ_ann x_Λ))) := fun W ↦ by
    rw [hfn W]
    exact hhead_c
  -- root 909: the two box means differ by at most `ε`
  have hm : |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ))) -
      boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)))| ≤ ε := by
    rw [hfn W_out₁, hfn W_out₀]
    exact hbox_thm hNf z₀ n W_bg_Λ W_out₁ W_out₀ V ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrm_le hr_cap hcollar_cap hplaq_col halign_act hLG hGin_c hΨ_lip
  -- the box mean of the pickup plus `ε`
  have hadd : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) =
      boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ))) + ε := by
    have h1 := boxProbExpect_add (a := -r_sf) (b := r_sf)
      (W := regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
      (φ := fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)))
      (ψ := fun _ ↦ ε) (hΦ_c W_out₀) (hΨdec_c W_out₀) continuous_const
    rw [boxProbExpect_const hlt (hΦ_c W_out₀) ε] at h1
    exact h1
  have hR : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ))) ≤
      boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) := by
    rw [hadd]
    have h2 := (abs_le.mp hm).2
    linarith
  unfold boxProbExpect at hR
  -- names for the four box integrals
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ)) *
        Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨Aε, hAε⟩ : ∃ Aε : ℝ, Aε = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦
        (Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) *
        Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp
        (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp
        (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V x_Λ)) :=
    ⟨_, rfl⟩
  have hN₁_pos : 0 < N₁ := by
    rw [hN₁]
    exact boxPartition_pos hlt (hΦ_c W_out₁)
  have hN₀_pos : 0 < N₀ := by
    rw [hN₀]
    exact boxPartition_pos hlt (hΦ_c W_out₀)
  have hR' : A₁ / N₁ ≤ Aε / N₀ := by
    rw [hA₁, hAε, hN₁, hN₀]
    exact hR
  obtain ⟨cK, hcK⟩ : ∃ cK : ℝ, cK = (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) := ⟨_, rfl⟩
  have hcK_pos : 0 < cK := by
    rw [hcK]
    exact hc_pos
  rw [← hA₁, ← hAε, ← hN₁, ← hN₀, ← hcK]
  have h1 : A₁ * N₀ ≤ Aε * N₁ := (div_le_div_iff₀ hN₁_pos hN₀_pos).mp hR'
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcK_pos.le hcK_pos.le)
  calc cK * A₁ * (cK * N₀) = cK * cK * (A₁ * N₀) := by ring
    _ ≤ cK * cK * (Aε * N₁) := h2
    _ = cK * Aε * (cK * N₁) := by ring

/-! ## Section 2 (`CCB2`). The centred one-rung mean on the clean innermost group -/

/-- **`CCB2` (`concentricBlockBall_stepSetCondExpect_centred_le`).** THE CENTRED FORM OF THE
    ONE-RUNG CONDITIONAL MEAN ON THE CLEAN INNERMOST GROUP, AT EVERY FINE CONFIGURATION, WITH
    THE CONSTANT `ε = L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricBlockBall_stepSetCondExpect_centred_le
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
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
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
        (∀ U U₀ : Link4D Nf → G,
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ ≤
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U +
            ε * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U)) ∧
        (∀ U₀ : Link4D Nf → G,
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ →
          ∀ U : Link4D Nf → G,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U -
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
                  stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U| ≤
              ε * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hball⟩ :=
    concentricBlockBall_chartEvent_additive_bilinear L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ L_G W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc hdisj2 hΨ_inv
    Λ_ann D κ ℓ_c lam ε F₁ G₁ hΨ_lip
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hGreg_m, _, _, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hΨU_c : Continuous (fun U' : Link4D Nf → G ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  -- the three functions of the ball
  obtain ⟨fΨ, hfΨ⟩ : ∃ fΨ : (Link4D Nf → G) → ℝ, fΨ =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) := ⟨_, rfl⟩
  obtain ⟨fε, hfε⟩ : ∃ fε : (Link4D Nf → G) → ℝ, fε =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e)) + ε) := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : (Link4D Nf → G) → ℝ, f1 =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) :=
    ⟨_, rfl⟩
  have hfΨ_m : Measurable fΨ := by
    rw [hfΨ]
    exact hΨU_c.measurable.indicator hGreg_m
  have hfε_m : Measurable fε := by
    rw [hfε]
    exact (hΨU_c.add continuous_const).measurable.indicator hGreg_m
  have hf1_m : Measurable f1 := by
    rw [hf1]
    exact measurable_const.indicator hGreg_m
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hind_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U| ≤ B :=
    fun h B hB hh U ↦ by
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU]
        exact hh U
      · rw [Set.indicator_of_notMem hU, abs_zero]
        exact hB
  have hfΨ_b : ∀ U : Link4D Nf → G, |fΨ U| ≤ BΨ := fun U ↦ by
    rw [hfΨ]
    exact hind_b _ BΨ hB0 (fun U' ↦ hΨ_bd _) U
  have hfε_b : ∀ U : Link4D Nf → G, |fε U| ≤ BΨ + |ε| := fun U ↦ by
    rw [hfε]
    refine hind_b _ (BΨ + |ε|) (add_nonneg hB0 (abs_nonneg _)) (fun U' ↦ ?_) U
    have h1 := abs_le.mp (hΨ_bd (fun e ↦ carrierOnto L (U' e)))
    have h2 := le_abs_self ε
    have h3 := neg_abs_le ε
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf1_b : ∀ U : Link4D Nf → G, |f1 U| ≤ 1 := fun U ↦ by
    rw [hf1]
    exact hind_b _ 1 zero_le_one (fun _ ↦ le_of_eq abs_one) U
  have hκ_b : ∀ U : Link4D Nf → G,
      |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
    by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ K.indicator (fun _ ↦ (1 : ℝ)) b :=
    fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b
  have hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_ann → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (V : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf
          (extendTreeOne (patchNonTree hNf Λ_ann W_B (regGlueOut hNf Λ_ann Λ_buf b V)))) =
        K.indicator (fun _ ↦ (1 : ℝ)) b := fun W_B b V ↦ by
    rw [bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut G hNf Λ_ann Λ_buf hdisj W_B b V]
  have hmemK : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G,
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → b ∈ K := fun b hb ↦ by
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hb
    exact lt_irrefl _ hb
  -- the ball's additive inequality at two glued exteriors with clean buffer values
  have hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → 0 < K.indicator (fun _ ↦ (1 : ℝ)) b' →
      ∀ (V V' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fΨ Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
            (regGlueOut hNf Λ_ann Λ_buf b' V') ≤
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fε Vc
            (regGlueOut hNf Λ_ann Λ_buf b' V') *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) := by
    intro b b' hb hb' V V'
    have hbK := hmemK b hb
    have hbK' := hmemK b' hb'
    rw [hfΨ, hfε, hf1]
    refine hball hNf z₀ n W_bg_Λ (regGlueOut hNf Λ_ann Λ_buf b V)
      (regGlueOut hNf Λ_ann Λ_buf b' V') Vc Ψ_in ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrm_le hr_cap hcollar_cap ?_ ?_ hLG hΨ_c hΨ_loc hΨ_lip
    · intro W_out hW p hp
      rcases hW with h | h
      · rw [h]
        exact hK_plaq b hbK V p hp
      · rw [Set.mem_singleton_iff.mp h]
        exact hK_plaq b' hbK' V' p hp
    · intro W_out hW ℓ hℓ η hη σ
      rcases hW with h | h
      · rw [h]
        exact hK_align b hbK V ℓ hℓ η hη σ
      · rw [Set.mem_singleton_iff.mp h]
        exact hK_align b' hbK' V' ℓ hℓ η hη σ
  -- the buffer (bilinear step with the cutoff of `K`)
  have hA : ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W *
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' ≤
        regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' *
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf Λ_ann Λ_buf hdisj hs_c
      (a_ker * β) β hfΨ_m hf1_m hfε_m hf1_m hκ_m hfΨ_b hf1_b hfε_b hf1_b hκ_b
      (K.indicator (fun _ ↦ (1 : ℝ))) hκ0 hκ_eq Vc hfour W W'
  have hprod_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ B :=
    fun h B hB hh U ↦ by
      rw [abs_mul]
      calc |h U| * |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)|
          ≤ B * 1 := mul_le_mul (hh U) (hκ_b U) (abs_nonneg _) hB
        _ = B := mul_one B
  have hBε0 : 0 ≤ BΨ + |ε| := add_nonneg hB0 (abs_nonneg _)
  -- every larger region (bilinear step with the cutoff 1)
  have hBstep : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' ≤
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf (Λ_ann ∪ Λ_buf) Λ_rest hdisj2 hs_c
      (a_ker * β) β (κh := fun _ ↦ (1 : ℝ)) (hfΨ_m.mul hκ_m) (hf1_m.mul hκ_m)
      (hfε_m.mul hκ_m) (hf1_m.mul hκ_m) measurable_const
      (hprod_b fΨ BΨ hB0 hfΨ_b) (hprod_b f1 1 zero_le_one hf1_b)
      (hprod_b fε (BΨ + |ε|) hBε0 hfε_b) (hprod_b f1 1 zero_le_one hf1_b)
      (Bκ := 1) (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ rfl) Vc
      (fun b b' _ _ V V' ↦ hA (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b V)
        (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b' V')) W W'
  -- linearity: the integrand with `Ψ + ε` is the integrand with `Ψ` plus `ε` times the cutoff
  have hfε_eq : ∀ U : Link4D Nf → G, fε U = fΨ U + ε * f1 U := fun U ↦ by
    rw [hfε, hfΨ, hf1]
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, Set.indicator_of_notMem hU,
        mul_zero, add_zero]
  have h3_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)| ≤ B :=
    fun h B hB hh U ↦ by
      rw [mul_one]
      exact hprod_b h B hB hh U
  have hlin : ∀ W : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
          (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
            (1 : ℝ)) Vc W =
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W +
          ε * regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W := fun W ↦ by
    have hfun : (fun U : Link4D Nf → G ↦
          fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)) =
        fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ) +
          ε * (f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
            (1 : ℝ)) := by
      funext U
      rw [hfε_eq U]
      ring
    rw [hfun]
    exact regTreeGaugeIntegral_add_const_mul G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) hs_c
      (a_ker * β) β ((hfΨ_m.mul hκ_m).mul (measurable_const (a := (1 : ℝ))))
      ((hf1_m.mul hκ_m).mul (measurable_const (a := (1 : ℝ))))
      (h3_b fΨ BΨ hB0 hfΨ_b) (h3_b f1 1 zero_le_one hf1_b) ε Vc W
  have hstar : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' ≤
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W +
          ε * (regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W) := fun W W' ↦ by
    have h := hBstep W W'
    rw [hlin W'] at h
    exact h.trans (le_of_eq (by ring))
  subst hfΨ hf1
  have htg : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U :=
    (treeGaugeFixedNonTree_props G hNf).2.1
  have hmem : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      (gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf ↔
        U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf) := fun g hg U ↦ by
    unfold regNonTreeChartEvent4D
    simp only [Set.mem_ofPred_eq, htg g hg U]
  have hind : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ (h : (Link4D Nf → G) → ℝ), (∀ U', h (gaugeTransform4D g U') = h U') →
      ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h (gaugeTransform4D g U) =
        (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U := fun g hg h hh U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmem g hg U).mpr hU), hh U]
    · rw [Set.indicator_of_notMem hU,
        Set.indicator_of_notMem (fun h' ↦ hU ((hmem g hg U).mp h'))]
  have hbv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      bufferValuesOf hNf Λ_buf (gaugeTransform4D g U) = bufferValuesOf hNf Λ_buf U :=
    fun g hg U ↦ by
      unfold bufferValuesOf
      rw [htg g hg U]
  have hF₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F₁ (gaugeTransform4D g U) = F₁ U := fun g hg U ↦ by
    change (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) (gaugeTransform4D g U) *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf (gaugeTransform4D g U)) *
        (1 : ℝ) =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    rw [hind g hg _ (hΨ_inv g hg) U, hbv g hg U]
  have hG₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, G₁ (gaugeTransform4D g U) = G₁ U := fun g hg U ↦ by
    change (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun _ ↦ (1 : ℝ)) (gaugeTransform4D g U) *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf (gaugeTransform4D g U)) *
        (1 : ℝ) =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
  -- to the fine links
  have hfine : ∀ U U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ ≤
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U +
        ε * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U) := fun U U₀ ↦ by
    rw [stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hF₁_inv Vc U,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hG₁_inv Vc U₀,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hF₁_inv Vc U₀,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hG₁_inv Vc U]
    exact hstar _ _
  refine ⟨hfine, fun U₀ hpos U ↦ ?_⟩
  have hP : 0 < stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Vc U :=
    stepSetPartition_pos G hs_c (a_ker * β) β _ Vc U
  have h1 := hfine U U₀
  have h2 := hfine U₀ U
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
      (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
      (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = stepSetIntegral G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = stepSetIntegral G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = stepSetPartition G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Vc U := ⟨_, rfl⟩
  rw [← ha, ← hg, ← ha₀, ← hg₀] at h1 h2
  rw [← hg₀] at hpos
  rw [← hPdef] at hP
  rw [← ha, ← hg, ← ha₀, ← hg₀, ← hPdef]
  have hP0 : P ≠ 0 := hP.ne'
  have hg0 : g₀ ≠ 0 := hpos.ne'
  have hx : |a * g₀ - a₀ * g| ≤ ε * (g₀ * g) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : a / P - a₀ / g₀ * (g / P) = (a * g₀ - a₀ * g) / (g₀ * P) := by
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hpos hP), div_le_iff₀ (mul_pos hpos hP)]
  calc |a * g₀ - a₀ * g| ≤ ε * (g₀ * g) := hx
    _ = ε * (g / P) * (g₀ * P) := by field_simp

end

end Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
