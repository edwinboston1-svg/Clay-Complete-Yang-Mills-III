/-
  Aperanton.RegionalChartIntegralAtFixedExterior4D
  At ONE exterior: the region's tree-gauge integral restricted to the chart set is the box
  integral of root 852's regional chart density; the region's conditional mean restricted to
  the chart event is the box weight times the box mean.
-/
import Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D

/-!
# The regional chart integral at a fixed exterior

Root 852 (`condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect`) ties the one-step
conditional law on the chart event of a region to `boxProbExpect` of
`regStapledChartNegLogDensity`, with the exterior data INTEGRATED over a measurable set. The
pyramid's nested means (roots 893 to 899) hold the exterior FIXED: the object is
`regTreeGaugeCondExpect F Vc W_out` of root 898. This module is the chart identity at one
exterior. The four helper lemmas of Section 0 are the helpers of root 852's proof (private
there), restated word for word.

WHAT THE MODULE PROVES.

* `RCE1` (`regChartSetIn`, `integral_regChartSetIn_eq_boxIterIntegral`). For every exterior
  `W_out`, coarse field `V`, background `W_bg_Λ` and continuous `Ψ` on the carrier-valued fine
  fields: the chart set of the region is measurable, and

      ∫ 1_{chart set}(W_in) · ker(U_W, V) · Wilson(U_W) · Ψ(carrier ∘ U_W) dW_in
        = haarChartConst ^ K · boxIterIntegral (Ψ(decode x) · exp(-Φ(x))),

  `U_W = extendTreeOne (patchNonTree W_in W_out)`, `Φ = regStapledChartNegLogDensity` at
  `(W_bg_Λ, W_out, V)`, `decode x = blockFibreGroupField (background) (embedRegChartVec x)`.
* `RCE2` (`mem_regNonTreeChartEvent4D_extendTreeOne_patchNonTree_iff`, `regChartBoxWeight`,
  `regChartBoxWeight_eq`, `regTreeGaugeCondExpect_chartEvent_eq_boxWeight_mul_boxProbExpect`).
  The fine configuration `U_W` is in root 852's chart event exactly when `W_in` is in the
  chart set; the conditional weight of the chart event is
  `haarChartConst ^ K · boxIterIntegral (exp(-Φ)) / regTreeGaugePartition`; and

      regTreeGaugeCondExpect (1_{chart event} · Ψ(carrier ∘ ·)) V W_out
        = regChartBoxWeight V W_out · boxProbExpect Φ (Ψ ∘ decode).

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group on its matrix carrier,
every doubled 4D torus `Nf = 2 Nc`, every region of blocks, every `a`, `β`, background,
exterior and coarse field, every chart radius `0 < r_sf` with
`√(dim) · r_sf < haarChartRadius`, every continuous `Ψ`.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartIntegralAtFixedExterior4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

noncomputable section

/-! ## Section 0. The helpers of root 852's chart proof, restated -/

private lemma cubeIterIntegral_eq_boxIterIntegral_rce :
    ∀ (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ),
      cubeIterIntegral n a b f = boxIterIntegral n a b f
  | 0, _, _, _ => rfl
  | d + 1, a, b, f => by
      simp only [cubeIterIntegral, boxIterIntegral]
      congr 1; funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral_rce d a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma boxIterIntegral_congr_on_rce :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : (Fin n → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc a b) → f x = g x) →
      boxIterIntegral n a b f = boxIterIntegral n a b g
  | 0, _, _, _, _, _, _, _, hfg => hfg Fin.elim0 fun i ↦ i.elim0
  | d + 1, a, b, hab, f, g, hf, hg, hfg => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hab] at hx₀
      have hc_cons :
          Continuous (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) x₀ xs) := by
        refine continuous_pi fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_const
        · exact continuous_apply j
      refine boxIterIntegral_congr_on_rce d hab (hf.comp hc_cons) (hg.comp hc_cons)
        fun xs hxs ↦ hfg (Fin.cons x₀ xs) fun i ↦ ?_
      refine Fin.cases hx₀ (fun j ↦ hxs j) i

private lemma exp_neg_regStapledChartNegLogDensity_on_box_rce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx_Λ : ∀ i : Fin (regBlockFibreDim L hNf Λ), x_Λ i ∈ Set.Icc (-r_sf) r_sf) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ) =
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ))
          (fun ℓ ↦ carrierOnto L (V ℓ)) *
        wilsonBoltzmann4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        ∏ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) := by
  intro H hCl V_bg
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
  let D := blockFibreDim L Nc Nf
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let eqvNT := nonTreeIndexEquiv Nc Nf
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, _, hemb_box, _, _⟩ := embedRegChartVec_laws L hNf Λ
  set x := embedRegChartVec L hNf Λ x_Λ
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hr_pos.le x_Λ hx_Λ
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
        _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
        _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2.trans
      (hr_lt.le.trans (haarChartRadius_le_tenth H hCl))
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity
  dsimp only
  change Real.exp (-((-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) -
      Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ))) -
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))))) = _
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
  rw [Finset.prod_congr rfl (fun k _ ↦ Real.exp_log (haarExpJacobian_pos (hnorm_k k))),
    ← Equiv.prod_comp eqvNT
      (fun k : Fin K ↦
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))),
    ← Equiv.prod_comp eqvIn
      (fun k : Fin K_Λ ↦ haarExpJacobian
        (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))))]
  have hprod_split : (∏ w : NonTreeLink4D Nc Nf,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x (eqvNT w))))) =
      ∏ w : NonTreeLink4D Nc Nf,
        if hw : fineBlock4D hNf w.1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨w, hw⟩))))
        else 1 := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · rw [dite_eq_left hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ w hw]
    · rw [dite_eq_right hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_out L hNf Λ x_Λ w hw]
      have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext j; rfl
      rw [h0, map_zero, haarExpJacobian_zero]
  rw [hprod_split]
  let eqvSplit := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ)
  rw [← Equiv.prod_comp eqvSplit, Fintype.prod_sum_type]
  have hp1 : (∏ u : NonTreeIn4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inl u), hw⟩))))
        else 1) =
      ∏ u : NonTreeIn4D Nc Nf hNf Λ,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn u)))) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨u.1, hw⟩))))
      else 1) = _
    rw [dite_eq_left u.2]
  have hp2 : (∏ v : NonTreeOut4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inr v)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inr v), hw⟩))))
        else 1) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    change (if hw : fineBlock4D hNf v.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨v.1, hw⟩))))
      else 1) = 1
    rw [dite_eq_right v.2]
  rw [hp1, hp2, mul_one]

private lemma continuous_regBlockFibreGroupField_x_rce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) :
    Continuous
      (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let D := blockFibreDim L Nc Nf
  have hemb_c := (embedRegChartVec_laws L hNf Λ).1
  have hslice_all : ∀ k : Fin K,
      Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_full_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul
        ((continuous_expEucl H hCl).comp (hslice_all (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  exact hgrp_full_c.comp hemb_c

/-! ## Section 1 (`RCE1`). The chart integral at a fixed exterior -/

/-- The chart set of a region, on the values of its interior non-tree links: every interior
    non-tree link within the Lie cube of radius `r_sf` around the background. -/
def regChartSetIn
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ) :
    Set (NonTreeIn4D Nc Nf hNf Λ → G) :=
  { W_in : NonTreeIn4D Nc Nf hNf Λ → G |
    ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      carrierOnto L (W_in u) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf }

set_option maxHeartbeats 800000 in
-- The product-Haar / Lie-chart pullback exceeds the default 200,000-heartbeat `whnf` limit
-- under `mathlibStandardSet` (the same pass as root 852's `LBRC2a`, whose inner step this is).
/-- **`RCE1` (`integral_regChartSetIn_eq_boxIterIntegral`).** THE CHART IDENTITY AT ONE
    EXTERIOR: THE REGION'S TREE-GAUGE INTEGRAL OF `kernel · Wilson · Ψ`, RESTRICTED TO THE
    CHART SET, IS `haarChartConst ^ K` TIMES THE BOX INTEGRAL OF `Ψ(decode) · exp(-Φ)`,
    `Φ` THE REGIONAL CHART DENSITY OF ROOT 852 AT THAT EXTERIOR. -/
theorem integral_regChartSetIn_eq_boxIterIntegral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    {Ψ : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ) :
    MeasurableSet (regChartSetIn L hNf Λ W_bg_Λ r_sf) ∧
    (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        (regChartSetIn L hNf Λ W_bg_Λ r_sf).indicator
          (fun W_in' ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
                (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) V *
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) *
              Ψ (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in' W_out) e)))
          W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
        boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦
            Ψ (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ)) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
  let D_Λ := regBlockFibreDim L hNf Λ
  let m := blockFibreLieDim L
  have hlt : -r_sf < r_sf := by linarith
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  have hexpW_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    Real.continuous_exp.comp (hZbox_props W_out V).2.neg
  obtain ⟨hemb_c, _, _, _, _, hemb_ext⟩ := embedRegChartVec_laws L hNf Λ
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let ψ_in : (NonTreeIn4D Nc Nf hNf Λ → G) → (Fin K_Λ → H) :=
    fun W_in k ↦ carrierOnto L (W_in (eqvIn.symm k))
  have hψ_in_c : Continuous ψ_in :=
    continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply (eqvIn.symm k))
  have hψ_in_mp : MeasurePreserving ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)
      (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) := by
    let ψ_1 : (NonTreeIn4D Nc Nf hNf Λ → G) → (NonTreeIn4D Nc Nf hNf Λ → H) :=
      fun W_in u ↦ carrierOnto L (W_in u)
    have hmp1 : MeasurePreserving ψ_1 (nonTreeInHaar4D G Nc Nf hNf Λ)
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H) := by
      unfold nonTreeInHaar4D
      exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K_Λ ↦ H) eqvIn
    have hmp2 : MeasurePreserving me_k
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H)
        (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin K_Λ ↦ probHaar H) eqvIn
    have hcomp : me_k ∘ ψ_1 = ψ_in := by
      funext W_in k
      change (me_k (ψ_1 W_in)) k = carrierOnto L (W_in (eqvIn.symm k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K_Λ ↦ H) eqvIn (ψ_1 W_in)
        (eqvIn.symm k)
      rwa [eqvIn.apply_symm_apply] at h
    simpa [hcomp] using hmp2.comp hmp1
  let U_bgK : Fin K_Λ → H := fun k ↦ carrierOnto L (W_bg_Λ (eqvIn.symm k))
  let S_K : Set (Fin K_Λ → H) :=
    { u : Fin K_Λ → H |
      ∀ k : Fin K_Λ, u k ∈ (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf }
  have hSK_m : MeasurableSet S_K :=
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
      (F := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hSin_eq : regChartSetIn L hNf Λ W_bg_Λ r_sf = ψ_in ⁻¹' S_K := by
    ext W_in
    constructor
    · intro h
      have h' : ∀ u : NonTreeIn4D Nc Nf hNf Λ, carrierOnto L (W_in u) ∈
          (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := h
      have hgoal : ∀ k : Fin K_Λ, ψ_in W_in k ∈
          (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf :=
        fun k ↦ h' (eqvIn.symm k)
      exact hgoal
    · intro h
      have h' : ∀ k : Fin K_Λ, ψ_in W_in k ∈
          (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf := h
      have hgoal : ∀ u : NonTreeIn4D Nc Nf hNf Λ, carrierOnto L (W_in u) ∈
          (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := fun u ↦ by
        have hk := h' (eqvIn u)
        dsimp only [ψ_in, U_bgK] at hk
        rw [eqvIn.symm_apply_apply] at hk
        exact hk
      exact hgoal
  have hSin_m : MeasurableSet (regChartSetIn L hNf Λ W_bg_Λ r_sf) := by
    rw [hSin_eq]
    exact hSK_m.preimage hψ_in_c.measurable
  refine ⟨hSin_m, ?_⟩
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  let liftIn : (Fin K_Λ → H) → (Link4D Nf → H) := fun u ↦
    extendTreeOne fun w : NonTreeLink4D Nc Nf ↦
      if hw : fineBlock4D hNf w.1.1 ∈ Λ then u (eqvIn ⟨w, hw⟩)
      else carrierOnto L (W_out ⟨w, hw⟩)
  have hliftIn_c : Continuous liftIn := by
    refine continuous_pi fun e ↦ ?_
    dsimp only [liftIn]
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]; exact continuous_apply (eqvIn ⟨⟨e, he⟩, hw⟩)
      · simp_rw [dite_eq_right hw]; exact continuous_const
    · simp_rw [dite_eq_right he]; exact continuous_const
  let F_K : (Fin K_Λ → H) → ℝ := fun u ↦
    stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (liftIn u)
        (fun ℓ ↦ carrierOnto L (V ℓ)) *
      wilsonBoltzmann4D (matrixPlaq L) β (liftIn u) *
      Ψ (liftIn u)
  have hFK_raw :=
    (((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hliftIn_c).mul
      ((continuous_wilsonBoltzmann4D H hH_cont β).comp hliftIn_c)).mul
      (hΨ.comp hliftIn_c)
  have hFK_c : Continuous F_K := hFK_raw
  have hlift_onto : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      (fun e : Link4D Nf ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) =
        liftIn (ψ_in W_in) := fun W_in ↦ by
    funext e
    dsimp only [liftIn, ψ_in]
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he]
      dsimp only
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · rw [dite_eq_left hw, dite_eq_left hw, eqvIn.symm_apply_apply]
      · rw [dite_eq_right hw, dite_eq_right hw]
    · rw [dite_eq_right he, dite_eq_right he, map_one]
  have hwb_onto : ∀ U' : Link4D Nf → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U' =
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U' e)) := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) ?_)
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
  have hΦ_eq_FK : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      (regChartSetIn L hNf Λ W_bg_Λ r_sf).indicator
          (fun W_in' ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
                (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) V *
              wilsonBoltzmann4D L.carrier.wilsonPlaq β
                (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) *
              Ψ (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in' W_out) e)))
          W_in =
        S_K.indicator F_K (ψ_in W_in) := fun W_in ↦ by
    have hval : stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          Ψ (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) =
        F_K (ψ_in W_in) := by
      dsimp only [F_K]
      rw [stapledBlockKer_carrierOnto_eq L a (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V,
        hwb_onto (extendTreeOne (patchNonTree hNf Λ W_in W_out)), hlift_onto W_in]
    by_cases hm : ψ_in W_in ∈ S_K
    · have hm' : W_in ∈ regChartSetIn L hNf Λ W_bg_Λ r_sf := by
        rw [hSin_eq]; exact hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hval]
    · have hm' : W_in ∉ regChartSetIn L hNf Λ W_bg_Λ r_sf := by
        rw [hSin_eq]; exact hm
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  simp_rw [hΦ_eq_FK]
  have hsm_K : AEStronglyMeasurable (S_K.indicator F_K)
      (Measure.map ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)) := by
    rw [hψ_in_mp.map_eq]
    exact (hFK_c.measurable.indicator hSK_m).aestronglyMeasurable
  have hmap_K := integral_map (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
    hψ_in_mp.measurable.aemeasurable hsm_K
  rw [hψ_in_mp.map_eq] at hmap_K
  rw [← hmap_K, integral_indicator hSK_m]
  have hbigs2 := (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
    hFK_c hr_pos hr_lt).2
  rw [hbigs2, cubeIterIntegral_eq_boxIterIntegral_rce]
  have hlift_x : ∀ x_Λ : Fin D_Λ → ℝ,
      liftIn (fun k : Fin K_Λ ↦ U_bgK k *
        expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) =
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ) := fun x_Λ ↦ by
    funext e
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · dsimp only [liftIn, U_bgK, V_bg, W_bg]
        unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
          extendTreeOne extendTreeZero nonTreeVecToEucl patchNonTree
        rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [dite_eq_left hw, dite_eq_left hw, eqvIn.symm_apply_apply,
          coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ ⟨e, he⟩ hw]
      · rw [(hemb_ext V_bg x_Λ e hw).2]
        dsimp only [liftIn, V_bg, W_bg]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        rw [dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [dite_eq_right hw, dite_eq_right hw]
    · dsimp only [liftIn, V_bg]
      unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
        extendTreeOne extendTreeZero
      rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one]
  have hslice_in_c : ∀ k : Fin K_Λ,
      Continuous (fun x_Λ : Fin (K_Λ * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x_Λ k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_reg_c : Continuous
      (fun x_Λ : Fin D_Λ → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) :=
    continuous_regBlockFibreGroupField_x_rce L hNf Λ V_bg
  have hint1_raw :=
    (hFK_c.comp (continuous_pi fun k ↦
      (continuous_const : Continuous fun _ : Fin D_Λ → ℝ ↦ U_bgK k).mul
        ((continuous_expEucl H hCl).comp (hslice_in_c k)))).mul
      (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_jacEucl H hCl).comp (hslice_in_c k))
  have hint1_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
        ∏ k : Fin K_Λ,
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) :=
    hint1_raw
  have hint2_raw := (hΨ.comp hgrp_reg_c).mul hexpW_c
  have hint2_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      Ψ (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    hint2_raw
  have hnum_eq : boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
            ∏ k : Fin K_Λ,
              haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) =
      boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          Ψ (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    boxIterIntegral_congr_on_rce D_Λ hlt.le hint1_c hint2_c fun x_Λ hx_Λ ↦ by
      rw [exp_neg_regStapledChartNegLogDensity_on_box_rce L hNf Λ a β W_bg_Λ W_out V
        hr_pos hr_lt x_Λ hx_Λ]
      dsimp only [F_K]
      rw [hlift_x x_Λ]
      ring
  rw [hnum_eq]

/-! ## Section 2 (`RCE2`). The conditional mean on the chart event at a fixed exterior -/

/-- **`RCE2` (`mem_regNonTreeChartEvent4D_extendTreeOne_patchNonTree_iff`).** The fine
    configuration built from interior and exterior non-tree values is in root 852's chart
    event exactly when the interior values are in the chart set. -/
theorem mem_regNonTreeChartEvent4D_extendTreeOne_patchNonTree_iff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
        regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf ↔
      W_in ∈ regChartSetIn L hNf Λ W_bg_Λ r_sf := by
  have hext := (treeGaugeFixedNonTree_props G hNf).2.2.1 (patchNonTree hNf Λ W_in W_out)
  have hval : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      treeGaugeFixedNonTree hNf (extendTreeOne (patchNonTree hNf Λ W_in W_out)) u.1 =
        W_in u := by
    intro u
    rw [hext]
    unfold patchNonTree
    rw [dite_eq_left u.2]
  constructor
  · intro h
    have h' : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
        carrierOnto L (treeGaugeFixedNonTree hNf
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) u.1) ∈
          (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := h
    have hgoal : ∀ u : NonTreeIn4D Nc Nf hNf Λ, carrierOnto L (W_in u) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := fun u ↦ by
      have hu := h' u
      rw [hval u] at hu
      exact hu
    exact hgoal
  · intro h
    have h' : ∀ u : NonTreeIn4D Nc Nf hNf Λ, carrierOnto L (W_in u) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := h
    have hgoal : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
        carrierOnto L (treeGaugeFixedNonTree hNf
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) u.1) ∈
          (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
            expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf := fun u ↦ by
      rw [hval u]
      exact h' u
    exact hgoal

/-- The numerator of the region's conditional mean on the chart event, at a fixed exterior. -/
theorem regTreeGauge_chartEvent_numerator_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    {Ψ : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ) :
    (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
            (fun U ↦ Ψ (fun e ↦ carrierOnto L (U e)))
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
        boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦
            Ψ (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ)) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) := by
  have hfun : (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
            (fun U ↦ Ψ (fun e ↦ carrierOnto L (U e)))
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) =
      fun W_in ↦ (regChartSetIn L hNf Λ W_bg_Λ r_sf).indicator
        (fun W_in' ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) V *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) *
            Ψ (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in' W_out) e)))
        W_in := by
    funext W_in
    by_cases hm : W_in ∈ regChartSetIn L hNf Λ W_bg_Λ r_sf
    · have hm' := (mem_regNonTreeChartEvent4D_extendTreeOne_patchNonTree_iff L hNf Λ W_bg_Λ
        r_sf W_in W_out).2 hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
    · have hm' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
          regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := fun h ↦
        hm ((mem_regNonTreeChartEvent4D_extendTreeOne_patchNonTree_iff L hNf Λ W_bg_Λ
          r_sf W_in W_out).1 h)
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, mul_zero]
  rw [hfun]
  exact (integral_regChartSetIn_eq_boxIterIntegral L hNf Λ a β W_bg_Λ hr_pos hr_lt W_out V
    hΨ).2

/-- The conditional weight of the region's chart event at a fixed exterior. -/
def regChartBoxWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (V : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
    ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator fun _ ↦ (1 : ℝ)) V W_out

/-- **`RCE2` (`regChartBoxWeight_eq`).** The conditional weight of the chart event at a fixed
    exterior is `haarChartConst ^ K` times the box integral of `exp(-Φ)`, over the region's
    partition integral. -/
theorem regChartBoxWeight_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G) :
    regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf V W_out =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
        boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) /
        regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β V W_out := by
  have h : (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
        boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (fun x_Λ ↦ (1 : ℝ) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt W_out V
      (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
  have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ (1 : ℝ) *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) =
      fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ) := by
    funext x_Λ
    rw [one_mul]
  rw [hfun] at h
  unfold regChartBoxWeight regTreeGaugeCondExpect
  rw [h]

/-- **`RCE2` (`regTreeGaugeCondExpect_chartEvent_eq_boxWeight_mul_boxProbExpect`).** AT A
    FIXED EXTERIOR, THE REGION'S CONDITIONAL MEAN OF A PICKUP RESTRICTED TO THE CHART EVENT IS
    THE CONDITIONAL WEIGHT OF THE CHART EVENT TIMES THE BOX MEAN OF THE PICKUP UNDER THE
    REGIONAL CHART DENSITY OF ROOT 852. -/
theorem regTreeGaugeCondExpect_chartEvent_eq_boxWeight_mul_boxProbExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    {Ψ : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ) :
    regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
        ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
          fun U ↦ Ψ (fun e ↦ carrierOnto L (U e))) V W_out =
      regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf V W_out *
        boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)
          (fun x_Λ ↦ Ψ (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ x_Λ))) := by
  have hnum := regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt W_out V hΨ
  have hw := regChartBoxWeight_eq L hNf Λ a β W_bg_Λ hr_pos hr_lt W_out V
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  have hZpos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
        Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
      boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦
          Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    (hZbox_props W_out V).1
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  have hden_pos : 0 < boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    (pos_iff_pos_of_mul_pos hZpos).1 hc_pos
  rw [hw]
  unfold regTreeGaugeCondExpect
  rw [hnum]
  unfold boxProbExpect
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hden_pos.ne']

end

end Aperanton.RegionalChartIntegralAtFixedExterior4D
