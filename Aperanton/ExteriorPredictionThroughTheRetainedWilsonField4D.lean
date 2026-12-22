/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
import Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D

/-!
# Exterior prediction through the retained Wilson field

For a retained test Z the reduction in squared error is twice the
pairing with the retained mean of the original centred cube, minus the
second moment of Z. Integrating out the ignored links proves that this
quantity sees only the fine exterior. Its supremum over continuous
exterior tests is bounded by the original fine prediction energy.

In the other direction, take the posterior mean of a distant shell and
erase an entire retained ball. The relative mixing estimate controls the
error under the actual retained law. The radius erased grows up to an
exponential cap. The later shell can be at any distance beyond it.

* `exterior_prediction` gives the two comparisons on a doubled box.
* `uniform_exterior` sums their errors over arbitrary subsets of steps
  in the ultraviolet window with the energy and radius cuts of
  `comparable`. The upper comparison uses two values of a single
  retained prediction curve, independent of the original sparse event.
-/

namespace Aperanton.ExteriorPredictionThroughTheRetainedWilsonField4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D

open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D
open Aperanton.ColdWindowMacroscopicTailElimination4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.SU2StapledNormalizer4D (chi)

open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
open Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D hiding charge
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.UVMultiscalePolymerDescent4D

open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
open Aperanton.OneRungNestedSetsClassTower4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

section Channel

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {a β : ℝ} {U W : Link4D N → G₂}
  {F : (Link4D N → G₂) → ℝ} {Z : (Link4D M → G₂) → ℝ}

local notation "Ω" => (Link4D N → G₂)
local notation "Ξ" => (Link4D M → G₂)

/-! ## The retained channel on arbitrary exterior tests -/

def forward (a β : ℝ) (Z : Ξ → ℝ) (U : Ω) :=
  ∫ V, stapledBlockKer G₂ chi (a * β) U V * Z V ∂linkHaar4D G₂ M

theorem continuous_forward (a β : ℝ) (hz : Continuous Z) :
    Continuous (forward (N := N) a β Z) :=
  continuous_integral_compact (linkHaar4D G₂ M)
    (fun U V ↦ stapledBlockKer G₂ chi (a * β) U V * Z V)
    ((continuous_stapledBlockKer G₂ cont (a * β)).mul (hz.comp continuous_snd))

omit [∀ i, NeZero (N i)] in
/-- Integrate out an arbitrary set of retained links that the test ignores.
The law of every remaining link, including all 192 paths in its kernel,
is kept intact. -/
theorem forward_outside (a β : ℝ) (P : Link4D M → Prop)
    (hz : ∀ V V' : Ξ, (∀ e, ¬P e → V e = V' e) → Z V = Z V')
    (hk : ∀ e, ¬P e → ∀ v, stapledLinkKer G₂ chi (a * β) U e v =
      stapledLinkKer G₂ chi (a * β) W e v) :
    forward a β Z U = forward a β Z W := by
  classical
  let π := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D M ↦ G₂) P
  let μ : Measure (Subtype P → G₂) := Measure.pi (fun _ ↦ probHaar G₂)
  let ν : Measure ({e : Link4D M // ¬P e} → G₂) := Measure.pi (fun _ ↦ probHaar G₂)
  have hπ : MeasurePreserving π.symm (μ.prod ν) (linkHaar4D G₂ M) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D M ↦ probHaar G₂) P).symm
  let f (A : Ω) (v : Subtype P → G₂) :=
    ∏ e : Subtype P, stapledLinkKer G₂ chi (a * β) A e.val (v e)
  let g (w : {e : Link4D M // ¬P e} → G₂) :=
    (∏ e : {e : Link4D M // ¬P e}, stapledLinkKer G₂ chi (a * β) U e.val (w e)) *
      Z (π.symm (1,w))
  have hv (v : Subtype P → G₂) (w : {e : Link4D M // ¬P e} → G₂)
      (e : Subtype P) : π.symm (v,w) e.val = v e := by
    simp [π,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,e.property]
  have hw (v : Subtype P → G₂) (w : {e : Link4D M // ¬P e} → G₂)
      (e : Link4D M) (he : ¬P e) : π.symm (v,w) e = w ⟨e,he⟩ := by
    simp [π,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,he]
  have hred (A : Ω) (hA : ∀ e, ¬P e → ∀ v, stapledLinkKer G₂ chi (a * β) U e v =
      stapledLinkKer G₂ chi (a * β) A e v) :
      forward a β Z A = ∫ w, g w ∂ν := by
    have hi : ∫ v, f A v ∂μ = 1 := by
      unfold f μ
      rw [integral_fintype_prod_eq_prod (fun (e : Subtype P) (v : G₂) ↦
        stapledLinkKer G₂ chi (a * β) A e.val v)]
      exact Finset.prod_eq_one fun _ _ ↦ integral_stapledLinkKer G₂ cont _ _ _
    unfold forward
    rw [← hπ.integral_comp', ← one_mul (∫ w, g w ∂ν),← hi,← integral_prod_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun ⟨v,w⟩ ↦ ?_
    dsimp only [Function.comp_apply,stapledBlockKer,g,f]
    rw [← Fintype.prod_subtype_mul_prod_subtype P, mul_assoc,
      hz (π.symm (v,w)) (π.symm (1,w)) (fun e he ↦ (hw _ _ e he).trans (hw _ _ e he).symm)]
    congr 1
    · exact Finset.prod_congr rfl fun e _ ↦ congrArg _ (hv v w e)
    · congr 1
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [hw _ _ _ e.property, hA _ e.property]
  exact (hred U (fun _ _ _ ↦ rfl)).trans (hred W hk).symm

theorem pickup_adjoint (a β : ℝ) (hf : Continuous F) (hz : Continuous Z) :
    average (retainedWeight (M := M) a β N) (fun V ↦ pickup a β F V * Z V) =
      ymExpect4D G₂ chi β N (fun U ↦ F U * forward a β Z U) := by
  let b := fun U : Ω ↦ wilsonBoltzmann4D chi β U
  have hb : Continuous b := continuous_wilsonBoltzmann4D G₂ cont β
  let J (V : Ξ) (U : Ω) := stapledBlockKer G₂ chi (a * β) U V * (b U * F U) * Z V
  have hj : Continuous (fun p : Ξ × Ω ↦ J p.1 p.2) :=
    (((continuous_stapledBlockKer G₂ cont (a * β)).comp
      (continuous_snd.prodMk continuous_fst)).mul
        ((hb.mul hf).comp continuous_snd)).mul (hz.comp continuous_fst)
  have hi : Integrable (fun p : Ξ × Ω ↦ J p.1 p.2)
      ((linkHaar4D G₂ M).prod (linkHaar4D G₂ N)) :=
    hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk (V : Ξ) : retainedWeight a β N V * (pickup a β F V * Z V) =
      ∫ U, J V U ∂linkHaar4D G₂ N := by
    rw [← mul_assoc,pickup_eq,mul_div_cancel₀ _ (retained_positive a β V).ne']
    unfold J
    rw [integral_mul_const]
    rfl
  have hw : mass (retainedWeight (M := M) a β N) = wilsonPartition4D G₂ chi β N :=
    integral_stepStapledWeight G₂ cont (a * β) hb
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average ymExpect4D
  rw [hw]
  simp_rw [hk]
  rw [integral_integral_swap hi]
  refine congrArg (· / _) (integral_congr_ae (Eventually.of_forall fun U ↦ ?_))
  dsimp only [forward,J,b]
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun V ↦ by dsimp only; ring)

/-! ## Prediction in squared error -/

theorem average_le {g g' : Ξ → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hl : ∀ V, g V ≤ g' V) :
    average (retainedWeight (M := M) a β N) g ≤ average (retainedWeight (M := M) a β N) g' := by
  have hw : Continuous (retainedWeight (M := M) a β N) :=
    continuous_stepStapledWeight G₂ cont (a * β) (continuous_wilsonBoltzmann4D G₂ cont β)
  have hp (V : Ξ) : 0 < retainedWeight a β N V := retained_positive a β V
  exact div_le_div_of_nonneg_right (integral_mono
    (integrable_continuous_linkHaar4D G₂ (hw.mul hg))
    (integrable_continuous_linkHaar4D G₂ (hw.mul hg'))
    (fun V ↦ mul_le_mul_of_nonneg_left (hl V) (hp V).le))
      (integral_nonneg fun V ↦ (hp V).le)

theorem average_minus {g g' : Ξ → ℝ} (hg : Continuous g) (hg' : Continuous g') :
    average (retainedWeight (M := M) a β N) (fun V ↦ g V - g' V) =
      average (retainedWeight (M := M) a β N) g - average (retainedWeight (M := M) a β N) g' := by
  have hw : Continuous (retainedWeight (M := M) a β N) :=
    continuous_stepStapledWeight G₂ cont (a * β) (continuous_wilsonBoltzmann4D G₂ cont β)
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [← sub_div,← integral_sub (f := fun V ↦ retainedWeight a β N V * g V)
    (g := fun V ↦ retainedWeight a β N V * g' V) (integrable_continuous_linkHaar4D G₂ (hw.mul hg))
    (integrable_continuous_linkHaar4D G₂ (hw.mul hg'))]
  exact congrArg (· / _) (integral_congr_ae
    (Eventually.of_forall fun V ↦ mul_sub _ _ _))

theorem pickup_contraction (M : Fin 4 → ℕ) [∀ i, NeZero (M i)]
    (a β : ℝ) (hf : Continuous F) :
    average (retainedWeight (M := M) a β N) (fun V ↦ pickup a β F V ^ 2) ≤
      ymExpect4D G₂ chi β N (fun U ↦ F U ^ 2) := by
  have h : Continuous (fun U ↦ F U ^ 2) := hf.pow 2
  rw [← average_pickup M a β h]
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (U : Ω) : |F U| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB U (Set.mem_univ _)
  refine average_le ((pickup_continuous a β hf).pow 2) (pickup_continuous a β h) fun V ↦ ?_
  have hs := stepSetCondExpect_mul_sq_le G₂ cont (a * β) β (fun _ ↦ True)
    hf.measurable (h := fun _ ↦ 1) measurable_const hb (fun _ ↦ le_refl |(1 : ℝ)|) V (1 : Ω)
  simpa only [mul_one,one_pow,stepSetCondExpect_const G₂ cont,pickup] using hs

/-- Reduction of squared error furnished by an explicit retained test. -/
def score (a β : ℝ) (F : Ω → ℝ) (Z : Ξ → ℝ) :=
  average (retainedWeight (M := M) a β N)
    (fun V ↦ 2 * (pickup a β F V * Z V) - Z V ^ 2)

theorem score_eq (a β : ℝ) (hf : Continuous F) (hz : Continuous Z) :
    score a β F Z = 2 * ymExpect4D G₂ chi β N (fun U ↦ F U * forward a β Z U) -
      average (retainedWeight (M := M) a β N) (fun V ↦ Z V ^ 2) := by
  have h : Continuous (fun V ↦ 2 * (pickup a β F V * Z V)) :=
    continuous_const.mul ((pickup_continuous a β hf).mul hz)
  rw [score,average_minus h (g' := fun V ↦ Z V ^ 2) (hz.pow 2),average_times,
    pickup_adjoint _ _ hf hz]

theorem score_le (a β : ℝ) (hf : Continuous F) (hz : Continuous Z) :
    score a β F Z ≤ ymExpect4D G₂ chi β N (fun U ↦ F U ^ 2) := by
  refine le_trans ?_ (pickup_contraction M a β hf)
  have h : Continuous (fun V ↦ 2 * (pickup a β F V * Z V) - Z V ^ 2) :=
    (continuous_const.mul ((pickup_continuous a β hf).mul hz)).sub (hz.pow 2)
  exact average_le h ((pickup_continuous a β hf).pow 2)
    fun V ↦ by linarith only [sq_nonneg (pickup a β F V - Z V)]

theorem test_error {d : ℝ} (hd : 0 < d) (x y z : ℝ) :
    2 * (x * y) - y ^ 2 - d * x ^ 2 - d * y ^ 2 - (2 / d + 1) * (z - y) ^ 2 ≤
      2 * (x * z) - z ^ 2 := by
  apply le_of_mul_le_mul_left _ hd
  field_simp
  linarith only [sq_nonneg (d * x + (z - y)),sq_nonneg (d * y - (z - y))]

theorem score_lower {H : Ω → ℝ} (a β : ℝ) {d : ℝ} (hd : 0 < d) (hf : Continuous F)
    (hh : Continuous H) (hz : Continuous Z) :
    2 * pairMean M a β F H - ymExpect4D G₂ chi β N (fun U ↦ H U ^ 2) -
      d * ymExpect4D G₂ chi β N (fun U ↦ F U ^ 2) -
      d * ymExpect4D G₂ chi β N (fun U ↦ H U ^ 2) -
      (2 / d + 1) * average (retainedWeight (M := M) a β N)
        (fun V ↦ (Z V - pickup a β H V) ^ 2) ≤ score a β F Z := by
  let W := retainedWeight (M := M) a β N
  let x := pickup (M := M) a β F
  let y := pickup (M := M) a β H
  have hx : Continuous x := pickup_continuous a β hf
  have hy : Continuous y := pickup_continuous a β hh
  have h₀ : Continuous (fun V ↦ 2 * (x V * y V)) := continuous_const.mul (hx.mul hy)
  have h₁ : Continuous (fun V ↦ 2 * (x V * y V) - y V ^ 2) := h₀.sub (hy.pow 2)
  have hx' : Continuous (fun V ↦ d * x V ^ 2) := continuous_const.mul (hx.pow 2)
  have hy' : Continuous (fun V ↦ d * y V ^ 2) := continuous_const.mul (hy.pow 2)
  have he : Continuous (fun V ↦ (2 / d + 1) * (Z V - y V) ^ 2) :=
    continuous_const.mul ((hz.sub hy).pow 2)
  have h₂ : Continuous (fun V ↦ 2 * (x V * y V) - y V ^ 2 - d * x V ^ 2 - d * y V ^ 2) :=
    (h₁.sub hx').sub hy'
  have hr : Continuous (fun V ↦ 2 * (x V * Z V) - Z V ^ 2) :=
    (continuous_const.mul (hx.mul hz)).sub (hz.pow 2)
  have h : average W (fun V ↦ 2 * (x V * y V) - y V ^ 2 - d * x V ^ 2 - d * y V ^ 2 -
      (2 / d + 1) * (Z V - y V) ^ 2) ≤ score a β F Z :=
    average_le (h₂.sub he) hr (fun V ↦ test_error hd _ _ _)
  unfold W at h
  have h₁' : Continuous (fun V ↦ 2 * (x V * y V) - y V ^ 2 - d * x V ^ 2) := h₁.sub hx'
  rw [average_minus h₂ he,average_minus h₁' hy',average_minus h₁ hx',
    average_minus h₀ (g' := fun V ↦ y V ^ 2) (hy.pow 2),
    average_times,average_times,average_times,average_times] at h
  have hx₀ := pickup_contraction M a β hf
  have hy₀ := pickup_contraction M a β hh
  unfold pairMean
  unfold x y at h
  linarith only [h,hy₀,mul_le_mul_of_nonneg_left hx₀ hd.le,
    mul_le_mul_of_nonneg_left hy₀ hd.le]

end Channel

/-! ## The ball on the doubled lattice -/

variable {M : ℕ} [NeZero M] {a β : ℝ} {r I : ℕ}

def Exterior (I : ℕ) (Z : (Link4D (cube4 M) → G₂) → ℝ) :=
  ∀ V W, (∀ e, I + 2 < siteInfDist 0 e.1 → V e = W e) → Z V = Z W

def full (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  raw β (Set.univ : Set (Link4D (cube4 (2 * M)) → G₂)) r

def source (M : ℕ) [NeZero M] (β : ℝ) : (Link4D (cube4 (2 * M)) → G₂) → ℝ :=
  centredSource chi β Set.univ (plaqCubeCellField chi 0)

theorem continuous_source (M : ℕ) [NeZero M] (β : ℝ) :
    Continuous (source M β) :=
  (continuous_plaqCubeCellField cont 0).sub continuous_const

theorem fine_support (a β : ℝ) {Z : (Link4D (cube4 M) → G₂) → ℝ}
    (he : Exterior I Z) (hr : r ≤ 2 * I + 1)
    (U W : (Link4D (cube4 (2 * M)) → G₂)) (hc : ∀ e, ¬ballLinkPred (2 * M) r 0 e → U e = W e) :
    forward a β Z U = forward a β Z W := by
  refine forward_outside a β (fun e ↦ siteInfDist 0 e.1 ≤ I + 2)
    (fun V V' h ↦ he V V' fun e h' ↦ h e (not_le.mpr h')) ?_
  intro e hfar v
  have hag (f : Link4D (cube4 (2 * M)))
      (hf : fineBlock4D (doubled M) f.1 = e.1 ∨
        fineBlock4D (doubled M) f.1 = shiftSite4D e.1 e.2) : U f = W f := by
    apply hc f
    intro hin
    change siteInfDist 0 f.1 ≤ r at hin
    have h₀ : fineBlock4D (doubled M) 0 = 0 := by
      funext i
      change ((((0 : ZMod (2 * M)).val / 2 : ℕ) : ZMod M)) = 0
      simp
    have h := siteInfDist_fineBlock4D_le_half_add_one (doubled M) 0 f.1
    rw [h₀] at h
    apply hfar
    rcases hf with hf|hf
    · rw [hf] at h
      omega
    rw [hf] at h
    have h₁ : siteInfDist (shiftSite4D e.1 e.2) e.1 ≤ 1 := by
      rw [siteInfDist_symm]
      exact siteInfDist_shiftSite4D_le_one _ _
    exact (siteInfDist_triangle 0 (shiftSite4D e.1 e.2) e.1).trans (by omega)
  have ha := stapledLinkAct_congr_of_twoBlocks (doubled M) chi (a * β) e hag
  unfold stapledLinkKer stapledLinkNorm
  simp_rw [ha]

/-- With an exterior test one can take the source on the actual fine
cube or replace it by any inner projected mean. -/
theorem score_external (a β : ℝ) {Z : (Link4D (cube4 M) → G₂) → ℝ}
    (hz : Continuous Z) (he : Exterior I Z)
    (hr : r ≤ 2 * I + 1) :
    score a β (source M β) Z = score a β (shell (2 * M) β r) Z := by
  have hp := continuous_source M β
  rw [score_eq a β hp hz,score_eq a β (shell_continuous _ _ _) hz]
  have h := ymExpect4D_mul_ballCondExpect_eq G₂ cont β 0
    (continuous_forward a β hz) hp (fine_support a β he hr)
  have hs (U : (Link4D (cube4 (2 * M)) → G₂)) : ballCondExpect G₂ chi β (2 * M) r 0 (source M β) U =
      shell (2 * M) β r U := (univ_project β r _ U).symm
  simp_rw [hs, mul_comm (forward a β Z _)] at h
  rw [h]

theorem score_bound (a β : ℝ) {Z : (Link4D (cube4 M) → G₂) → ℝ}
    (hz : Continuous Z) (he : Exterior I Z)
    (hr : r ≤ 2 * I + 1) : score a β (source M β) Z ≤ full M β r := by
  rw [score_external a β hz he hr]
  exact (score_le a β (shell_continuous _ _ _) hz).trans_eq (raw_full _ _ _)

/-! ## Best exterior prediction and an explicit test -/

def scores (M : ℕ) [NeZero M] (a β : ℝ) (I : ℕ) : Set ℝ :=
  {x | ∃ Z : (Link4D (cube4 M) → G₂) → ℝ, Continuous Z ∧ Exterior I Z ∧
    x = score a β (source M β) Z}

def coarse (M : ℕ) [NeZero M] (a β : ℝ) (I : ℕ) : ℝ :=
  sSup (scores M a β I)

theorem zero_mem (M : ℕ) [NeZero M] (a β : ℝ) (I : ℕ) : 0 ∈ scores M a β I := by
  refine ⟨fun _ ↦ 0,continuous_const,fun _ _ _ ↦ rfl,?_⟩
  simp [score,LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average]

theorem scores_bdd (M : ℕ) [NeZero M] (a β : ℝ) (I : ℕ) : BddAbove (scores M a β I) := by
  refine ⟨full M β (2 * I + 1),?_⟩
  rintro _ ⟨Z,hz,he,rfl⟩
  exact score_bound a β hz he le_rfl

theorem coarse_nonneg (M : ℕ) [NeZero M] (a β : ℝ) (I : ℕ) : 0 ≤ coarse M a β I :=
  le_csSup (scores_bdd M a β I) (zero_mem M a β I)

theorem score_le_coarse (a β : ℝ) {Z : (Link4D (cube4 M) → G₂) → ℝ}
    (hz : Continuous Z) (he : Exterior I Z) :
    score a β (source M β) Z ≤ coarse M a β I :=
  le_csSup (scores_bdd M a β I) ⟨Z,hz,he,rfl⟩

theorem coarse_anti (M : ℕ) [NeZero M] (a β : ℝ) : Antitone (coarse M a β) := by
  intro i j hij
  apply csSup_le ⟨_,zero_mem M a β j⟩
  rintro _ ⟨Z,hz,he,rfl⟩
  exact score_le_coarse a β hz fun V W hw ↦ he V W fun e h ↦ hw e (by omega)

theorem coarse_le_full (M : ℕ) [NeZero M] (a β : ℝ) (hr : r ≤ 2 * I + 1) :
    coarse M a β I ≤ full M β r := by
  apply csSup_le ⟨_,zero_mem M a β I⟩
  rintro _ ⟨Z,hz,he,rfl⟩
  exact score_bound a β hz he hr

def witness (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) (V : (Link4D (cube4 M) → G₂)) :=
  pickup a β (shell (2 * M) β (2 * r)) (eraseInside 0 (I + 2) V)

theorem continuous_witness (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) :
    Continuous (witness M a β I r) :=
  (pickup_continuous a β (shell_continuous _ _ _)).comp (continuous_erase _ _)

theorem exterior_witness (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) :
    Exterior I (witness M a β I r) := by
  intro V W h
  unfold witness
  rw [erase_congr _ h]

/-! ## The size of the retained exterior

The radius cap here concerns only the interior being erased. The fine
observable can be arbitrarily far away. -/

def span (δ β : ℝ) (r : ℕ) := min (Real.sqrt r) (Real.exp (δ * β))

def rings (δ β : ℝ) (r : ℕ) := 2 * gains 1024 (span δ β r)

def cut (D B : ℕ) (L δ β : ℝ) (r : ℕ) :=
  let J := rings δ β r
  ⌊span δ β r ^ 2⌋₊ - (reach D B (width L β J) J + 1)

theorem span_properties (D B : ℕ) {δ L : ℝ} (hd : 0 < δ) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ β : ℝ in atTop, ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      let I := cut D B L δ β r
      let J := rings δ β r
      2 ≤ r ∧ count β r < J ∧ (J : ℝ) + 1 ≤ Real.exp (2 * δ * β) ∧
      (I : ℝ) ≤ (β * ((J : ℝ) + 1)) ^ 2 ∧
      2 * (I + reach D B (width L β J) J) + 1 ≤ 2 * r ∧
      inner β r ≤ 2 * I + 1 ∧ ⌊span δ β r ^ 2⌋₊ ≤ 2 * I + 1 := by
  obtain ⟨d,hd',H⟩ := reach_room D B (by norm_num : (0 : ℝ) < 1024) hL
  obtain ⟨X,hX⟩ := eventually_atTop.mp (H.and ((log_small hd').and (eventually_ge_atTop 4)))
  refine ⟨d,hd',?_⟩
  have ht : Tendsto (fun β : ℝ ↦ Real.exp (δ * β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)
  filter_upwards [log_small hd', log_small hd, eventually_ge_atTop X, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 2051),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (d * X))] with β hl hδ hx hb he hh
  intro r hr I J
  let x := span δ β r
  have h₀ : β ≤ Real.exp (δ * β) := by
    have := Real.exp_le_exp.mpr hδ
    rwa [Real.exp_log (by linarith)] at this
  have h₁ : X ≤ x := le_min (le_of_mul_le_mul_left (hh.trans hr) hd') (hx.trans h₀)
  obtain ⟨hf,hlog,h₄⟩ := hX x h₁
  have h₂ : x ≤ Real.sqrt r := min_le_left _ _
  have h₃ : x ^ 2 ≤ r :=
    (pow_le_pow_left₀ (by linarith) h₂ 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have h₅ : Real.log β ≤ d * x := by
    unfold x span
    rcases le_total (Real.sqrt r) (Real.exp (δ * β)) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact hl.trans (mul_le_mul_of_nonneg_left h₀ hd'.le)
  have hp : 0 < x := by linarith
  have hw : width L β J ≤ width L (max β x) J := by
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hw' : Real.log (max β x) ≤ d * x := by
    rcases le_total β x with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hs : 4 * reach D B (width L β J) J ≤ ⌊x ^ 2⌋₊ := by
    apply Nat.le_floor
    have ht' : reach D B (width L β J) J ≤ reach D B (width L (max β x) J) J :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht') (by norm_num))
      (hf (max β x) (le_max_right _ _) hw')
  have hx₀ : 16 ≤ ⌊x ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have hx₁ : ⌊x ^ 2⌋₊ ≤ r := Nat.floor_le_of_le h₃
  have hi : ⌊x ^ 2⌋₊ ≤ 2 * I + 1 := by
    change _ ≤ 2 * (⌊x ^ 2⌋₊ - (reach D B (width L β J) J + 1)) + 1
    omega
  have ha : inner β r ≤ ⌊x ^ 2⌋₊ := by
    unfold FirstRetainedContributionToTheWilsonShellGains4D.inner
    split_ifs with h
    · apply Nat.le_floor
      have hs' : Real.sqrt r ≤ β :=
        (Real.sqrt_le_iff).mpr ⟨by linarith,h⟩
      rw [show x = Real.sqrt r from min_eq_left (hs'.trans h₀),Real.sq_sqrt (by positivity)]
    · omega
  have hg : 1 ≤ gains 1024 x := Nat.ceil_pos.mpr (by positivity)
  have hc : count β r ≤ gains 1024 x :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (min_le_min le_rfl h₀) (by norm_num))
  refine ⟨by omega,show count β r < 2 * gains 1024 x by omega,?_,?_,?_,ha.trans hi,hi⟩
  · have he' : 2051 ≤ Real.exp (δ * β) := he
    have hj : (J : ℝ) + 1 ≤ 2051 * x := by
      rw [show (2051 : ℝ) = 2 * 1024 + 3 by norm_num]
      exact gains_le (by norm_num) (by linarith : 1 ≤ x)
    rw [show 2 * δ * β = δ * β + δ * β by ring,Real.exp_add]
    exact hj.trans (mul_le_mul he' (min_le_right _ _) hp.le (Real.exp_pos _).le)
  · have hl' : x ≤ (J : ℝ) + 1 := by
      change x ≤ (↑(2 * gains 1024 x : ℕ) : ℝ) + 1
      unfold gains
      push_cast
      linarith [Nat.le_ceil (1024 * x)]
    have ht' : I ≤ ⌊x ^ 2⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr ht').trans ((Nat.floor_le (sq_nonneg _)).trans
      (pow_le_pow_left₀ hp.le (hl'.trans (le_mul_of_one_le_left (by positivity) hb)) 2))
  · change 2 * (⌊x ^ 2⌋₊ - (reach D B (width L β J) J + 1) +
      reach D B (width L β J) J) + 1 ≤ 2 * r
    omega

/-- Test the conditional mean of the original cube against a function
that ignores every retained link in the indicated ball. -/
def response (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) :=
  average (retainedWeight (M := cube4 M) a β (cube4 (2 * M))) (fun V ↦
    pickup a β (source M β) V * witness M a β I r V)

def err (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) :=
  average (retainedWeight (M := cube4 M) a β (cube4 (2 * M))) (fun V ↦
    (witness M a β I r V - pickup a β (shell (2 * M) β (2 * r)) V) ^ 2)

theorem response_inner (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ)
    (hi : inner β r ≤ 2 * I + 1) :
    response M a β I r =
      average (retainedWeight (M := cube4 M) a β (cube4 (2 * M))) (fun V ↦
        pickup a β (shell (2 * M) β (inner β r)) V * witness M a β I r V) := by
  have hz := continuous_witness M a β I r
  have h := score_external a β hz (exterior_witness _ _ _ _ _) hi
  rw [score_eq a β (continuous_source M β) hz,score_eq a β (shell_continuous _ _ _) hz] at h
  rw [response,pickup_adjoint _ _ (continuous_source _ _) hz,
    pickup_adjoint _ _ (shell_continuous _ _ _) hz]
  linarith only [h]

theorem response_difference (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ)
    (hi : inner β r ≤ 2 * I + 1) {t : ℝ} (ht : 0 < t) :
    |response M a β I r - paired M a β r| ≤
      t * full M β (inner β r) + 1 / t * err M a β I r := by
  let W := retainedWeight (M := cube4 M) a β (cube4 (2 * M))
  let F := shell (2 * M) β (inner β r)
  let x := pickup (M := cube4 M) a β F
  let y := pickup (M := cube4 M) a β (shell (2 * M) β (2 * r))
  let z := witness M a β I r
  have hf : Continuous F := shell_continuous _ _ _
  have hx : Continuous x := pickup_continuous a β hf
  have hy : Continuous y := pickup_continuous a β (shell_continuous _ _ _)
  have hz : Continuous z := continuous_witness _ _ _ _ _
  have hz' : Continuous (fun V ↦ x V * z V) := hx.mul hz
  have hy' : Continuous (fun V ↦ x V * y V) := hx.mul hy
  have h₁ : Continuous (fun V ↦ t * x V ^ 2) := continuous_const.mul (hx.pow 2)
  have h₂ : Continuous (fun V ↦ -(1 / t) * (z V - y V) ^ 2) :=
    continuous_const.mul ((hz.sub hy).pow 2)
  have hm : average W (fun V ↦ x V ^ 2) ≤ full M β (inner β r) :=
    (pickup_contraction _ a β hf).trans_eq (raw_full _ _ _)
  have hu : average W (fun V ↦ x V * z V - x V * y V) ≤
      average W (fun V ↦ t * x V ^ 2 - -(1 / t) * (z V - y V) ^ 2) := by
    refine average_le (hz'.sub hy') (h₁.sub h₂) fun V ↦ ?_
    apply le_of_mul_le_mul_left _ ht
    field_simp
    linarith only [sq_nonneg (t * x V - (z V - y V)),sq_nonneg (t * x V),
      sq_nonneg (z V - y V)]
  have hl : average W (fun V ↦ x V * y V - x V * z V) ≤
      average W (fun V ↦ t * x V ^ 2 - -(1 / t) * (z V - y V) ^ 2) := by
    refine average_le (hy'.sub hz') (h₁.sub h₂) fun V ↦ ?_
    apply le_of_mul_le_mul_left _ ht
    field_simp
    linarith only [sq_nonneg (t * x V + (z V - y V)),sq_nonneg (t * x V),
      sq_nonneg (z V - y V)]
  unfold W at hu hl hm
  rw [average_minus hz' hy',average_minus h₁ h₂,average_times,average_times] at hu
  rw [average_minus hy' hz',average_minus h₁ h₂,average_times,average_times] at hl
  rw [response_inner M a β I r hi]
  unfold paired pairMean err
  unfold x y z F at hu hl
  unfold x F at hm
  exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left hm ht.le],
    by linarith only [hu,mul_le_mul_of_nonneg_left hm ht.le]⟩

/-- Keep the relative cost of the discarded event even after dividing
by the mixing factor. -/
theorem small_ratio {J r : ℕ} (hb : 1 ≤ β) (hj : count β r ≤ J) :
    let t := (1 / 2 : ℝ) ^ count β r
    0 < t ∧ t ≤ 1 ∧ (8 * (1 / 2 : ℝ) ^ J) ^ 2 ≤ 64 * t ^ 2 ∧
      Real.exp (-(4096 * β)) ≤ t * Real.exp (-(514 * β)) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hg : (↑(count β r) : ℝ) ≤ 1024 * β + 1 := by
    have h := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 1024 * min (Real.sqrt r) β)
    unfold count gains
    linarith [min_le_right (Real.sqrt r) β]
  have hp : Real.exp (-(2048 * β)) ≤ t := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) ht,Real.log_exp]
    unfold t
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
    linarith only [hg,hb,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (count β r)),Nat.cast_nonneg (α := ℝ) (count β r)]
  refine ⟨ht,ht',?_,?_⟩
  · have hh : (1 / 2 : ℝ) ^ J ≤ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    rw [mul_pow]
    norm_num
    exact pow_le_pow_left₀ (by positivity) hh 2
  · apply le_trans _ (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith

theorem erase_charge {J r : ℕ} {v E : ℝ} (hb : 1 ≤ β) (hj : count β r ≤ J)
    (hv : 0 ≤ v)
    (he : E ≤ (8 * (1 / 2 : ℝ) ^ J) ^ 2 * v + 16 * Real.exp (-(4096 * β))) :
    let t := (1 / 2 : ℝ) ^ count β r
    1 / t * E ≤ 64 * t * v + 16 * Real.exp (-(514 * β)) ∧
    (2 / t + 1) * E ≤ 192 * t * v + 48 * Real.exp (-(514 * β)) := by
  intro t
  obtain ⟨ht,ht',hs,hs'⟩ := small_ratio hb hj
  have h : E ≤ t * (64 * t * v + 16 * Real.exp (-(514 * β))) := by
    change (8 * (1 / 2 : ℝ) ^ J) ^ 2 ≤ 64 * t ^ 2 at hs
    change Real.exp (-(4096 * β)) ≤ t * Real.exp (-(514 * β)) at hs'
    linarith only [he,mul_le_mul_of_nonneg_right hs hv,hs']
  have ht₀ : 0 < t := ht
  constructor
  · rw [one_div,inv_mul_le_iff₀ ht₀]
    exact h
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / t + 1)).trans ?_
    rw [← mul_assoc,add_mul,div_mul_cancel₀ _ ht₀.ne',one_mul]
    have hq : 2 + t ≤ 3 := by linarith only [show t ≤ 1 from ht']
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by ring)

theorem compare (M : ℕ) [NeZero M] (a : ℝ) {J : ℕ}
    (hb : 1 ≤ β) (hr : 1 ≤ r) (hi : inner β r ≤ 2 * I + 1) (hj : count β r ≤ J)
    (hp : |full M β (2 * r) - paired M a β r| ≤
      2 / (r : ℝ) ^ 2 * full M β r + 16 * Real.exp (-(514 * β)))
    (he : err M a β I r ≤ (8 * (1 / 2 : ℝ) ^ J) ^ 2 * full M β (2 * r) +
      16 * Real.exp (-(4096 * β))) :
    |full M β (2 * r) - response M a β I r| ≤
      130 / (r : ℝ) ^ 2 * full M β r + 544 * Real.exp (-(514 * β)) ∧
    full M β (2 * r) ≤ score a β (source M β) (witness M a β I r) +
      390 / (r : ℝ) ^ 2 * full M β r + 1624 * Real.exp (-(514 * β)) := by
  let t := (1 / 2 : ℝ) ^ count β r
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 ≤ full M β (2 * r) := raw_nonneg β MeasurableSet.univ _
  have hm : 0 ≤ full M β (inner β r) := raw_nonneg β MeasurableSet.univ _
  obtain ⟨he₁,he₂⟩ := erase_charge hb hj hn he
  change 1 / t * _ ≤ 64 * t * _ + _ at he₁
  change (2 / t + 1) * _ ≤ 192 * t * _ + _ at he₂
  have ha := count_cost (2 * M) (zero_le_one.trans hb) hr
  change t * (full M β (inner β r) + full M β (2 * r)) ≤
    2 / (r : ℝ) ^ 2 * full M β r + 8 * Real.exp (-(514 * β)) at ha
  constructor
  · have h := abs_le.mp (response_difference M a β I r hi ht)
    have hp' := abs_le.mp hp
    rw [show 130 / (r : ℝ) ^ 2 = 65 * (2 / (r : ℝ) ^ 2) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [h.1,h.2,hp'.1,hp'.2,he₁,ha,mul_nonneg ht.le hm]
  · have h := score_lower a β ht (shell_continuous (2 * M) β (inner β r))
      (shell_continuous (2 * M) β (2 * r)) (continuous_witness M a β I r)
    rw [raw_full,raw_full,← score_external a β
      (continuous_witness M a β I r) (exterior_witness _ _ _ _ _) hi] at h
    change 2 * paired M a β r - full M β (2 * r) - t * full M β (inner β r) -
      t * full M β (2 * r) - (2 / t + 1) * err M a β I r ≤ _ at h
    rw [show 390 / (r : ℝ) ^ 2 = 195 * (2 / (r : ℝ) ^ 2) by ring]
    linarith only [h,(abs_le.mp hp).2,he₂,ha,mul_nonneg ht.le hm]

/-- The retained exterior captures the full fine shell up to a multiple
of the preceding energy and an exponentially small additive error.
All comparison functions on the right see the retained field only. -/
theorem exterior_prediction (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) (ρ : ℝ) :
    ∃ δ d : ℝ, ∃ D B : ℕ, ∃ L : ℝ, 0 < δ ∧ 0 < d ∧ 0 < L ∧
    ∀ᶠ β : ℝ in atTop, ∀ (M : ℕ) [NeZero M],
      (∃ m : ℕ, M = 2 * m) → β ≤ ↑(2 * M : ℕ) →
      (Fintype.card (Site4D (cube4 M)) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      let I := cut D B L δ β r
      ⌊span δ β r ^ 2⌋₊ ≤ 2 * I + 1 ∧
      |full M β (2 * r) - response M a β I r| ≤
        130 / (r : ℝ) ^ 2 * full M β r + 544 * Real.exp (-(514 * β)) ∧
      full M β (2 * r) ≤ coarse M a β I +
        390 / (r : ℝ) ^ 2 * full M β r + 1624 * Real.exp (-(514 * β)) ∧
      coarse M a β I ≤ full M β (2 * I + 1) := by
  obtain ⟨δ,L,D,hδ,hL,_,H⟩ := wilson_erase ha ha'
  obtain ⟨B,hB⟩ := H ρ 4096
  obtain ⟨d₁,hd₁,h₁⟩ := span_properties D B (half_pos hδ) hL
  obtain ⟨d₂,hd₂,h₂⟩ := full_pair ha ha' ρ
  refine ⟨δ / 2,min d₁ d₂,D,B,L,half_pos hδ,lt_min hd₁ hd₂,hL,?_⟩
  filter_upwards [hB,h₁,h₂,eventually_ge_atTop 1] with β hβ hs hp hb
  intro M _ hm hN hv r hr I
  have h₁' := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  have h₂' := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨hr',hj,hδ',hi,hc,hn,hm'⟩ := hs r h₁'
  have hpair := hp M hm hN hv r h₂'
  obtain ⟨m,hm⟩ := hm
  let J := rings (δ / 2) β r - 1
  have hJ : J + 1 = rings (δ / 2) β r := Nat.sub_add_cancel (by omega)
  rw [two_mul,add_halves,← hJ] at hδ'
  rw [← hJ] at hi hc
  have hh := hβ (doubled M) (cube4 m) (fun _ ↦ hm) (fun _ ↦ hN) hv 0 J hδ' I hi
    (ballLinkPred (2 * M) (2 * r) 0) (patch_contains M hc)
    (shell (2 * M) β (2 * r)) (shell_continuous _ _ _) (shell_bound β _)
    (shell_patch β (2 * r))
  rw [raw_full,show (2 * (2 : ℝ)) ^ 2 = 16 by norm_num] at hh
  obtain ⟨h₃,h₄⟩ := compare M a hb (by omega : 1 ≤ r) hn
    (by omega : count β r ≤ J) hpair hh
  refine ⟨hm',h₃,h₄.trans ?_,coarse_le_full M a β le_rfl⟩
  exact add_le_add (add_le_add
    (score_le_coarse a β (continuous_witness M a β I r) (exterior_witness M a β I r)) le_rfl) le_rfl

/-! ## Summed error for the original shell losses -/

def lower (M : ℕ) [NeZero M] (a β : ℝ) (r : ℕ) :=
  max (Real.exp (-(512 * β))) (coarse M a β (r / 2) - 4 * Real.exp (-(514 * β)))

theorem charge_upper {c x y z w t : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (hx : w ≤ x)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hy : y ≤ z + t * x) :
    charge c x y ≤ charge c w z + c * t := by
  have hx' := hw.trans_le hx
  have h : c * z / x ≤ c * z / w :=
    div_le_div_of_nonneg_left (mul_nonneg hc hz) hw hx
  unfold charge
  rw [sub_div,div_self hx'.ne',sub_div,div_self hw.ne']
  refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hc ht)) ?_
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hc) hx'.le
  rw [mul_add,← mul_assoc,add_div,mul_div_cancel_right₀ _ hx'.ne'] at hh
  exact le_trans (by linarith only [hh,h] : _ ≤ c * z / w - 1 + c * t)
    (add_le_add (le_max_right _ _) le_rfl)

/-- Both errors are measured in the units of the sum. The second one
is the excess over the ratio of two optimal retained predictions. -/
def extra (M : ℕ) [NeZero M] (a β : ℝ) (I r : ℕ) (c x y : ℝ) :=
  max |charge c x y - charge c x (response M a β I r)|
    (charge c x y - charge c (lower M a β r) (coarse M a β I))

theorem extra_bound (M : ℕ) [NeZero M] (a β : ℝ) {I r : ℕ}
    {S : Set (Link4D (cube4 (2 * M)) → G₂)} (hS : IsOpen S) (hp : 0 < prob chi β S)
    (hr : 1 ≤ r) (hq : prob chi β Sᶜ ≤ Real.exp (-(514 * β)))
    (hx : Real.exp (-(512 * β)) ≤ amount β S r)
    (hu : |full M β (2 * r) - response M a β I r| ≤
      130 / (r : ℝ) ^ 2 * full M β r + 544 * Real.exp (-(514 * β)))
    (hv : full M β (2 * r) ≤ coarse M a β I +
      390 / (r : ℝ) ^ 2 * full M β r + 1624 * Real.exp (-(514 * β)))
    {c : ℝ} (hc : 0 ≤ c) :
    extra M a β I r c (amount β S r) (amount β S (2 * r)) ≤
      c * (200 * (2 / (r : ℝ) ^ 2 + 28 * Real.exp (-(2 * β)))) := by
  let x := amount β S r
  let y := amount β S (2 * r)
  let t := 200 * (2 / (r : ℝ) ^ 2 + 28 * Real.exp (-(2 * β)))
  have h₁ : full M β r - x ≤ 4 * Real.exp (-(514 * β)) :=
    (abs_le.mp (raw_excision β hS hp hr)).2.trans (by gcongr)
  have h₂ : |full M β (2 * r) - y| ≤ 4 * Real.exp (-(514 * β)) :=
    (raw_excision β hS hp (show 0 < 2 * r by omega)).trans (by gcongr)
  have hl : lower M a β r ≤ x :=
    max_le hx (by linarith only [h₁,coarse_le_full M a β (show r ≤ 2 * (r / 2) + 1 by omega)])
  have h₀ : 0 < x := (Real.exp_pos _).trans_le hx
  have hd : 2 / (r : ℝ) ^ 2 ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast hr))
  have h₃ : Real.exp (-(514 * β)) ≤ Real.exp (-(2 * β)) * x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have h₄ : 2 / (r : ℝ) ^ 2 * full M β r ≤
      2 / (r : ℝ) ^ 2 * x + 8 * Real.exp (-(514 * β)) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 / (r : ℝ) ^ 2),
      mul_le_mul_of_nonneg_right hd (Real.exp_pos (-(514 * β))).le]
  have h₅ : 0 ≤ 2 / (r : ℝ) ^ 2 * x := by positivity
  have h₆ := Real.exp_pos (-(514 * β))
  apply max_le
  · refine charge_change hc h₀ ?_
    rw [show 130 / (r : ℝ) ^ 2 = 65 * (2 / (r : ℝ) ^ 2) by ring] at hu
    change |y - response M a β I r| ≤ t * x
    unfold t
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,h₃,h₄,h₅,h₆]
  · apply sub_le_iff_le_add'.mpr
    refine charge_upper hc ((Real.exp_pos _).trans_le (le_max_left _ _)) hl
      (coarse_nonneg M a β I) (by positivity) ?_
    rw [show 390 / (r : ℝ) ^ 2 = 195 * (2 / (r : ℝ) ^ 2) by ring] at hv
    change y ≤ coarse M a β I + t * x
    unfold t
    linarith only [hv,(abs_le.mp h₂).1,h₃,h₄,h₅,h₆]

def direct (M : ℕ) [NeZero M] (ε a : ℝ) (b : ℕ → ℝ) (j R k I : ℕ) :=
  charge (factor b j k) (amount (b j) (targetSet M ε j R) (2 ^ k))
    (response (halfSide M j) a (b j) I (2 ^ k))

/-- The upper comparison depends on the retained prediction curve only.
In particular, it is independent of the sparse event and its radius. -/
def envelope (M : ℕ) [NeZero M] (a : ℝ) (b : ℕ → ℝ) (j k I : ℕ) :=
  charge (factor b j k) (lower (halfSide M j) a (b j) (2 ^ k))
    (coarse (halfSide M j) a (b j) I)

def excess (M : ℕ) [NeZero M] (ε a : ℝ) (b : ℕ → ℝ) (j R k I : ℕ) :=
  max |loss (row M ε b j R) k - direct M ε a b j R k I|
    (loss (row M ε b j R) k - envelope M a b j k I)

theorem exterior_step (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∃ δ d : ℝ, ∃ I : ℕ → ℕ → ℕ, 0 < δ ∧ 0 < d ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
      2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ k : ℕ, comparable M ε d (b j) j R k →
      ⌊span δ (b j) (2 ^ k) ^ 2⌋₊ ≤ 2 * I j k + 1 ∧
      excess M ε a b j R k (I j k) ≤
        256 * (20 * A) ^ 2 * 200 * (2 / ((2 : ℝ) ^ k) ^ 2 + 28 * Real.exp (-(2 * b j))) := by
  obtain ⟨δ,d,D,B,L,hδ,hd,_,H⟩ := exterior_prediction ha ha' 161
  let I (j k : ℕ) := cut D B L δ (b j) (2 ^ k)
  have hp (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono hv (grows (slope_pos F₂))
  refine ⟨δ,d,I,hδ,hd,?_⟩
  filter_upwards [sparse_tail M he, target_mass M he, ht.eventually H,
    ht.eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A),
    eventually_ge_atTop 1] with j hq hm hh hM hj hj'
  intro R hR k hk
  have hsize : b j ≤ ↑(2 * halfSide M j : ℕ) := by
    refine (hu j).trans (le_trans ?_ (half_side M j))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hk' : Real.log (b j) ≤ d * Real.sqrt (↑(2 ^ k : ℕ) : ℝ) := by
    push_cast
    exact hk.1
  obtain ⟨hi,hr,hc,_⟩ := hh (halfSide M j) (half_even M hj') hsize
    ((half_volume M j).trans (total_volume M (hv j) hM)) (2 ^ k) hk'
  have hs : 0 < prob chi (b j) (targetSet M ε j R) :=
    lt_of_lt_of_le (by norm_num) (hm _ (hv j) R hR)
  have ht' : prob chi (b j) (targetSet M ε j R)ᶜ ≤ Real.exp (-(514 * b j)) :=
    (hq _ (hv j) R hR).trans (Real.exp_le_exp.mpr (by linarith only [hp j]))
  have h := extra_bound (halfSide M j) a (b j) (target_open M ε j R) hs
    (show 1 ≤ 2 ^ k from one_le_pow₀ (by decide)) ht' hk.2 hr hc (factor_nonneg b j k)
  refine ⟨hi,?_⟩
  rw [excess,loss_eq M ε hp j R k hs]
  refine h.trans ?_
  push_cast
  rw [mul_assoc (256 * (20 * A) ^ 2)]
  exact mul_le_mul_of_nonneg_right (factor_bound hA hl hu j k) (by positivity)

/-- Uniform summed error. For the original losses there is both an
absolute-error formula with the explicit test, and an upper bound using
only the envelope. The same choice of interiors works for every target
radius, every subset of steps and every requested tolerance. -/
theorem uniform_exterior (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    (ht : Tendsto δ atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ α d : ℝ, ∃ I : ℕ → ℕ → ℕ, 0 < α ∧ 0 < d ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ j : ℕ in atTop,
      ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ A : Finset ℕ, A ⊆ Finset.range n →
      (∀ k ∈ A, comparable M ε d (b j) j R k) →
      (∀ k ∈ A, ⌊span α (b j) (2 ^ k) ^ 2⌋₊ ≤ 2 * I j k + 1) ∧
      (∑ k ∈ A, |loss (row M ε b j R) k - direct M ε a b j R k (I j k)|) ≤ τ ∧
      (∑ k ∈ A, loss (row M ε b j R) k) ≤
        (∑ k ∈ A, envelope M a b j k (I j k)) + τ := by
  intro b
  obtain ⟨C,hC,hu⟩ := linear_cap hb hδ ht
  have hl := schedule_lower hb hδ
  obtain ⟨α,d,I,hα,hd,H⟩ := exterior_step M he ha ha' hC hl hu
  let K := 256 * (20 * C) ^ 2 * 200
  have hK : 0 ≤ K := by unfold K; positivity
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  have ht' : Tendsto b atTop atTop := tendsto_atTop_mono hv (grows (slope_pos F₂))
  refine ⟨α,d,I,hα,hd,fun τ hτ ↦ ?_⟩
  filter_upwards [H,horizon_length M hℓ δuv,
    ht'.eventually (eventually_ge_atTop (2240 * K / τ)),
    ht'.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (d * (8 * K / τ))))] with j hj hh h₁ h₂
  intro R hr n hn A hA hi
  have hp : 0 < b j := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl j)
  have hx := sum_share hK hd hτ h₂ h₁ hp (hh _ (hv j) n hn)
    (fun k ↦ excess M ε a b j R k (I j k)) A hA
    (fun k hk ↦ (hi k hk).1) (fun k hk ↦ (hj R hr k (hi k hk)).2)
  refine ⟨fun k hk ↦ (hj R hr k (hi k hk)).1,?_,?_⟩
  · exact le_trans (Finset.sum_le_sum fun k _ ↦ le_max_left _ _) hx
  · rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum fun k _ ↦ le_max_right _ _) hx

end
end Aperanton.ExteriorPredictionThroughTheRetainedWilsonField4D
