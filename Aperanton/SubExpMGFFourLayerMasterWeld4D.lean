/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.PeterWeylFiniteCenterCore

/-!
# Sub-Exponential & Joint-Weibull MGF Four-Layer Master Weld, Bobkov-Ledoux & `SDSM3` Bridges
  (`Aperanton.SubExpMGFFourLayerMasterWeld4D`, `Clay §9 / §9A / §9B`, `MGFW1`–`MGFW4`)

Preregistered strictly before code & compile in:
  `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, §9
  (commit `e03e03ce5a`, `MINUS=0`), §9A (commit `aa1aafde88`, `MINUS=0`), & §9B `[U-5]`
  UV-capped collar amendment (commit `90ba0b501c`, `MINUS=0`).

Retires uniform sup-norm `hcov_good`/`hosc_good` (`#395`, `[W1-2]`), single-site linear MGF
for composite dimensions `fullChanDim4D α = 4 L ≥ 8` (`[W1-3]`/`[W1-4]`/`[R2-M1]`), and
hard-coded frozen `t = 1` mean `μ_1` (`[W1-5]`) across Layers 2A, 3A, and 3B:
- `MGFW1` (`subexp_mgf_of_twoSided_subgaussian_mgf`, `bobkov_ledoux_poincare_subexp_mgf`,
  `faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF`,
  `faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF`): two-sided
  sub-Gaussian & classical Bobkov-Ledoux Poincare-to-MGF bridges (`W = 0`) + `#395`-sound
  Layer-2A replacements accepting either `USAA3b` rigid-annulus `hmgf` or `Covariant §45 SDSM3`
  stopping-domain `stopCondCentred` `hmgf_stop`.
- `MGFW2` (`mcJointWeibull_shell_and_e0prime_of_annulus_mgf`,
  `subExpMGF_cover_to_quotient_schwinger_and_shell_growth`,
  `layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope`): cures `[W1-3]+[W1-4]+[R2-M1]`
  via multi-site Weibull product majorization (`u^L ≤ L^L exp u`, `WJMC1`) + `UCOL1b` + `ROB4a`,
  yielding `(n!)^2` shell & factored `(E0')` bounds for ALL `fullChanDim4D α = 4 L ≥ 4` without
  single-site Holder `(n L)!` or single-site linear `d_α ≥ 8` MGF.
- `MGFW3` (`CoverSubExpMGFLayer2AHyp`, `Layer3BSubExpMGFWardOPEHyp`,
  `subExpMGF_fourLayer_clayComplete4D`, `subExpMGF_allSimple_clayStatements4D`): `#395`- &
  `[W1-2]`..`[W1-5]`-clean end-to-end 4-layer master weld into `GroundedYangMills4D`,
  `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`, and
  `ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D`.
- `MGFW4` (`gaussian_subExpMGF_vs_supNorm_goodEvent_refutation_4d`): zero-open-hypothesis
  formalization of `#395` Counterexample 2 (1D Gaussian: `hmgf` holds uniformly for all `R ≥ 1`
  while every sup-norm + exp-tail good-event pair fails), `[W1-3]` higher-power `L ≥ 2`
  exponent divergence (`WJMC2`), and concrete `SU2Group` `linkHaar4D` MGF anchor.

## What this file does not prove (Law 51)

The closing theorem `subExpMGF_fourLayer_clayComplete4D` is conditional. Its hypotheses, by
name: `hcold_sc` (a cold box at every step of the faithful two-loop schedule on the cover),
`hlayer2A_sc` (the bundle `CoverSubExpMGFLayer2AHyp`: `hmgf` or `hmgf_stop`, `hlf`,
`hmid_tendsto`, `hcoarse_af`, the four-point lower bound), `hlayer3A_transfer` and `hlayer3B`
(the bundle `Layer3BSubExpMGFWardOPEHyp`; among its conjuncts are an exponential clustering
bound at the rate `Δ_full` for the multi-channel forms, the limits that state `SO(4)`
covariance and the Ward identity, the excited-channel witnesses and the bounds on the
operator-product remainder). None of these is proved in this file.

Changed 2026-11-28 (section 9C of the stake page). Before this date the excited-channel block
of `MGFW2c` (`hSpec_witnesses`) and of the bundle was asked of every mixed system over the
limit, and `hlayer3B` asked the bundle of every family `S` with the limit laws. The first form
is refuted by a degenerate system, so the hypotheses of `MGFW2c` could not all hold and
`MGFW3a` could not be applied. The block is now asked only of a mixed family that is a limit
of the lattice channel functionals along `ν₀ ∘ μ` (`IsQuotientMixedLatticeLimitAlong`), and
`hlayer3B` is `Layer3BSubExpMGFAtLatticeLimitHyp`: the bundle, with `ν₀` as a parameter, under
the premises that the call site in `MGFW3a` holds. No hypothesis is proved by this change.

Changed 2026-11-28 (sections 9H and 9I of the stake page). The tower of `MGFW2c` and of the
bundle is `mcMixCenteredRenormTower4D`, which keeps the curvature mixing of the base tower
(before: `mcFullyCenteredRenormTower4D`, which sets it to zero); `MGFW2c` takes the index
symmetries of that mixing (`hMix_symm`) and the bundle has them as one more conjunct. Each is
at least as general as before. No hypothesis is proved by this change.

Changed 2026-11-28 (section 9P of the stake page). The exponent of the remainder of the
operator-product clause is `E_ope.M K_ord`, with `E_ope : OPERemainderExponent4D` an implicit
argument of `MGFW2c` and a datum of the bundle (before: `K_ord - 5`; the doubt is section 9N).
At `E_ope = linearOPERemainderExponent4D` every statement is the former one. No hypothesis of
a route is proved by this change.

Changed 2026-11-28 (section 9M of the stake page). The exponent that pairs the scale of a cover
field with its moment bound is a per-channel datum `p_uv` of `MGFW2a`, `MGFW2b`, `MGFW2c` and
of the bundle (before: the canonical dimension `fullChanDim4D`, an exact power with no room
for a logarithm; the doubt is section 9K). The mixed system is built with `p_chan := p_uv`.
At `p_uv = fullChanDim4D` every statement is the former one. No hypothesis of a route is
proved by this change.

Changed 2026-11-28 (section 9J of the stake page). The bound `B_raw` of the raw cover fields
may depend on the level (before: one bound for all levels), under one new hypothesis: it grows
more slowly than every exponential of the inverse spacing (`hB_sub`; in the bundle, one more
conjunct). The proof of `MGFW2a` pays the growth with half of its large-field rate. A bound
that does not depend on the level satisfies the new hypothesis
(`const_le_exp_div_twoLoopSpacing_eventually`), and so does one that grows like a power of
the inverse spacing (`const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually`). No hypothesis
of a route is proved by this change.

Changed 2026-11-29 (section 9W of the stake page). The clustering clause `hgapE_full` of
`MGFW2b`, `MGFW2c` and of the bundle asks constants that are bounded, up to the error, by the
larger of `K_mesh x` and the variance of the member (before: constants that converge to
`K_mesh x`); the former clause gives the present one (`mcGapClause_of_former`), and the weld's
one use is `mcGapE_along_subsequence`. `Layer3BSubExpMGFAtLatticeLimitHyp` has one more
premise, `m ≤ K m` at every level: `MGFW3a` takes the larger of its number of doublings and
the level. Each hypothesis is implied by the former one. No hypothesis of a route is proved by
this change.

`W = 0` on classical Bobkov-Ledoux concentration, sub-Gaussian & Weibull
exponential inequalities, Gaussian integration, and algebraic schedule reindexing. This module
does NOT unconditionally prove cover Form B (`hcold_sc` / `(UNB)`), does NOT prove curved 4D
Yang-Mills scalar `hmgf` / `hlf` or multi-channel joint Weibull MGF, does NOT prove Layer-3A
`hsite_diff_ge2`, and does NOT prove `hmid_tendsto`, `hcoarse_af`, `hUrsell4_lb_sc`, `SO(4)`
covariance, Ward identity, excited-channel witnesses, or OPE remainder. Zero `§62.41(2)`
unconstrained `∀ Φ` window-Poincare hypotheses are used. `(UNB)` is not proved. `52.8(2)` and
`52.8(3)` (`52.5`) are not proved. `CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional
continuum Yang-Mills mass gap is not proved. Zero proof holes, zero custom postulates, zero
kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4D

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-! ## Section 1 (`MGFW1`). Sub-Gaussian, Bobkov-Ledoux & `SDSM3` `stopCondCentred` Layer 2A -/

/-- **`MGFW1a` (`subexp_mgf_of_twoSided_subgaussian_mgf`):**
    Two-sided sub-Gaussian MGF bounds on a measurable event `G` at scale `σ = c₀ / R^d`
    (`Pass 120 KAT A0-A2` variance scaling) yield the exact sub-exponential MGF bound
    `∫_G exp(((max 1 c₀)⁻¹ * R^d) * |X|) dμ ≤ 2 * M_sg`. -/
theorem subexp_mgf_of_twoSided_subgaussian_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G)
    (X : Ω → ℝ) (hX : Measurable X)
    {c₀ M_sg : ℝ} (hc₀ : 0 < c₀) (d R : ℕ) (_hR : 1 ≤ R)
    (hpos_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (((R : ℝ) ^ d / c₀) * X ω)) ω) μ)
    (hneg_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (-(((R : ℝ) ^ d / c₀) * X ω))) ω) μ)
    (hpos_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (((R : ℝ) ^ d / c₀) * X ω)) ω ∂μ ≤ M_sg)
    (hneg_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (-(((R : ℝ) ^ d / c₀) * X ω))) ω ∂μ ≤ M_sg) :
    ∫ ω, G.indicator
        (fun ω ↦ Real.exp (((max 1 c₀)⁻¹ * (R : ℝ) ^ d) * |X ω|)) ω ∂μ ≤ 2 * M_sg := by
  set lam₀ : ℝ := (R : ℝ) ^ d / c₀
  set lam₁ : ℝ := (max 1 c₀)⁻¹ * (R : ℝ) ^ d
  have hmax_pos : 0 < max (1 : ℝ) c₀ := lt_of_lt_of_le hc₀ (le_max_right 1 c₀)
  have hinv_le : (max (1 : ℝ) c₀)⁻¹ ≤ c₀⁻¹ :=
    (inv_le_inv₀ hmax_pos hc₀).mpr (le_max_right 1 c₀)
  have hRd_nn : (0 : ℝ) ≤ (R : ℝ) ^ d := by positivity
  have hlam_le : lam₁ ≤ lam₀ := by
    dsimp only [lam₁, lam₀]
    rw [div_eq_mul_inv, mul_comm ((R : ℝ) ^ d) c₀⁻¹]
    exact mul_le_mul_of_nonneg_right hinv_le hRd_nn
  have hpt : ∀ ω : Ω,
      G.indicator (fun ω ↦ Real.exp (lam₁ * |X ω|)) ω ≤
        G.indicator (fun ω ↦ Real.exp (lam₀ * X ω)) ω +
          G.indicator (fun ω ↦ Real.exp (-(lam₀ * X ω))) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have h1 : Real.exp (lam₁ * |X ω|) ≤ Real.exp (lam₀ * |X ω|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_le (abs_nonneg (X ω)))
      have h2 : Real.exp (lam₀ * |X ω|) ≤
          Real.exp (lam₀ * X ω) + Real.exp (-(lam₀ * X ω)) := by
        rcases le_or_gt 0 (X ω) with hx | hx
        · rw [abs_of_nonneg hx]
          linarith [Real.exp_pos (-(lam₀ * X ω))]
        · rw [abs_of_neg hx, mul_neg]
          linarith [Real.exp_pos (lam₀ * X ω)]
      exact h1.trans h2
    · simp only [Set.indicator_of_notMem hω, add_zero, le_rfl]
  have hmeas_lhs : Measurable (fun ω ↦ G.indicator (fun ω ↦ Real.exp (lam₁ * |X ω|)) ω) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hX.abs)).indicator hG
  have hnn_lhs : ∀ ω : Ω, 0 ≤ G.indicator (fun ω ↦ Real.exp (lam₁ * |X ω|)) ω := fun ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
    · simp only [Set.indicator_of_notMem hω, le_rfl]
  have hint_lhs : Integrable (fun ω ↦ G.indicator (fun ω ↦ Real.exp (lam₁ * |X ω|)) ω) μ := by
    refine (hpos_int.add hneg_int).mono' hmeas_lhs.aestronglyMeasurable (Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn_lhs ω)]
    exact hpt ω
  have hint_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (lam₁ * |X ω|)) ω ∂μ ≤
        ∫ ω, (G.indicator (fun ω ↦ Real.exp (lam₀ * X ω)) ω +
          G.indicator (fun ω ↦ Real.exp (-(lam₀ * X ω))) ω) ∂μ :=
    integral_mono hint_lhs (hpos_int.add hneg_int) hpt
  rw [integral_add hpos_int hneg_int] at hint_le
  linarith [hpos_le, hneg_le]

private lemma inv_one_sub_le_exp_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 ≤ (1 - u) * Real.exp (2 * u) := by
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith
  have h1u : 0 ≤ 1 - u := by linarith
  have hmul : (1 - u) * (1 + 2 * u) ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left hexp h1u
  nlinarith

private lemma exp_le_one_add_add_two_sq {y : ℝ} (hy : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + y + 2 * y ^ 2 := by
  have h1y : 0 < 1 - y := by linarith
  have hneg : 1 - y ≤ Real.exp (-y) := by
    have h := Real.add_one_le_exp (-y)
    linarith
  have hprod : (1 - y) * Real.exp y ≤ 1 := by
    have hmul : (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_right hneg (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact hmul
  have hpoly : 1 ≤ (1 - y) * (1 + y + 2 * y ^ 2) := by
    have hsq : 0 ≤ y ^ 2 * (1 - 2 * y) := mul_nonneg (sq_nonneg y) (by linarith)
    nlinarith
  have hmul_le : (1 - y) * Real.exp y ≤ (1 - y) * (1 + y + 2 * y ^ 2) := hprod.trans hpoly
  exact le_of_mul_le_mul_left hmul_le h1y

private lemma integrable_exp_mul_of_bdd
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) {B : ℝ} (hY_bdd : ∀ ω : Ω, |Y ω| ≤ B) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * Y ω)) μ := by
  refine (integrable_const (Real.exp (|s| * B))).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hle : s * Y ω ≤ |s| * B := by
    calc s * Y ω ≤ |s * Y ω| := le_abs_self _
      _ = |s| * |Y ω| := abs_mul s (Y ω)
      _ ≤ |s| * B := mul_le_mul_of_nonneg_left (hY_bdd ω) (abs_nonneg s)
  exact Real.exp_le_exp.mpr hle

private lemma bobkov_ledoux_one_sided
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    {B v : ℝ} (hB : 0 ≤ B) (hY_bdd : ∀ ω : Ω, |Y ω| ≤ B) (hv : 0 < v)
    (hpoinc : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      (∫ ω, Real.exp (s * Y ω) ∂μ) - (∫ ω, Real.exp ((s / 2) * Y ω) ∂μ) ^ 2 ≤
        (v / 4) * s ^ 2 * (∫ ω, Real.exp (s * Y ω) ∂μ))
    {s : ℝ} (hs0 : 0 ≤ s) (hs_le : s ≤ (Real.sqrt v)⁻¹) :
    ∫ ω, Real.exp (s * (Y ω - ∫ ω', Y ω' ∂μ)) ∂μ ≤ Real.exp (v * s ^ 2) := by
  set M : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (t * Y ω) ∂μ
  set mY : ℝ := ∫ ω, Y ω ∂μ
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun t ↦
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hY_int : Integrable Y μ :=
    (integrable_const B).mono' hY_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd ω)
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ (Real.sqrt v)⁻¹ →
      M t ≤ Real.exp ((v / 2) * t ^ 2) * (M (t / 2)) ^ 2 := by
    intro t ht0 ht_le
    set u : ℝ := (v / 4) * t ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have ht_sq : t ^ 2 ≤ v⁻¹ := by
      have h1 : t ^ 2 ≤ ((Real.sqrt v)⁻¹) ^ 2 := by nlinarith
      rw [inv_pow, Real.sq_sqrt hv.le] at h1
      exact h1
    have hu_le : u ≤ 1 / 2 := by
      have h1 : v * t ^ 2 ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht_sq hv.le
        rw [mul_inv_cancel₀ hv.ne'] at hmul
        exact hmul
      dsimp only [u]
      linarith
    have hp := hpoinc t ht0 ht_le
    have hsub : (1 - u) * M t ≤ (M (t / 2)) ^ 2 := by
      dsimp only [u, M] at hp ⊢
      linarith
    have hexp_ge : 1 ≤ (1 - u) * Real.exp (2 * u) := inv_one_sub_le_exp_two_mul hu0 hu_le
    have hmul_le :
        (1 - u) * Real.exp (2 * u) * M t ≤ Real.exp (2 * u) * (M (t / 2)) ^ 2 := by
      have h1 : Real.exp (2 * u) * ((1 - u) * M t) ≤ Real.exp (2 * u) * (M (t / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      linarith
    have hM_le : M t ≤ (1 - u) * Real.exp (2 * u) * M t := by
      have h1 := mul_le_mul_of_nonneg_right hexp_ge (hM_nn t)
      rwa [one_mul] at h1
    have h2u : 2 * u = (v / 2) * t ^ 2 := by dsimp only [u]; ring
    have hcomb := hM_le.trans hmul_le
    rwa [h2u] at hcomb
  have hiter : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ (Real.sqrt v)⁻¹ →
      M t ≤ Real.exp (v * t ^ 2 * (1 - (1 / 2 : ℝ) ^ k)) *
        (M (t / (2 : ℝ) ^ k)) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
        intro t _ _
        simp
    | succ k ih =>
        intro t ht0 ht_le
        have hst := hstep t ht0 ht_le
        have ht2_0 : 0 ≤ t / 2 := by linarith
        have ht2_le : t / 2 ≤ (Real.sqrt v)⁻¹ := by linarith
        have hih := ih (t / 2) ht2_0 ht2_le
        have hsq : (M (t / 2)) ^ 2 ≤
            (Real.exp (v * (t / 2) ^ 2 * (1 - (1 / 2 : ℝ) ^ k)) *
              (M (t / 2 / (2 : ℝ) ^ k)) ^ (2 ^ k)) ^ 2 := by
          have hnn : 0 ≤ M (t / 2) := hM_nn (t / 2)
          nlinarith
        have hdiv : t / 2 / (2 : ℝ) ^ k = t / (2 : ℝ) ^ (k + 1) := by
          rw [div_div, pow_succ, mul_comm ((2 : ℝ) ^ k) 2]
        have hpow : ((M (t / (2 : ℝ) ^ (k + 1))) ^ (2 ^ k)) ^ 2 =
            (M (t / (2 : ℝ) ^ (k + 1))) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul]
          exact congrArg (M (t / (2 : ℝ) ^ (k + 1)) ^ ·) (pow_succ 2 k).symm
        rw [hdiv, mul_pow, hpow, ← Real.exp_nat_mul] at hsq
        have hcomb : M t ≤
            Real.exp ((v / 2) * t ^ 2) *
              (Real.exp ((2 : ℕ) * (v * (t / 2) ^ 2 * (1 - (1 / 2 : ℝ) ^ k))) *
                (M (t / (2 : ℝ) ^ (k + 1))) ^ (2 ^ (k + 1))) :=
          hst.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
        rw [← mul_assoc, ← Real.exp_add] at hcomb
        have hexp_eq :
            (v / 2) * t ^ 2 + (2 : ℕ) * (v * (t / 2) ^ 2 * (1 - (1 / 2 : ℝ) ^ k)) =
              v * t ^ 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          push_cast
          rw [pow_succ]
          ring
        rw [hexp_eq] at hcomb
        exact hcomb
  have hhalf_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ k : ℕ in atTop, (s / (2 : ℝ) ^ k) * B ≤ 1 / 2 := by
    have ht0 : Tendsto (fun k : ℕ ↦ (s * B) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      have h := hhalf_tend.const_mul (s * B)
      rwa [mul_zero] at h
    have hev := ht0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    refine hev.mono fun k hk ↦ ?_
    have heq : (s / (2 : ℝ) ^ k) * B = (s * B) * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]
      ring
    rwa [heq]
  have hev_bound : ∀ᶠ k : ℕ in atTop,
      M s ≤ Real.exp (s * mY + v * s ^ 2 + 2 * s ^ 2 * B ^ 2 * (1 / 2 : ℝ) ^ k) := by
    refine hsmall.mono fun k hk ↦ ?_
    have hbase := hiter k s hs0 hs_le
    set sk : ℝ := s / (2 : ℝ) ^ k
    have hsk0 : 0 ≤ sk := div_nonneg hs0 (by positivity)
    have hpt : ∀ ω : Ω, Real.exp (sk * Y ω) ≤ 1 + sk * Y ω + 2 * sk ^ 2 * B ^ 2 := by
      intro ω
      have hy_abs : |sk * Y ω| ≤ sk * B := by
        rw [abs_mul, abs_of_nonneg hsk0]
        exact mul_le_mul_of_nonneg_left (hY_bdd ω) hsk0
      have hy_le : sk * Y ω ≤ 1 / 2 := (le_abs_self _).trans (hy_abs.trans hk)
      have h1 := exp_le_one_add_add_two_sq hy_le
      have hsq : (sk * Y ω) ^ 2 ≤ sk ^ 2 * B ^ 2 := by
        rw [mul_pow]
        have hYsq : (Y ω) ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hY_bdd ω)
        exact mul_le_mul_of_nonneg_left hYsq (sq_nonneg sk)
      linarith
    have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
    have h2_int : Integrable (fun ω : Ω ↦ sk * Y ω) μ := hY_int.const_mul sk
    have h3_int : Integrable (fun _ : Ω ↦ 2 * sk ^ 2 * B ^ 2) μ :=
      integrable_const (2 * sk ^ 2 * B ^ 2)
    have h12_int : Integrable (fun ω : Ω ↦ 1 + sk * Y ω) μ := h1_int.add h2_int
    have hint_rhs : Integrable (fun ω ↦ 1 + sk * Y ω + 2 * sk ^ 2 * B ^ 2) μ :=
      h12_int.add h3_int
    have hMsk_le : M sk ≤ 1 + sk * mY + 2 * sk ^ 2 * B ^ 2 := by
      have hmono := integral_mono (integrable_exp_mul_of_bdd μ Y hY_meas hY_bdd sk) hint_rhs hpt
      rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
          integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul]
        at hmono
      exact hmono
    have hMsk_exp : M sk ≤ Real.exp (sk * mY + 2 * sk ^ 2 * B ^ 2) :=
      hMsk_le.trans (by
        have h := Real.add_one_le_exp (sk * mY + 2 * sk ^ 2 * B ^ 2)
        linarith)
    have hpow_le : (M sk) ^ (2 ^ k) ≤
        Real.exp ((2 ^ k : ℕ) * (sk * mY + 2 * sk ^ 2 * B ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (hM_nn sk) hMsk_exp (2 ^ k)
    have hcomb := hbase.trans (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    rw [← Real.exp_add] at hcomb
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    have hexp_le :
        v * s ^ 2 * (1 - (1 / 2 : ℝ) ^ k) + (2 ^ k : ℕ) * (sk * mY + 2 * sk ^ 2 * B ^ 2) ≤
          s * mY + v * s ^ 2 + 2 * s ^ 2 * B ^ 2 * (1 / 2 : ℝ) ^ k := by
      have hterm1 : v * s ^ 2 * (1 - (1 / 2 : ℝ) ^ k) ≤ v * s ^ 2 := by
        have hnn : 0 ≤ v * s ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
        linarith
      have hterm2 :
          ((2 ^ k : ℕ) : ℝ) * (sk * mY + 2 * sk ^ 2 * B ^ 2) =
            s * mY + 2 * s ^ 2 * B ^ 2 * (1 / 2 : ℝ) ^ k := by
        dsimp only [sk]
        push_cast
        rw [one_div, inv_pow, div_eq_mul_inv, mul_pow, mul_add]
        have hc1 : (2 : ℝ) ^ k * (s * ((2 : ℝ) ^ k)⁻¹ * mY) = s * mY := by
          calc (2 : ℝ) ^ k * (s * ((2 : ℝ) ^ k)⁻¹ * mY)
              = ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) * (s * mY) := by ring
            _ = 1 * (s * mY) := by rw [mul_inv_cancel₀ h2k_ne]
            _ = s * mY := one_mul _
        have hc2 : (2 : ℝ) ^ k * (2 * (s ^ 2 * (((2 : ℝ) ^ k)⁻¹) ^ 2) * B ^ 2) =
            2 * s ^ 2 * B ^ 2 * ((2 : ℝ) ^ k)⁻¹ := by
          calc (2 : ℝ) ^ k * (2 * (s ^ 2 * (((2 : ℝ) ^ k)⁻¹) ^ 2) * B ^ 2)
              = ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) *
                  (2 * s ^ 2 * B ^ 2 * ((2 : ℝ) ^ k)⁻¹) := by ring
            _ = 1 * (2 * s ^ 2 * B ^ 2 * ((2 : ℝ) ^ k)⁻¹) := by rw [mul_inv_cancel₀ h2k_ne]
            _ = 2 * s ^ 2 * B ^ 2 * ((2 : ℝ) ^ k)⁻¹ := one_mul _
        rw [hc1, hc2]
      linarith
    exact hcomb.trans (Real.exp_le_exp.mpr hexp_le)
  have hlim :
      Tendsto (fun k : ℕ ↦ Real.exp (s * mY + v * s ^ 2 + 2 * s ^ 2 * B ^ 2 * (1 / 2 : ℝ) ^ k))
        atTop (𝓝 (Real.exp (s * mY + v * s ^ 2))) := by
    have harg :
        Tendsto (fun k : ℕ ↦ s * mY + v * s ^ 2 + 2 * s ^ 2 * B ^ 2 * (1 / 2 : ℝ) ^ k)
          atTop (𝓝 (s * mY + v * s ^ 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2 * s ^ 2 * B ^ 2) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        have h := hhalf_tend.const_mul (2 * s ^ 2 * B ^ 2)
        rwa [mul_zero] at h
      have h1 := h0.const_add (s * mY + v * s ^ 2)
      rwa [add_zero] at h1
    exact (Real.continuous_exp.tendsto _).comp harg
  have hMs_le : M s ≤ Real.exp (s * mY + v * s ^ 2) :=
    ge_of_tendsto hlim hev_bound
  have hpull :
      ∫ ω, Real.exp (s * (Y ω - mY)) ∂μ = Real.exp (-(s * mY)) * M s := by
    have hfun : (fun ω : Ω ↦ Real.exp (s * (Y ω - mY))) =
        fun ω ↦ Real.exp (-(s * mY)) * Real.exp (s * Y ω) := by
      funext ω
      rw [← Real.exp_add]
      congr 1; ring
    rw [hfun, integral_const_mul]
  rw [hpull]
  have hmul := mul_le_mul_of_nonneg_left hMs_le (Real.exp_pos (-(s * mY))).le
  rw [← Real.exp_add] at hmul
  have hsimp : -(s * mY) + (s * mY + v * s ^ 2) = v * s ^ 2 := by ring
  rwa [hsimp] at hmul

/-- **`MGFW1b` (`bobkov_ledoux_poincare_subexp_mgf`):**
    Classical Bobkov-Ledoux (1997) dyadic concentration from a Poincare inequality (`W = 0`):
    for any probability measure `μ`, bounded measurable observable `|X| ≤ B`, and variance
    constant `v > 0`, if `exp(± s X / 2)` satisfies the exponential-test Poincare inequality
    `Var_μ(exp(± s X / 2)) ≤ (v / 4) * s² * E_μ[exp(± s X)]` for all `0 ≤ s ≤ (√v)⁻¹`, then
    `X - E_μ[X]` satisfies both two-sided sub-Gaussian MGF bounds `≤ exp(v s²)` on `[0, (√v)⁻¹]`
    and the sub-exponential MGF bound `E_μ[exp((√v)⁻¹ |X - E_μ[X]|)] ≤ 2 * exp 1`. -/
theorem bobkov_ledoux_poincare_subexp_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX_meas : Measurable X)
    {B v : ℝ} (hB : 0 ≤ B) (hX_bdd : ∀ ω : Ω, |X ω| ≤ B) (hv : 0 < v)
    (hpoinc_pos : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      (∫ ω, Real.exp (s * X ω) ∂μ) - (∫ ω, Real.exp ((s / 2) * X ω) ∂μ) ^ 2 ≤
        (v / 4) * s ^ 2 * (∫ ω, Real.exp (s * X ω) ∂μ))
    (hpoinc_neg : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      (∫ ω, Real.exp (-(s * X ω)) ∂μ) - (∫ ω, Real.exp (-((s / 2) * X ω)) ∂μ) ^ 2 ≤
        (v / 4) * s ^ 2 * (∫ ω, Real.exp (-(s * X ω)) ∂μ)) :
    let mX : ℝ := ∫ ω, X ω ∂μ
    (∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      ∫ ω, Real.exp (s * (X ω - mX)) ∂μ ≤ Real.exp (v * s ^ 2)) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      ∫ ω, Real.exp (-(s * (X ω - mX))) ∂μ ≤ Real.exp (v * s ^ 2)) ∧
    ∫ ω, Real.exp ((Real.sqrt v)⁻¹ * |X ω - mX|) ∂μ ≤ 2 * Real.exp 1 := by
  intro mX
  have hpos : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      ∫ ω, Real.exp (s * (X ω - mX)) ∂μ ≤ Real.exp (v * s ^ 2) :=
    fun s hs0 hs_le ↦ bobkov_ledoux_one_sided μ X hX_meas hB hX_bdd hv hpoinc_pos hs0 hs_le
  have hneg : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      ∫ ω, Real.exp (-(s * (X ω - mX))) ∂μ ≤ Real.exp (v * s ^ 2) := by
    intro s hs0 hs_le
    have hY_meas : Measurable (fun ω ↦ -X ω) := hX_meas.neg
    have hY_bdd : ∀ ω : Ω, |-X ω| ≤ B := fun ω ↦ by rw [abs_neg]; exact hX_bdd ω
    have hpoinc_Y : ∀ t : ℝ, 0 ≤ t → t ≤ (Real.sqrt v)⁻¹ →
        (∫ ω, Real.exp (t * (-X ω)) ∂μ) - (∫ ω, Real.exp ((t / 2) * (-X ω)) ∂μ) ^ 2 ≤
          (v / 4) * t ^ 2 * (∫ ω, Real.exp (t * (-X ω)) ∂μ) := by
      intro t ht0 ht_le
      have h1 : (fun ω ↦ Real.exp (t * (-X ω))) = fun ω ↦ Real.exp (-(t * X ω)) := by
        funext ω; rw [mul_neg]
      have h2 : (fun ω ↦ Real.exp ((t / 2) * (-X ω))) = fun ω ↦ Real.exp (-((t / 2) * X ω)) := by
        funext ω; rw [mul_neg]
      rw [h1, h2]
      exact hpoinc_neg t ht0 ht_le
    have hres := bobkov_ledoux_one_sided μ (fun ω ↦ -X ω) hY_meas hB hY_bdd hv hpoinc_Y hs0 hs_le
    have hmean : (∫ ω', -X ω' ∂μ) = -mX := integral_neg X
    rw [hmean] at hres
    have hfun : (fun ω ↦ Real.exp (s * (-X ω - -mX))) =
        fun ω ↦ Real.exp (-(s * (X ω - mX))) := by
      funext ω; congr 1; ring
    rwa [hfun] at hres
  refine ⟨hpos, hneg, ?_⟩
  set s₀ : ℝ := (Real.sqrt v)⁻¹
  have hs₀_pos : 0 < s₀ := inv_pos.mpr (Real.sqrt_pos.mpr hv)
  have hvs : v * s₀ ^ 2 = 1 := by
    dsimp only [s₀]
    rw [inv_pow, Real.sq_sqrt hv.le, mul_inv_cancel₀ hv.ne']
  have hp1 : ∫ ω, Real.exp (s₀ * (X ω - mX)) ∂μ ≤ Real.exp 1 := by
    have h := hpos s₀ hs₀_pos.le le_rfl
    rwa [hvs] at h
  have hn1 : ∫ ω, Real.exp (-(s₀ * (X ω - mX))) ∂μ ≤ Real.exp 1 := by
    have h := hneg s₀ hs₀_pos.le le_rfl
    rwa [hvs] at h
  have hXsub_bdd : ∀ ω : Ω, |X ω - mX| ≤ B + |mX| := fun ω ↦
    (abs_sub (X ω) mX).trans (add_le_add (hX_bdd ω) le_rfl)
  have hint_p : Integrable (fun ω ↦ Real.exp (s₀ * (X ω - mX))) μ :=
    integrable_exp_mul_of_bdd μ (fun ω ↦ X ω - mX) (hX_meas.sub measurable_const) hXsub_bdd s₀
  have hint_n : Integrable (fun ω ↦ Real.exp (-(s₀ * (X ω - mX)))) μ := by
    have hfun : (fun ω ↦ Real.exp (-(s₀ * (X ω - mX)))) =
        fun ω ↦ Real.exp ((-s₀) * (X ω - mX)) := by
      funext ω; rw [neg_mul]
    rw [hfun]
    exact integrable_exp_mul_of_bdd μ (fun ω ↦ X ω - mX) (hX_meas.sub measurable_const)
      hXsub_bdd (-s₀)
  have hpt : ∀ ω : Ω, Real.exp (s₀ * |X ω - mX|) ≤
      Real.exp (s₀ * (X ω - mX)) + Real.exp (-(s₀ * (X ω - mX))) := by
    intro ω
    rcases le_or_gt 0 (X ω - mX) with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(s₀ * (X ω - mX)))]
    · rw [abs_of_neg hx, mul_neg]; linarith [Real.exp_pos (s₀ * (X ω - mX))]
  have hint_sum : Integrable
      (fun ω ↦ Real.exp (s₀ * (X ω - mX)) + Real.exp (-(s₀ * (X ω - mX)))) μ :=
    hint_p.add hint_n
  have hint_abs : Integrable (fun ω ↦ Real.exp (s₀ * |X ω - mX|)) μ := by
    refine hint_sum.mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hX_meas.sub measurable_const).abs)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt ω
  have hle := integral_mono hint_abs hint_sum hpt
  rw [integral_add hint_p hint_n] at hle
  linarith [hp1, hn1]

/-- **`MGFW1c` (`faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF`):**
    `#395`-sound replacement for `#590 UCSB3b`: retires uniform sup-norm `hcov_good` in favor of
    `USAA3b`'s scalar sub-exponential MGF `hmgf` + `hlf`. -/
theorem faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann₀ M_mgf C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_tendsto : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let C_ann := M_mgf * C_ann₀
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    1 ≤ C_ann ∧ 1 ≤ C_lin ∧ 0 < c_AF_sc ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    (∀ (m : ℕ) (g : SignedPerm4) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k (toOrthogonal g) F) =
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F) := by
  intro C_ann C_lin c_AF_sc Z_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁_pos).1
  have hs1 : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ F_sc.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep u
  obtain ⟨hC_ann_ge1, hann_uv⟩ :=
    hann_uv_of_subexp_mgf_and_largeField_event G_sc (continuous_charPlaq G_sc F_sc.rep)
      habs hs1 (twoLoopTorusSide M₁ K) F_sc.hc_R_pos hC₀ hM_mgf
      (twoLoopSpacing ℓ_conf M₁) β_sc G_good hG_meas hmgf hlf
  obtain ⟨hC_lin_ge1, hoff_lin, _hoff_sq⟩ :=
    faithful_hoffB_of_subexp_annulus_and_largeField F_sc hℓ hC₀ hM_mgf huv_pos huv_le1
      hK_top β_sc G_good hG_meas hmgf hlf
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hC_lin_ge1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨ho4_zero, hrot⟩ :=
    midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot F_sc hℓ β_sc K hK_top hoff_shell
      hmid_tendsto
  obtain ⟨hc_AF_pos, hLat_af, s₀, c_uv, v₀, hc_uv, hv₀, _huv_prop, hv_floor⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L_sc F_sc hℓ K β_sc aSeq s₁ hcoarse_af
  refine ⟨hC_ann_ge1, hC_lin_ge1, hc_AF_pos, hann_uv, hoff_lin, ho4_zero, hrot, hLat_af,
    ⟨s₀, c_uv, v₀, hc_uv, hv₀, hv_floor⟩, fun m g k F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    (L := twoLoopTorusSide M₁ K m) hc_conj hc_inv (β_sc m) (ha_pos m)
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc (Z_F m) g k F

private lemma prod_fin_le_sum_pow {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 ≤ a i) :
    (∏ i : Fin k, a i) ≤ ∑ i : Fin k, (a i) ^ k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ a hne
  have hprod : (∏ i : Fin k, a i) ≤ (a i₀) ^ k := by
    calc (∏ i : Fin k, a i)
        ≤ ∏ _i : Fin k, a i₀ :=
          Finset.prod_le_prod₀ (fun i _ ↦ ha i) (fun i _ ↦ hi₀ i (mem_univ i))
      _ = (a i₀) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (a i₀) ^ k ≤ ∑ i : Fin k, (a i) ^ k :=
    Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) k) (mem_univ i₀)
  exact hprod.trans hsum

private lemma eventually_uvAnnulusRadius_bounds {ℓ_conf δ : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] :
    ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let R_m := uvAnnulusRadius δ a_m
      1 ≤ R_m ∧
      (R_m : ℝ) * a_m ≤ δ / 16 ∧
      δ / (24 * a_m) ≤ (R_m : ℝ) ∧
      ((R_m : ℝ)⁻¹) ≤ 24 * (a_m / δ) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hdiv_top : Tendsto (fun m : ℕ ↦ δ / (16 * twoLoopSpacing ℓ_conf M₁ m)) atTop atTop := by
    have hpos : 0 < δ / 16 := by linarith
    have h1 : Tendsto (fun m : ℕ ↦ (δ / 16) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hpos
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ha_props.2.2.2 (Eventually.of_forall fun m ↦ ha_props.1 m)))
    exact h1.congr fun m ↦ by rw [← div_eq_mul_inv, div_div]
  filter_upwards [hdiv_top.eventually (eventually_ge_atTop (3 : ℝ))] with m hm
  set a_m := twoLoopSpacing ℓ_conf M₁ m
  set R_m := uvAnnulusRadius δ a_m
  have ha_m : 0 < a_m := ha_props.1 m
  have hfl_ge3 : (3 : ℝ) ≤ δ / (16 * a_m) := hm
  have hR_ge3 : 3 ≤ R_m := Nat.le_floor hfl_ge3
  have hR_ge1 : 1 ≤ R_m := by omega
  have hR_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr hR_ge1
  have hR_le : (R_m : ℝ) ≤ δ / (16 * a_m) := Nat.floor_le (by positivity)
  have hRa_le : (R_m : ℝ) * a_m ≤ δ / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hR_le ha_m.le
    have h2 : δ / (16 * a_m) * a_m = δ / 16 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ ha_m.ne']
    rwa [h2] at h1
  have hR_gt : δ / (16 * a_m) - 1 < (R_m : ℝ) := by
    have h := Nat.lt_floor_add_one (δ / (16 * a_m))
    change δ / (16 * a_m) < (R_m : ℝ) + 1 at h
    linarith
  have hR_low : δ / (24 * a_m) ≤ (R_m : ℝ) := by
    have hthird : δ / (24 * a_m) = (2 / 3 : ℝ) * (δ / (16 * a_m)) := by ring
    rw [hthird]
    linarith
  have hinv_le : (R_m : ℝ)⁻¹ ≤ 24 * (a_m / δ) := by
    have hlow_pos : 0 < δ / (24 * a_m) := by positivity
    have h1 := (inv_le_inv₀ hR_pos hlow_pos).mpr hR_low
    have h2 : (δ / (24 * a_m))⁻¹ = 24 * (a_m / δ) := by
      rw [inv_div]; ring
    rwa [h2] at h1
  exact ⟨hR_ge1, hRa_le, hR_low, hinv_le⟩

/-- **`MGFW1d` (`faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF`):**
    `#406` Item 2.1 `Covariant §45 SDSM3`-compatible Layer-2A entry point: accepts ANY
    generalized stopping-domain conditional centered observable `stopCentred` (such as
    `SDSM2`/`SDSM3`'s `stopCondCentred` on `roughStopDom`) satisfying multi-site tower equality,
    shift invariance, uniform bound `|stopCentred| ≤ 2`, sub-exponential MGF `hmgf_stop`, and
    tail `hlf`, discharging `(k!)^2` `hoffB` via `ROB4a` together with `hrot`, `hLat_af`,
    `hv_floor`, and `384`-element `SignedPerm4` invariance. -/
theorem faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann₀ M_mgf C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf) (hClf : 0 ≤ C_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (stopCentred : ∀ m : ℕ, ℕ → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hstop_meas : ∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Measurable (stopCentred m R z))
    (hstop_bdd : ∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |stopCentred m R z U| ≤ 2)
    (hstop_shift : ∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))) (k : ℕ),
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ |stopCentred m R z U| ^ k) =
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ |stopCentred m R 0 U| ^ k))
    (hstop_tower : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin k, i ≠ j →
          δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
            (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ ∏ i : Fin k, centred F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F_sc.wilsonPlaq) (σ i) U) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ ∏ i : Fin k, stopCentred m
              (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (σ i) U))
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf_stop : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * |stopCentred m R 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_tendsto : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let C_stop := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ))
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    1 ≤ C_stop ∧ 0 < c_AF_sc ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_stop ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    (∀ (m : ℕ) (g : SignedPerm4) (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ),
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k (toOrthogonal g) F) =
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k F) := by
  intro C_stop c_AF_sc Z_F
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have ha₀ : 0 < ℓ_conf / (M₁ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = (ℓ_conf / (M₁ : ℝ)) / (2 : ℝ) ^ m := by
    intro m; unfold twoLoopSpacing dyadicConfBase; push_cast
    rw [div_div, mul_comm ((M₁ : ℝ)) ((2 : ℝ) ^ m), ← div_div]
  have hC_ann_ge1 : 1 ≤ M_mgf * C_ann₀ := one_le_mul_of_one_le_of_one_le hM_mgf hC₀
  have hC_stop_ge1 : 1 ≤ C_stop := by
    dsimp only [C_stop]
    have h1 : (1 : ℝ) ≤ (24 : ℝ) ^ 4 := by norm_num
    have h2 : (1 : ℝ) ≤ 1 + δ_uv ^ (-4 : ℤ) := by
      linarith [zpow_nonneg huv_pos.le (-4 : ℤ)]
    have h3 : (1 : ℝ) ≤ (24 : ℝ) ^ 4 * (M_mgf * C_ann₀) :=
      one_le_mul_of_one_le_of_one_le h1 hC_ann_ge1
    nlinarith
  have hmom_stop : ∀ (k : ℕ), 2 ≤ k →
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |stopCentred m R 0 U| ^ k) ≤
          (F_sc.c_R * (M_mgf * C_ann₀)) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            (2 : ℝ) ^ k * C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    intro k hk2
    filter_upwards [hmgf_stop, hlf] with m hm_mgf hm_lf R hR1 hRa
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    set M_m := twoLoopTorusSide M₁ K m
    set X := stopCentred m R 0
    set E := G_good m R
    have hE : MeasurableSet E := hG_meas m R
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    have hB_int : Integrable (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m))
        (linkHaar4D G_sc (cube4 M_m)) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    set μ := linkHaar4D G_sc (cube4 M_m)
    set f_mom := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * |X U| ^ k
    have hf_mom_int : Integrable f_mom μ := by
      refine (hB_int.const_mul ((2 : ℝ) ^ k)).mono'
        (hB_cont.measurable.mul ((hstop_meas m R 0).abs.pow_const k)).aestronglyMeasurable
        (Eventually.of_forall fun U ↦ ?_)
      have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (pow_nonneg (abs_nonneg _) k))]
      have hpow : |X U| ^ k ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) (hstop_bdd m R 0 U) k
      have hmul := mul_le_mul_of_nonneg_left hpow hw.le
      linarith
    set lam : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have hlam_pos : 0 < lam :=
      mul_pos (inv_pos.mpr (mul_pos F_sc.hc_R_pos (by linarith))) (pow_pos hR_pos 4)
    set f_exp := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * Real.exp (lam * |X U|)
    have hf_exp_int : Integrable f_exp μ := by
      refine (hB_int.const_mul (Real.exp (lam * 2))).mono'
        (hB_cont.measurable.mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hstop_meas m R 0).abs))).aestronglyMeasurable
        (Eventually.of_forall fun U ↦ ?_)
      have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (Real.exp_pos _).le)]
      have he : Real.exp (lam * |X U|) ≤ Real.exp (lam * 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hstop_bdd m R 0 U) hlam_pos.le)
      have hmul := mul_le_mul_of_nonneg_left he hw.le
      linarith
    have hsplit : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun U ↦ |X U| ^ k) =
        (∫ U, Set.indicator E f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) +
        (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) := by
      unfold ymExpect4D; rw [← add_div]; congr 1
      have hsum : f_mom = fun U ↦ Set.indicator E f_mom U + Set.indicator Eᶜ f_mom U :=
        funext fun U ↦ (congrFun (Set.indicator_self_add_compl E f_mom) U).symm
      change ∫ U, f_mom U ∂μ = _
      conv_lhs => rw [hsum]
      exact integral_add (hf_mom_int.indicator hE) (hf_mom_int.indicator hE.compl)
    rw [hsplit]
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hgood : (∫ U, Set.indicator E f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) ≤
        (F_sc.c_R * (M_mgf * C_ann₀)) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
      have hpt : ∀ U, Set.indicator E f_mom U ≤
          (lam⁻¹ ^ k * (Nat.factorial k : ℝ)) * Set.indicator E f_exp U := fun U ↦ by
        by_cases hU : U ∈ E
        · simp only [Set.indicator_of_mem hU, f_mom, f_exp]
          have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
          have hexp_ge := Real.pow_div_factorial_le_exp (lam * |X U|) (by positivity) k
          have h1 : (lam * |X U|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (lam * |X U|) :=
            ((div_le_iff₀ hfac_pos).mp hexp_ge).trans_eq (mul_comm _ _)
          have h2 : |X U| ^ k ≤ lam⁻¹ ^ k * (Nat.factorial k : ℝ) * Real.exp (lam * |X U|) := by
            have hl := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr hlam_pos.le) k)
            rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow, one_mul]
              at hl
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 hw.le
          linarith
        · simp only [Set.indicator_of_notMem hU, mul_zero, le_rfl]
      have hm := integral_mono (hf_mom_int.indicator hE)
        ((hf_exp_int.indicator hE).const_mul (lam⁻¹ ^ k * (Nat.factorial k : ℝ))) hpt
      rw [integral_const_mul] at hm
      have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
      rw [mul_div_assoc] at hdiv
      have hind_eq : (∫ U, Set.indicator E f_exp U ∂μ) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator E fun W ↦ Real.exp (lam * |X W|)) := by
        unfold ymExpect4D; congr 1
        refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
        by_cases hU : U ∈ E
        · simp only [Set.indicator_of_mem hU, f_exp]
        · simp only [Set.indicator_of_notMem hU, mul_zero]
      rw [hind_eq] at hdiv
      have hM_le : M_mgf ≤ M_mgf ^ k := by
        simpa only [pow_one] using pow_le_pow_right₀ hM_mgf (by omega : 1 ≤ k)
      have hlam_inv : lam⁻¹ ^ k = (F_sc.c_R * C_ann₀) ^ k * ((R : ℝ)⁻¹) ^ (4 * k) := by
        dsimp only [lam]
        rw [mul_inv, inv_inv, ← inv_pow, mul_pow, ← pow_mul]
      have hstep1 := hdiv.trans (mul_le_mul_of_nonneg_left (hm_mgf R hR1 hRa) (by positivity))
      have hstep2 : lam⁻¹ ^ k * (Nat.factorial k : ℝ) * M_mgf ≤
          (F_sc.c_R * (M_mgf * C_ann₀)) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
        rw [hlam_inv]
        have heq : (F_sc.c_R * (M_mgf * C_ann₀)) ^ k =
            M_mgf ^ k * (F_sc.c_R * C_ann₀) ^ k := by
          rw [← mul_pow]; congr 1; ring
        rw [heq]
        have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
        have hcr : 0 < F_sc.c_R := F_sc.hc_R_pos
        have hnn : 0 ≤ (F_sc.c_R * C_ann₀) ^ k * ((R : ℝ)⁻¹) ^ (4 * k) * (Nat.factorial k : ℝ) :=
          by positivity
        have hm2 := mul_le_mul_of_nonneg_right hM_le hnn
        linarith
      exact hstep1.trans hstep2
    have hbad : (∫ U, Set.indicator Eᶜ f_mom U ∂μ) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) ≤
        (2 : ℝ) ^ k * C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
      have hf_ind_int : Integrable
          (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) μ := by
        have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) =
            Set.indicator Eᶜ (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)) := by
            funext U; by_cases hU : U ∈ E
            · have hnc : U ∉ Eᶜ := fun hc ↦ hc hU
              simp only [Set.indicator_of_notMem hnc, mul_zero]
            · have hc : U ∈ Eᶜ := hU
              simp only [Set.indicator_of_mem hc, mul_one]
        rw [heq]; exact hB_int.indicator hE.compl
      have hpt : ∀ U, Set.indicator Eᶜ f_mom U ≤
          (2 : ℝ) ^ k * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
        by_cases hU : U ∈ E
        · have hnc : U ∉ Eᶜ := fun hc ↦ hc hU
          simp only [Set.indicator_of_notMem hnc, mul_zero, le_rfl]
        · have hc : U ∈ Eᶜ := hU
          simp only [Set.indicator_of_mem hc, f_mom, mul_one]
          have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hstop_bdd m R 0 U) k
          have hmul := mul_le_mul_of_nonneg_left hp hw.le
          linarith
      have hm := integral_mono (hf_mom_int.indicator hE.compl)
        (hf_ind_int.const_mul ((2 : ℝ) ^ k)) hpt
      rw [integral_const_mul] at hm
      have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
      rw [mul_div_assoc] at hdiv
      have hlf_R := hm_lf R hR1 hRa
      exact hdiv.trans ((mul_le_mul_of_nonneg_left hlf_R (by positivity)).trans_eq (by ring))
    exact add_le_add hgood hbad
  have hoff_sq : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_stop ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    have hsh_ge1 : 1 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    rcases k with _ | k₁
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have hz : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) 0 y = 1 := by
        unfold siteCorr siteCorrSites
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) 1
      rw [hz, abs_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul]
      exact hsh_ge1
    · rcases k₁ with _ | k₂
      · refine Eventually.of_forall fun m y _ _ ↦ ?_
        have h1 : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) 1 y = 0 := by
          unfold siteCorr siteCorrSites faithfulRescaledCubeField aff fieldMean
          simp only [Fin.prod_univ_one]
          rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_cont (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (continuous_plaqCubeCellField hs_cont _)
              continuous_const,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))]
          have hsh := ymExpect4D_site_const (G := G_sc)
            (N := cube4 (twoLoopTorusSide M₁ K m)) F_sc.wilsonPlaq (β_sc m)
            (plaqCubeCellField F_sc.wilsonPlaq) (plaqCubeCellField_shift F_sc.wilsonPlaq)
          rw [hsh _, sub_self, mul_zero]
        rw [h1, abs_zero]
        have hnn : 0 ≤ C_stop ^ 1 * (Nat.factorial 1 : ℝ) ^ 2 * (1 + δ ^ (-(4 * (1 : ℤ) + 3))) :=
          by positivity
        exact hnn
      · set r := k₂ + 2
        have hr2 : 2 ≤ r := by omega
        set δ_eff : ℝ := min δ δ_uv
        have hδ_eff_pos : 0 < δ_eff := lt_min hδ huv_pos
        have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ δ_uv
        have hδ_eff_le_uv : δ_eff ≤ δ_uv := min_le_right δ δ_uv
        have hκ_pos : 0 < kappaBanachUV / 24 := by
          have : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
          linarith
        have hbnd : ∀ᶠ m : ℕ in atTop, ∀ σ : Fin r → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin r, i ≠ j → ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
              SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) 1 (σ i) z →
              ¬ SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) 1 (σ j) z) →
            (∀ i j : Fin r, i ≠ j →
              δ_eff / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i : Fin r, centred F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq) (σ i) U)| ≤
              (∏ _i : Fin r, (F_sc.c_R * (24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) *
                  (twoLoopSpacing ℓ_conf M₁ m / δ_eff) ^ 4) * (Nat.factorial r : ℝ) ^ 2 +
                ((r : ℝ) * (2 : ℝ) ^ r * C_lf) *
                  Real.exp (-((kappaBanachUV / 24) * δ_eff / twoLoopSpacing ℓ_conf M₁ m)) := by
          filter_upwards [hstop_tower r hr2 hδ_eff_pos, hmom_stop r hr2,
            eventually_uvAnnulusRadius_bounds hℓ hδ_eff_pos (M₁ := M₁)] with m htower hmom hR_b
          intro σ _hdisj hsep
          rw [htower σ hsep]
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ_eff a_m
          have ha_m : 0 < a_m := ha_props.1 m
          obtain ⟨hR1, hRa_eff, hR_low, hR_inv⟩ := hR_b
          have hRa_uv : (R_m : ℝ) * a_m ≤ δ_uv / 16 := hRa_eff.trans (by linarith)
          have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
          have hB_int : Integrable (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m))
              (linkHaar4D G_sc (cube4 M_m)) :=
            hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
          set μ := linkHaar4D G_sc (cube4 M_m)
          have hprod_le_sum : ∀ U : Link4D (cube4 M_m) → G_sc,
              |∏ i : Fin r, stopCentred m R_m (σ i) U| ≤
                ∑ i : Fin r, |stopCentred m R_m (σ i) U| ^ r := fun U ↦ by
            rw [Finset.abs_prod]
            exact prod_fin_le_sum_pow (by omega) (fun i ↦ |stopCentred m R_m (σ i) U|)
              (fun _ ↦ abs_nonneg _)
          have hterm_int : ∀ i : Fin r, Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                |stopCentred m R_m (σ i) U| ^ r) μ := fun i ↦ by
            refine (hB_int.const_mul ((2 : ℝ) ^ r)).mono'
              (hB_cont.measurable.mul
                ((hstop_meas m R_m (σ i)).abs.pow_const r)).aestronglyMeasurable
              (Eventually.of_forall fun U ↦ ?_)
            have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (pow_nonneg (abs_nonneg _) r))]
            have hp : |stopCentred m R_m (σ i) U| ^ r ≤ (2 : ℝ) ^ r :=
              pow_le_pow_left₀ (abs_nonneg _) (hstop_bdd m R_m (σ i) U) r
            have hm := mul_le_mul_of_nonneg_left hp hw.le
            linarith
          have habs_int : Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                |∏ i : Fin r, stopCentred m R_m (σ i) U|) μ := by
            refine (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).mono'
              (hB_cont.measurable.mul
                (Finset.measurable_prod Finset.univ fun i _ ↦ hstop_meas m R_m (σ i)).abs
                ).aestronglyMeasurable
              (Eventually.of_forall fun U ↦ ?_)
            have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (abs_nonneg _))]
            have h1 := mul_le_mul_of_nonneg_left (hprod_le_sum U) hw.le
            rwa [Finset.mul_sum] at h1
          have htri : |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ ∏ i : Fin r, stopCentred m R_m (σ i) U)| ≤
              ∑ i : Fin r, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ |stopCentred m R_m (σ i) U| ^ r) := by
            unfold ymExpect4D
            rw [abs_div, abs_of_pos hZ_pos, ← Finset.sum_div]
            refine div_le_div_of_nonneg_right ?_ hZ_pos.le
            have h1 : |∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  (∏ i : Fin r, stopCentred m R_m (σ i) U) ∂μ| ≤
                ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  |∏ i : Fin r, stopCentred m R_m (σ i) U| ∂μ := by
              have ha1 := abs_integral_le_integral_abs
                (f := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  ∏ i : Fin r, stopCentred m R_m (σ i) U) (μ := μ)
              refine ha1.trans_eq (integral_congr_ae (Eventually.of_forall fun U ↦ ?_))
              dsimp only
              have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
              rw [abs_mul, abs_of_pos hw]
            have h2 := integral_mono habs_int
              (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i)
              (fun U ↦ by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (hprod_le_sum U) (Real.exp_pos _).le)
            rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i] at h2
            exact h1.trans h2
          have hsum_eq : (∑ i : Fin r, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ |stopCentred m R_m (σ i) U| ^ r)) =
              (r : ℝ) * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ |stopCentred m R_m 0 U| ^ r) := by
            rw [Finset.sum_congr rfl fun i _ ↦ hstop_shift m R_m (σ i) r]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum_eq] at htri
          have hmom_R := hmom R_m hR1 hRa_uv
          have hstep := htri.trans (mul_le_mul_of_nonneg_left hmom_R (Nat.cast_nonneg r))
          rw [mul_add] at hstep
          have hr_le_fac : (r : ℝ) ≤ (Nat.factorial r : ℝ) := by
            exact_mod_cast Nat.self_le_factorial r
          have hR_inv_pow : ((R_m : ℝ)⁻¹) ^ (4 * r) ≤ (24 : ℝ) ^ (4 * r) *
              (a_m / δ_eff) ^ (4 * r) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hR_inv (4 * r)
          have hgood_le :
              (r : ℝ) * ((F_sc.c_R * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) *
                ((R_m : ℝ)⁻¹) ^ (4 * r)) ≤
              (∏ _i : Fin r, (F_sc.c_R * (24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) *
                (a_m / δ_eff) ^ 4) * (Nat.factorial r : ℝ) ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hprod_eq :
                ((F_sc.c_R * (24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (a_m / δ_eff) ^ 4) ^ r =
                  (F_sc.c_R * (M_mgf * C_ann₀)) ^ r *
                    ((24 : ℝ) ^ (4 * r) * (a_m / δ_eff) ^ (4 * r)) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
            rw [hprod_eq, sq]
            have h1 : (r : ℝ) * (Nat.factorial r : ℝ) ≤
                (Nat.factorial r : ℝ) * (Nat.factorial r : ℝ) :=
              mul_le_mul_of_nonneg_right hr_le_fac (Nat.cast_nonneg _)
            have h2 := mul_le_mul hR_inv_pow h1 (by positivity) (by positivity)
            have hM_nn : 0 ≤ M_mgf := le_trans zero_le_one hM_mgf
            have hC₀_nn : 0 ≤ C_ann₀ := le_trans zero_le_one hC₀
            have h3 := mul_le_mul_of_nonneg_left h2
              (pow_nonneg (mul_nonneg F_sc.hc_R_pos.le (mul_nonneg hM_nn hC₀_nn)) r)
            linarith
          have hbad_le :
              (r : ℝ) * ((2 : ℝ) ^ r * C_lf * Real.exp (-(kappaBanachUV * (R_m : ℝ)))) ≤
              ((r : ℝ) * (2 : ℝ) ^ r * C_lf) *
                Real.exp (-((kappaBanachUV / 24) * δ_eff / a_m)) := by
            have hexp_le : Real.exp (-(kappaBanachUV * (R_m : ℝ))) ≤
                Real.exp (-((kappaBanachUV / 24) * δ_eff / a_m)) := by
              refine Real.exp_le_exp.mpr ?_
              have hkb : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
              have h1 := mul_le_mul_of_nonneg_left hR_low hkb.le
              have h2 : kappaBanachUV * (δ_eff / (24 * a_m)) =
                  (kappaBanachUV / 24) * δ_eff / a_m := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg r)
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)) hClf)
            have hassoc :
                (r : ℝ) * ((2 : ℝ) ^ r * C_lf * Real.exp (-(kappaBanachUV * (R_m : ℝ)))) =
                  ((r : ℝ) * (2 : ℝ) ^ r * C_lf) * Real.exp (-(kappaBanachUV * (R_m : ℝ))) := by
              ring
            rwa [← hassoc] at hmul
          exact hstep.trans (add_le_add hgood_le hbad_le)
        have hrob := latticeMixedSiteCorr_shell_bound_of_multipole_polymer F_sc.wilsonPlaq
          (twoLoopTorusSide M₁ K) (fun _ ↦ 1) ha₀ hκ_pos (twoLoopSpacing ℓ_conf M₁) β_sc ha_eq
          (by simpa using ha_props.2.2.2) hIR
          (fun _ : Fin r ↦ F_sc.c_R⁻¹)
          (fun _ : Fin r ↦ F_sc.c_R * (24 : ℝ) ^ 4 * (M_mgf * C_ann₀))
          (fun _ : Fin r ↦ 4)
          (fun _ _ ↦ plaqCubeCellField F_sc.wilsonPlaq) hδ_eff_pos
          ((r : ℝ) * (2 : ℝ) ^ r * C_lf) hbnd
        filter_upwards [hrob] with m hm y hy_sh hy_bl
        have hy_eff : y ∈ offDiagShell4D r δ_eff := fun i j hij ↦
          le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
        have hcorr_eq :
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) r y =
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) r
                (fun _ : Fin r ↦ centredShiftScale F_sc.wilsonPlaq
                  (F_sc.c_R⁻¹ * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) y := by
          unfold siteCorr siteCorrSites latticeMixedSiteCorr latticeMixedSiteCorrSites
            faithfulRescaledCubeField Z_F canonicalCubeScale centredShiftScale aff
          congr 1
        rw [hcorr_eq]
        have h1 := hm y hy_eff hy_bl
        have hprod_simp :
            (∏ _i : Fin r, |F_sc.c_R⁻¹| * (F_sc.c_R * (24 : ℝ) ^ 4 * (M_mgf * C_ann₀))) =
              ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [abs_of_pos (inv_pos.mpr F_sc.hc_R_pos)]
          field_simp [F_sc.hc_R_pos.ne']
        have hsum_simp : (∑ _i : Fin r, ((4 : ℕ) : ℤ)) = 4 * (r : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        rw [hprod_simp, hsum_simp] at h1
        have hδ_bound : δ_eff ^ (-(4 * (r : ℤ))) ≤
            (1 + δ_uv ^ (-4 : ℤ)) ^ r * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
          by_cases hcmp : δ ≤ δ_uv
          · have hdeq : δ_eff = δ := min_eq_left hcmp
            rw [hdeq]
            have hδ_le1 : δ ≤ 1 := hcmp.trans huv_le1
            have hpow_le : δ ^ (-(4 * (r : ℤ))) ≤ δ ^ (-(4 * (r : ℤ) + 3)) :=
              zpow_le_zpow_right_of_le_one₀ hδ hδ_le1 (by omega)
            have hbase_ge1 : 1 ≤ (1 + δ_uv ^ (-4 : ℤ)) ^ r :=
              one_le_pow₀ (by linarith [zpow_nonneg huv_pos.le (-4 : ℤ)])
            calc δ ^ (-(4 * (r : ℤ)))
                ≤ 1 + δ ^ (-(4 * (r : ℤ) + 3)) := by linarith
              _ = 1 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := (one_mul _).symm
              _ ≤ (1 + δ_uv ^ (-4 : ℤ)) ^ r * (1 + δ ^ (-(4 * (r : ℤ) + 3))) :=
                mul_le_mul_of_nonneg_right hbase_ge1
                  (by linarith [zpow_nonneg hδ.le (-(4 * (r : ℤ) + 3))])
          · push Not at hcmp
            have hdeq : δ_eff = δ_uv := min_eq_right hcmp.le
            rw [hdeq]
            have hpow_eq : δ_uv ^ (-(4 * (r : ℤ))) = (δ_uv ^ (-4 : ℤ)) ^ r := by
              rw [← zpow_natCast, ← zpow_mul, neg_mul]
            rw [hpow_eq]
            have hbase : (δ_uv ^ (-4 : ℤ)) ^ r ≤ (1 + δ_uv ^ (-4 : ℤ)) ^ r :=
              pow_le_pow_left₀ (zpow_nonneg huv_pos.le (-4 : ℤ)) (by linarith) r
            calc (δ_uv ^ (-4 : ℤ)) ^ r
                ≤ (1 + δ_uv ^ (-4 : ℤ)) ^ r := hbase
              _ = (1 + δ_uv ^ (-4 : ℤ)) ^ r * 1 := (mul_one _).symm
              _ ≤ (1 + δ_uv ^ (-4 : ℤ)) ^ r * (1 + δ ^ (-(4 * (r : ℤ) + 3))) :=
                mul_le_mul_of_nonneg_left hsh_ge1 (by positivity)
        have hmain : ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) ^ 2 *
              δ_eff ^ (-(4 * (r : ℤ))) + 1 ≤
            C_stop ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
          set A := ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ))
          have hA_ge1 : 1 ≤ A := by
            dsimp only [A]
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by norm_num) hC_ann_ge1)
              (by linarith [zpow_nonneg huv_pos.le (-4 : ℤ)])
          have hC_eq : C_stop = 2 * A := by dsimp only [C_stop, A]; ring
          have hA_pow : A ^ r ≥ 1 := one_le_pow₀ hA_ge1
          have h2r : (2 : ℝ) ^ r ≥ 2 := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have hfac2 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) ^ 2 :=
            one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos r))
          have hterm1 :
              ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) ^ 2 *
                δ_eff ^ (-(4 * (r : ℤ))) ≤
              A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
            have hcoef_nn :
                0 ≤ ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) ^ 2 :=
              mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hC_ann_ge1)) r)
                (sq_nonneg _)
            have hm1 := mul_le_mul_of_nonneg_left hδ_bound hcoef_nn
            have hA_pow_eq :
                A ^ r = ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (1 + δ_uv ^ (-4 : ℤ)) ^ r := by
              dsimp only [A]
              rw [mul_pow]
            have heq : ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) ^ 2 *
                ((1 + δ_uv ^ (-4 : ℤ)) ^ r * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) =
                A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
              rw [hA_pow_eq]
              ring
            linarith
          have hterm2 : (1 : ℝ) ≤
              A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
            have h12 : (1 : ℝ) ≤ A ^ r * (Nat.factorial r : ℝ) ^ 2 :=
              one_le_mul_of_one_le_of_one_le hA_pow hfac2
            exact one_le_mul_of_one_le_of_one_le h12 hsh_ge1
          rw [hC_eq, mul_pow (2 : ℝ) A r]
          have hnn : 0 ≤ A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) :=
            by positivity
          have h2mul :
              2 * (A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) ≤
                (2 : ℝ) ^ r * A ^ r * (Nat.factorial r : ℝ) ^ 2 *
                  (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
            have h := mul_le_mul_of_nonneg_right h2r hnn
            have hrng :
                (2 : ℝ) ^ r * (A ^ r * (Nat.factorial r : ℝ) ^ 2 *
                    (1 + δ ^ (-(4 * (r : ℤ) + 3)))) =
                  (2 : ℝ) ^ r * A ^ r * (Nat.factorial r : ℝ) ^ 2 *
                    (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by ring
            linarith
          have hsum :
              ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) ^ r * (Nat.factorial r : ℝ) ^ 2 *
                  δ_eff ^ (-(4 * (r : ℤ))) + 1 ≤
                2 * (A ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) := by
            linarith [hterm1, hterm2]
          exact hsum.trans h2mul
        exact h1.trans hmain
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_stop ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_,
      hoff_sq k hδ⟩
    have h1 : 0 ≤ C_stop ^ k := pow_nonneg (by linarith [hC_stop_ge1]) k
    have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨ho4_zero, hrot⟩ :=
    midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot F_sc hℓ β_sc K hK_top hoff_shell
      hmid_tendsto
  obtain ⟨hc_AF_pos, hLat_af, s₀, c_uv, v₀, hc_uv, hv₀, _huv_prop, hv_floor⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L_sc F_sc hℓ K β_sc aSeq s₁ hcoarse_af
  refine ⟨hC_stop_ge1, hc_AF_pos, hoff_sq, ho4_zero, hrot, hLat_af,
    ⟨s₀, c_uv, v₀, hc_uv, hv₀, hv_floor⟩, fun m g k F ↦ ?_⟩
  obtain ⟨hc_conj, hc_inv⟩ := charPlaq_conj_and_inv F_sc.rep
  exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq
    (L := twoLoopTorusSide M₁ K m) hc_conj hc_inv (β_sc m) (ha_props.1 m)
    (plaqCubeCellField F_sc.wilsonPlaq)
    (fun y U ↦ plaqCubeCellField_cellRefl0 F_sc.wilsonPlaq hc_conj hc_inv y U)
    (fun σ y U ↦ plaqCubeCellField_ofPerm σ F_sc.wilsonPlaq hc_inv y U)).2.2.2 F_sc (Z_F m) g k F

/-! ## Section 2 (`MGFW2`). `[W1-3]`-Cured Joint Sum-of-Weibulls Multi-Channel Layer 3B -/

private lemma pow_le_self_pow_mul_exp_mgfw {u : ℝ} (hu : 0 ≤ u) (L : ℕ) :
    u ^ L ≤ (L : ℝ) ^ L * Real.exp u := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · simp [Real.one_le_exp hu]
  · have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_nn : 0 ≤ u / (L : ℝ) := div_nonneg hu hL_real.le
    have hstep : u / (L : ℝ) ≤ Real.exp (u / (L : ℝ)) := by
      have h1 := Real.add_one_le_exp (u / (L : ℝ))
      linarith
    have hpow : (u / (L : ℝ)) ^ L ≤ (Real.exp (u / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hdiv_nn hstep L
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ u hL_real.ne'] at hpow
    have hLL_pos : (0 : ℝ) < (L : ℝ) ^ L := pow_pos hL_real L
    exact ((div_le_iff₀ hLL_pos).mp hpow).trans_eq (mul_comm _ _)

private lemma prod_pow_le_prod_self_pow_mul_exp_sum_mgfw
    {k : ℕ} (L : Fin k → ℕ) (Y : Fin k → ℝ) (hY : ∀ i : Fin k, 0 ≤ Y i) :
    (∏ i : Fin k, (Y i) ^ (L i)) ≤
      (∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i) := by
  calc (∏ i : Fin k, (Y i) ^ (L i))
      ≤ ∏ i : Fin k, ((L i : ℝ) ^ (L i) * Real.exp (Y i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hY i) (L i))
          (fun i _ ↦ pow_le_self_pow_mul_exp_mgfw (hY i) (L i))
    _ = (∏ i : Fin k, (L i : ℝ) ^ (L i)) * (∏ i : Fin k, Real.exp (Y i)) :=
        Finset.prod_mul_distrib
    _ = (∏ i : Fin k, (L i : ℝ) ^ (L i)) * Real.exp (∑ i : Fin k, Y i) := by
        rw [Real.exp_sum]

private lemma min_uv_cap_inv_pow_le_zpow_shell_mgfw
    {r_UV δ : ℝ} (hr : 0 < r_UV) (hδ : 0 < δ) (D : ℕ) :
    (min δ r_UV) ^ (-(D : ℤ)) ≤ (max 1 r_UV⁻¹) ^ D * (1 + δ ^ (-(D : ℤ))) := by
  have hmax1 : (1 : ℝ) ≤ max 1 r_UV⁻¹ := le_max_left 1 r_UV⁻¹
  have hpow_max : (1 : ℝ) ≤ (max 1 r_UV⁻¹) ^ D := one_le_pow₀ hmax1
  have hz_nn : 0 ≤ δ ^ (-(D : ℤ)) := zpow_nonneg hδ.le _
  have hlhs_eq : (min δ r_UV) ^ (-(D : ℤ)) = (min δ r_UV)⁻¹ ^ D := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  rw [hlhs_eq]
  rcases le_total δ (min 1 r_UV) with hsmall | hlarge
  · have hmin_eq : min δ r_UV = δ := min_eq_left (hsmall.trans (min_le_right 1 r_UV))
    rw [hmin_eq]
    have hpow_eq : δ⁻¹ ^ D = δ ^ (-(D : ℤ)) := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    rw [hpow_eq]
    have hmul : 1 * (1 + δ ^ (-(D : ℤ))) ≤ (max 1 r_UV⁻¹) ^ D * (1 + δ ^ (-(D : ℤ))) :=
      mul_le_mul_of_nonneg_right hpow_max (by linarith)
    linarith
  · have hmin_ge : min 1 r_UV ≤ min δ r_UV := le_min hlarge (min_le_right 1 r_UV)
    have hmin_pos : 0 < min 1 r_UV := lt_min zero_lt_one hr
    have hinv_le : (min δ r_UV)⁻¹ ≤ max 1 r_UV⁻¹ := by
      refine (inv_anti₀ hmin_pos hmin_ge).trans ?_
      rcases le_total (1 : ℝ) r_UV with h1r | hr1
      · rw [min_eq_left h1r, inv_one]; exact le_max_left _ _
      · rw [min_eq_right hr1]; exact le_max_right _ _
    have hpow : (min δ r_UV)⁻¹ ^ D ≤ (max 1 r_UV⁻¹) ^ D :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hmin_pos.le.trans hmin_ge)) hinv_le D
    have h1_le : (1 : ℝ) ≤ 1 + δ ^ (-(D : ℤ)) := by linarith
    calc (min δ r_UV)⁻¹ ^ D
        ≤ (max 1 r_UV⁻¹) ^ D * 1 := by linarith
      _ ≤ (max 1 r_UV⁻¹) ^ D * (1 + δ ^ (-(D : ℤ))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)

private lemma pow_sum_eq_prod_pow_mgfw {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, ih]

private lemma tendsto_const_div_twoLoopSpacing_atTop_mgfw
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ c / twoLoopSpacing ℓ_conf M₁ m) atTop atTop := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have h0 : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_props.2.2.2, Eventually.of_forall fun m ↦ ha_props.1 m⟩
  exact (Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp h0)).congr
    fun m ↦ by simp [div_eq_mul_inv]

/-- **`MGFW2a-c` (`const_le_exp_div_twoLoopSpacing_eventually`):**
    A bound that does not depend on the level is, eventually, at most `exp (c / a_m)` for every
    rate `c > 0`: the hypothesis `hB_sub` of `MGFW2a` holds for a constant bound. -/
theorem const_le_exp_div_twoLoopSpacing_eventually
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, B ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_const_div_twoLoopSpacing_atTop_mgfw hℓ (M₁ := M₁) hc)).eventually_ge_atTop B

/-- **`MGFW2a-p` (`const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually`):**
    A bound that grows like a power of the inverse spacing, `C * a_m⁻¹ ^ k`, is, eventually, at
    most `exp (c / a_m)` for every rate `c > 0`: the hypothesis `hB_sub` of `MGFW2a` holds for
    it. -/
theorem const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_const_div_twoLoopSpacing_atTop_mgfw hℓ (M₁ := M₁) hc)).const_mul (|C| / c ^ k)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (Iic_mem_nhds one_pos)] with m hm
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := ha_props.1 m
  have ha_ne : twoLoopSpacing ℓ_conf M₁ m ≠ 0 := ha.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hck : (0 : ℝ) < c ^ k := pow_pos hc k
  have hexp_pos := Real.exp_pos (c / twoLoopSpacing ℓ_conf M₁ m)
  have hE : Real.exp (-(c / twoLoopSpacing ℓ_conf M₁ m)) *
      Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hm' : |C| / c ^ k * ((c / twoLoopSpacing ℓ_conf M₁ m) ^ k *
      Real.exp (-(c / twoLoopSpacing ℓ_conf M₁ m))) ≤ 1 := Set.mem_Iic.mp hm
  have h1 := mul_le_mul_of_nonneg_right hm' hexp_pos.le
  rw [one_mul] at h1
  have h2 : |C| / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k =
      |C| / c ^ k * ((c / twoLoopSpacing ℓ_conf M₁ m) ^ k *
        Real.exp (-(c / twoLoopSpacing ℓ_conf M₁ m))) *
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
    linear_combination (-(|C| / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k)) * hE
  have hrew : C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k =
      C / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k := by
    rw [div_pow, inv_pow]; field_simp
  have hle : C / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k ≤
      |C| / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) hck.le)
      (pow_nonneg (div_pos hc ha).le k)
  calc C * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ k
      = C / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k := hrew
    _ ≤ |C| / c ^ k * (c / twoLoopSpacing ℓ_conf M₁ m) ^ k := hle
    _ = |C| / c ^ k * ((c / twoLoopSpacing ℓ_conf M₁ m) ^ k *
          Real.exp (-(c / twoLoopSpacing ℓ_conf M₁ m))) *
          Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := h2
    _ ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := h1

/-- **`MGFW2a` (`mcJointWeibull_shell_and_e0prime_of_annulus_mgf`):**
    `[W1-3]+[W1-4]+[R2-M1]+[U-5]` cure for multi-channel UV shell bounds across ALL composite
    dimensions `fullChanDim4D α = 4 L ≥ 4` with `hweib_joint` restricted to pure weak-coupling UV
    shells `0 < δ ≤ r_UV` (`0` crossover collar steps): replaces single-site linear MGF (`= +∞`
    for `L ≥ 2`) and single-site Holder (`(n L)! ≫ (n!)^2`) by multi-site Weibull product
    majorization (`WJMC1`) + `UCOL1b` + `ROB4a` at `δ_eff := min δ r_UV`, yielding both
    `hM_shell_sc` and factored `(E0')` `hShell_growth` with `(n!)^2` for ALL `δ > 0`. -/
theorem mcJointWeibull_shell_and_e0prime_of_annulus_mgf
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf)
    (hr_uv : 0 < r_UV)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * C_loc α) * (max 1 r_UV⁻¹) ^ (p_uv α)
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  intro C_loc A_chan C_chan M_shell_sc
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have ha₀ : 0 < ℓ_conf / (M₁ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = (ℓ_conf / (M₁ : ℝ)) / (2 : ℝ) ^ m := by
    intro m; unfold twoLoopSpacing dyadicConfBase; push_cast
    rw [div_div, mul_comm ((M₁ : ℝ)) ((2 : ℝ) ^ m), ← div_div]
  have hC_loc_nn : ∀ α : FullChannelIdx4D, 0 ≤ C_loc α := fun α ↦ by
    dsimp only [C_loc]
    have h1 := hc_weib α
    have h2 : 0 ≤ M_mgf := by linarith
    have h3 : (0 : ℝ) ≤ (L_weib α : ℝ) ^ (L_weib α) := pow_nonneg (Nat.cast_nonneg _) _
    have h4 : (0 : ℝ) ≤ (24 : ℝ) ^ (p_uv α) := by positivity
    positivity
  have hA_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ A_chan α := fun α ↦
    one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (one_le_pow₀ (le_max_left 1 _))
  have hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α := fun α ↦ by
    have h1 := hA_ge1 α
    dsimp only [C_chan]; linarith
  have hshell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ := by
    intro n αs δ hδ
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have hcorr0 : latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 0
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y = 1 := by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) 1
      rw [hcorr0, abs_one]
      dsimp only [M_shell_sc]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Nat.factorial_zero,
        Nat.cast_one, one_pow, neg_zero, zpow_zero, mul_one]
      linarith
    · set δ_eff : ℝ := min δ r_UV
      have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv
      have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV
      have hδ_eff_le_uv : δ_eff ≤ r_UV := min_le_right δ r_UV
      obtain ⟨C_lf_joint, hClf_nn, hev_weib⟩ := hweib_joint n hn_pos αs hδ_eff_pos hδ_eff_le_uv
      set κ_eff : ℝ := γ_lf / 48
      have hκ_pos : 0 < κ_eff := div_pos hγ_lf (by norm_num)
      set C_span : ℝ := (2 : ℝ) ^ n * C_lf_joint
      have hB_ev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
          B_raw (αs i) m ≤
            Real.exp (γ_lf / 48 * δ_eff / (n : ℝ) / twoLoopSpacing ℓ_conf M₁ m) :=
        Filter.eventually_all.mpr fun i ↦
          hB_sub (αs i)
            (div_pos (mul_pos (div_pos hγ_lf (by norm_num)) hδ_eff_pos)
              (Nat.cast_pos.mpr hn_pos))
      have hr_le_ev : ∀ᶠ m : ℕ in atTop,
          (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_eff / 24 :=
        hr_zero.eventually (Iic_mem_nhds (by positivity))
      have ha_small_ev : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ δ_eff / 36 :=
        ha_props.2.2.2.eventually (Iic_mem_nhds (by positivity))
      have hbnd : ∀ᶠ m : ℕ in atTop, ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          (∀ i j : Fin n, i ≠ j → ∀ z : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) (σ i) z →
            ¬ SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) (σ j) z) →
          (∀ i j : Fin n, i ≠ j →
            δ_eff / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
              (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ ∏ i : Fin n, centred F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m) (σ i) U)| ≤
            (∏ i : Fin n, C_loc (αs i) *
                (twoLoopSpacing ℓ_conf M₁ m / δ_eff) ^ (p_uv (αs i))) *
                (Nat.factorial n : ℝ) ^ 2 +
              C_span * Real.exp (-(κ_eff * δ_eff / twoLoopSpacing ℓ_conf M₁ m)) := by
        filter_upwards [hev_weib, eventually_uvAnnulusRadius_bounds hℓ hδ_eff_pos (M₁ := M₁),
          hr_le_ev, ha_small_ev, hB_ev] with m hm_w hR_b hr_m ha_sm hB_m
        intro σ _hdisj hsep
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ_eff a_m
        have ha_m : 0 < a_m := ha_props.1 m
        obtain ⟨hR1, hRa_le, hR_low, hR_inv⟩ := hR_b
        have hr_le_Rm : r_max m ≤ R_m := by
          have h1 : (r_max m : ℝ) ≤ δ_eff / (24 * a_m) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          exact_mod_cast h1.trans hR_low
        have hsep_4R : ∀ i j : Fin n, i ≠ j → 4 * R_m + 3 ≤ torusInfDist M_m (σ i) (σ j) := by
          intro i j hij
          have h1 := hsep i j hij
          have h2 : ((4 * R_m + 3 : ℕ) : ℝ) * a_m ≤ δ_eff / 3 := by
            push_cast
            linarith [hRa_le, ha_sm]
          have h3 : ((4 * R_m + 3 : ℕ) : ℝ) * a_m ≤
              (torusInfDist M_m (σ i) (σ j) : ℝ) * a_m := by
            rw [mul_comm] at h1
            linarith
          exact_mod_cast le_of_mul_le_mul_right h3 ha_m
        rw [ymExpect4D_centred_prod_eq_annulusCondCentred_prod G_sc hs_cont (β_sc m) hR1 hr_le_Rm
          σ hsep_4R (fun i ↦ ψ_sc (αs i) m) (fun i z ↦ hψ_cont (αs i) m z)
          (fun i z U₁ U₂ hU ↦ hψ_loc (αs i) m z U₁ U₂ hU)]
        obtain ⟨G_joint, Y, hG_meas, hY_nn, hmaj, hY_int, hY_mgf, hlf_m⟩ := hm_w σ hsep
        have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
        have hB_int : Integrable (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m))
            (linkHaar4D G_sc (cube4 M_m)) :=
          hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
        set μ := linkHaar4D G_sc (cube4 M_m)
        set X : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ := fun i ↦
          annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc (αs i) m) (σ i)
        have hX_cont : ∀ i : Fin n, Continuous (X i) := fun i ↦
          continuous_annulusCondCentred G_sc hs_cont (β_sc m) (hψ_cont (αs i) m) (σ i)
        have hψ_bdd_z : ∀ (i : Fin n) (U : Link4D (cube4 M_m) → G_sc),
            |ψ_sc (αs i) m (σ i) U| ≤ B_raw (αs i) m := fun i U ↦ by
          have h := hψ_shift (αs i) m 0 (σ i) ((shiftConfig (σ i)).symm U)
          rw [zero_add, MeasurableEquiv.apply_symm_apply] at h
          rw [h]
          exact hψ_bdd (αs i) m ((shiftConfig (σ i)).symm U)
        have hX_glob : ∀ (i : Fin n) (U : Link4D (cube4 M_m) → G_sc),
            |X i U| ≤ 2 * B_raw (αs i) m := fun i U ↦
          (abs_annulusCondCentred_le_of_goodEvent G_sc hs_cont (β_sc m) M_m R_m (σ i)
            (ψ_sc (αs i) m) (hψ_cont (αs i) m) (hψ_shift (αs i) m) (hB_nn (αs i) m)
            (hψ_bdd_z i)).1 U
        set f_abs : (Link4D (cube4 M_m) → G_sc) → ℝ := fun U ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U * ∏ i : Fin n, |X i U|
        have hf_abs_int : Integrable f_abs μ :=
          (hB_cont.mul (continuous_finsetProd Finset.univ fun i _ ↦ (hX_cont i).abs)
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have htri : |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (fun U ↦ ∏ i : Fin n, X i U)| ≤
            (∫ U, G_joint.indicator f_abs U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) +
            (∫ U, G_jointᶜ.indicator f_abs U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) := by
          unfold ymExpect4D
          rw [abs_div, abs_of_pos hZ_pos, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hZ_pos.le
          have h1 : |∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                (∏ i : Fin n, X i U) ∂μ| ≤ ∫ U, f_abs U ∂μ := by
            have ha1 := abs_integral_le_integral_abs
              (f := fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                ∏ i : Fin n, X i U) (μ := μ)
            refine ha1.trans_eq (integral_congr_ae (Eventually.of_forall fun U ↦ ?_))
            dsimp only [f_abs]
            have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
            rw [abs_mul, abs_of_pos hw, Finset.abs_prod]
          have hsum : (∫ U, f_abs U ∂μ) =
              (∫ U, G_joint.indicator f_abs U ∂μ) + (∫ U, G_jointᶜ.indicator f_abs U ∂μ) := by
            have hpt : f_abs = fun U ↦ G_joint.indicator f_abs U + G_jointᶜ.indicator f_abs U :=
              funext fun U ↦ (congrFun (Set.indicator_self_add_compl G_joint f_abs) U).symm
            conv_lhs => rw [hpt]
            exact integral_add (hf_abs_int.indicator hG_meas) (hf_abs_int.indicator hG_meas.compl)
          linarith
        -- Good-event part via `WJMC1` multi-site Weibull product bound:
        set C_pre : ℝ := ∏ i : Fin n,
          (c_weib (αs i) * (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) *
            ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))
        have hC_pre_nn : 0 ≤ C_pre := Finset.prod_nonneg fun i _ ↦ by
          have h1 := hc_weib (αs i)
          have h2 : (0 : ℝ) ≤ (L_weib (αs i) : ℝ) ^ (L_weib (αs i)) :=
            pow_nonneg (Nat.cast_nonneg _) _
          positivity
        have hgood_pt : ∀ U : Link4D (cube4 M_m) → G_sc,
            G_joint.indicator f_abs U ≤
              C_pre * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U) := by
          intro U
          by_cases hU : U ∈ G_joint
          · simp only [Set.indicator_of_mem hU, f_abs]
            have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
            have h1 : (∏ i : Fin n, |X i U|) ≤
                ∏ i : Fin n, (c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) :=
              Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hmaj i U hU)
            have h2 : (∏ i : Fin n, (c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i)))) =
                (∏ i : Fin n, c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))) *
                  (∏ i : Fin n, (Y i U) ^ (L_weib (αs i))) :=
              Finset.prod_mul_distrib
            have h3 := prod_pow_le_prod_self_pow_mul_exp_sum_mgfw
              (fun i ↦ L_weib (αs i)) (fun i ↦ Y i U) (fun i ↦ hY_nn i U hU)
            have hcr_nn : 0 ≤ ∏ i : Fin n,
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) :=
              Finset.prod_nonneg fun i _ ↦ mul_nonneg (hc_weib (αs i)) (by positivity)
            have hC_eq : (∏ i : Fin n, c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))) *
                (∏ i : Fin n, (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) = C_pre := by
              dsimp only [C_pre]; rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
            have hprod_le : (∏ i : Fin n, |X i U|) ≤ C_pre * Real.exp (∑ i : Fin n, Y i U) := by
              calc (∏ i : Fin n, |X i U|)
                  ≤ (∏ i : Fin n, c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))) *
                      (∏ i : Fin n, (Y i U) ^ (L_weib (αs i))) := by rwa [h2] at h1
                _ ≤ (∏ i : Fin n, c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))) *
                      ((∏ i : Fin n, (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) *
                        Real.exp (∑ i : Fin n, Y i U)) := mul_le_mul_of_nonneg_left h3 hcr_nn
                _ = C_pre * Real.exp (∑ i : Fin n, Y i U) := by rw [← mul_assoc, hC_eq]
            have hmul := mul_le_mul_of_nonneg_left hprod_le hw.le
            linarith
          · simp only [Set.indicator_of_notMem hU, mul_zero, le_rfl]
        have hgood_int := integral_mono (hf_abs_int.indicator hG_meas)
          (hY_int.const_mul C_pre) hgood_pt
        rw [integral_const_mul] at hgood_int
        have hgood_div := div_le_div_of_nonneg_right hgood_int hZ_pos.le
        rw [mul_div_assoc] at hgood_div
        have hgood_le1 : (∫ U, G_joint.indicator f_abs U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) ≤
            C_pre * M_mgf ^ n :=
          hgood_div.trans (mul_le_mul_of_nonneg_left hY_mgf hC_pre_nn)
        have hgood_le2 : C_pre * M_mgf ^ n ≤
            (∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i))) *
              (Nat.factorial n : ℝ) ^ 2 := by
          have hMn : M_mgf ^ n = ∏ _i : Fin n, M_mgf := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hC_comb : C_pre * M_mgf ^ n =
              ∏ i : Fin n, (c_weib (αs i) * M_mgf * (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) *
                ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) := by
            dsimp only [C_pre]; rw [hMn, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
          rw [hC_comb]
          have hprod_R :
              (∏ i : Fin n, (c_weib (αs i) * M_mgf * (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) *
                  ((R_m : ℝ)⁻¹) ^ (p_uv (αs i))) ≤
                ∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i)) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
            · have h1 := hc_weib (αs i)
              have h2 : 0 ≤ M_mgf := by linarith
              have h3 : (0 : ℝ) ≤ (L_weib (αs i) : ℝ) ^ (L_weib (αs i)) :=
                pow_nonneg (Nat.cast_nonneg _) _
              positivity
            · dsimp only [C_loc]
              have hp : ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) ≤
                  (24 : ℝ) ^ (p_uv (αs i)) * (a_m / δ_eff) ^ (p_uv (αs i)) := by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (by positivity) hR_inv (p_uv (αs i))
              have hpre_nn : 0 ≤ c_weib (αs i) * M_mgf * (L_weib (αs i) : ℝ) ^ (L_weib (αs i)) := by
                have h1 := hc_weib (αs i); have h2 : 0 ≤ M_mgf := by linarith
                have h3 : (0 : ℝ) ≤ (L_weib (αs i) : ℝ) ^ (L_weib (αs i)) :=
                  pow_nonneg (Nat.cast_nonneg _) _
                positivity
              have hm := mul_le_mul_of_nonneg_left hp hpre_nn
              linarith
          have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 :=
            one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n))
          have hrhs_nn : 0 ≤ ∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i)) :=
            Finset.prod_nonneg fun i _ ↦ mul_nonneg (hC_loc_nn (αs i)) (by positivity)
          calc (∏ i : Fin n, (c_weib (αs i) * M_mgf * (L_weib (αs i) : ℝ) ^ (L_weib (αs i))) *
                  ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)))
              ≤ ∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i)) := hprod_R
            _ = (∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i))) * 1 :=
                (mul_one _).symm
            _ ≤ (∏ i : Fin n, C_loc (αs i) * (a_m / δ_eff) ^ (p_uv (αs i))) *
                  (Nat.factorial n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hfac_ge1 hrhs_nn
        -- Bad-event part on `G_jointᶜ`:
        have hbad_le : (∫ U, G_jointᶜ.indicator f_abs U ∂μ) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) ≤
            C_span * Real.exp (-(κ_eff * δ_eff / a_m)) := by
          set P_B : ℝ := ∏ i : Fin n, 2 * B_raw (αs i) m
          have hPB_nn : 0 ≤ P_B :=
            Finset.prod_nonneg fun i _ ↦ mul_nonneg zero_le_two (hB_nn (αs i) m)
          have hf_ind_int : Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U) μ := by
            have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
                G_jointᶜ.indicator (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m)) := by
              funext U; by_cases hU : U ∈ G_joint
              · have hnc : U ∉ G_jointᶜ := fun hc ↦ hc hU
                simp only [Set.indicator_of_notMem hnc, mul_zero]
              · have hc : U ∈ G_jointᶜ := hU
                simp only [Set.indicator_of_mem hc, mul_one]
            rw [heq]; exact hB_int.indicator hG_meas.compl
          have hbad_pt : ∀ U, G_jointᶜ.indicator f_abs U ≤
              P_B * (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
            by_cases hU : U ∈ G_joint
            · have hnc : U ∉ G_jointᶜ := fun hc ↦ hc hU
              simp only [Set.indicator_of_notMem hnc, mul_zero, le_rfl]
            · have hc : U ∈ G_jointᶜ := hU
              simp only [Set.indicator_of_mem hc, f_abs, mul_one]
              have hw : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := Real.exp_pos _
              have hp : (∏ i : Fin n, |X i U|) ≤ P_B :=
                Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hX_glob i U)
              have hm := mul_le_mul_of_nonneg_left hp hw.le
              linarith
          have hm := integral_mono (hf_abs_int.indicator hG_meas.compl)
            (hf_ind_int.const_mul P_B) hbad_pt
          rw [integral_const_mul] at hm
          have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
          rw [mul_div_assoc] at hdiv
          have hlf_step := hdiv.trans (mul_le_mul_of_nonneg_left hlf_m hPB_nn)
          -- the large-field factor at the rate `γ_lf / 24`
          have hexp_le : Real.exp (-(γ_lf * (R_m : ℝ))) ≤
              Real.exp (-(γ_lf / 24 * δ_eff / a_m)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hR_low hγ_lf.le
            have h2 : γ_lf * (δ_eff / (24 * a_m)) = γ_lf / 24 * δ_eff / a_m := by ring
            linarith
          -- the raw bounds grow more slowly than the other half of that rate
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have ha_ne : a_m ≠ 0 := ha_m.ne'
          have hPB_le : P_B ≤ (2 : ℝ) ^ n * Real.exp (γ_lf / 48 * δ_eff / a_m) := by
            have h1 : P_B ≤
                ∏ _i : Fin n, 2 * Real.exp (γ_lf / 48 * δ_eff / (n : ℝ) / a_m) :=
              Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg zero_le_two (hB_nn (αs i) m))
                (fun i _ ↦ mul_le_mul_of_nonneg_left (hB_m i) zero_le_two)
            have h2 : (∏ _i : Fin n, 2 * Real.exp (γ_lf / 48 * δ_eff / (n : ℝ) / a_m)) =
                (2 : ℝ) ^ n * Real.exp (γ_lf / 48 * δ_eff / a_m) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
                ← Real.exp_nat_mul]
              congr 2
              field_simp
            exact h1.trans h2.le
          have hsplit : Real.exp (γ_lf / 48 * δ_eff / a_m) *
              Real.exp (-(γ_lf / 24 * δ_eff / a_m)) = Real.exp (-(κ_eff * δ_eff / a_m)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [κ_eff]; ring
          have h_a := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le hClf_nn) hPB_nn
          have h_b := mul_le_mul_of_nonneg_right hPB_le
            (mul_nonneg hClf_nn (Real.exp_pos (-(γ_lf / 24 * δ_eff / a_m))).le)
          have h_c : ((2 : ℝ) ^ n * Real.exp (γ_lf / 48 * δ_eff / a_m)) *
                (C_lf_joint * Real.exp (-(γ_lf / 24 * δ_eff / a_m))) =
              C_span * Real.exp (-(κ_eff * δ_eff / a_m)) := by
            dsimp only [C_span]; rw [← hsplit]; ring
          exact (hlf_step.trans (h_a.trans h_b)).trans h_c.le
        exact htri.trans (add_le_add (hgood_le1.trans hgood_le2) hbad_le)
      have hrob := latticeMixedSiteCorr_shell_bound_of_multipole_polymer F_sc.wilsonPlaq
        (twoLoopTorusSide M₁ K) r_max ha₀ hκ_pos (twoLoopSpacing ℓ_conf M₁) β_sc ha_eq
        hr_zero hIR (fun i ↦ c_amp (αs i)) (fun i ↦ C_loc (αs i))
        (fun i ↦ p_uv (αs i)) (fun m i ↦ ψ_sc (αs i) m) hδ_eff_pos C_span hbnd
      filter_upwards [hrob] with m hm y hy_sh hy_bl
      have hy_eff : y ∈ offDiagShell4D n δ_eff := fun i j hij ↦
        le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
      refine (hm y hy_eff hy_bl).trans ?_
      dsimp only [M_shell_sc]
      set D_nat : ℕ := ∑ i : Fin n, p_uv (αs i)
      have hDz : (∑ i : Fin n, (p_uv (αs i) : ℤ)) = (D_nat : ℤ) := by
        dsimp only [D_nat]; push_cast; rfl
      rw [hDz]
      have huv_cap := min_uv_cap_inv_pow_le_zpow_shell_mgfw hr_uv hδ D_nat
      have hpow_prod : (max 1 r_UV⁻¹) ^ D_nat =
          ∏ i : Fin n, (max 1 r_UV⁻¹) ^ (p_uv (αs i)) :=
        pow_sum_eq_prod_pow_mgfw Finset.univ (max 1 r_UV⁻¹) (fun i ↦ p_uv (αs i))
      have hprod_raw : (∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) ≤
          ∏ i : Fin n, max 1 (|c_amp (αs i)| * C_loc (αs i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (abs_nonneg _) (hC_loc_nn (αs i)))
          (fun i _ ↦ le_max_right 1 _)
      have hprod_comb :
          (∏ i : Fin n, max 1 (|c_amp (αs i)| * C_loc (αs i))) * (max 1 r_UV⁻¹) ^ D_nat =
            ∏ i : Fin n, A_chan (αs i) := by
        rw [hpow_prod, ← Finset.prod_mul_distrib]
      have hraw_nn : 0 ≤ ∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i) :=
        Finset.prod_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hC_loc_nn (αs i))
      have hmax_nn : 0 ≤ (max 1 r_UV⁻¹) ^ D_nat := by positivity
      have hsh_nn : 0 ≤ 1 + δ ^ (-(D_nat : ℤ)) := by
        linarith [zpow_nonneg hδ.le (-(D_nat : ℤ))]
      have hstep_a :
          (∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              δ_eff ^ (-(D_nat : ℤ)) ≤
            (∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              ((max 1 r_UV⁻¹) ^ D_nat * (1 + δ ^ (-(D_nat : ℤ)))) :=
        mul_le_mul_of_nonneg_left huv_cap (mul_nonneg hraw_nn (sq_nonneg _))
      have hstep_b :
          (∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) * (max 1 r_UV⁻¹) ^ D_nat ≤
            ∏ i : Fin n, A_chan (αs i) := by
        rw [← hprod_comb]
        exact mul_le_mul_of_nonneg_right hprod_raw hmax_nn
      have hstep_c := mul_le_mul_of_nonneg_right hstep_b
        (mul_nonneg (sq_nonneg (Nat.factorial n : ℝ)) hsh_nn)
      have hreassoc1 :
          (∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              ((max 1 r_UV⁻¹) ^ D_nat * (1 + δ ^ (-(D_nat : ℤ)))) =
            ((∏ i : Fin n, |c_amp (αs i)| * C_loc (αs i)) * (max 1 r_UV⁻¹) ^ D_nat) *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(D_nat : ℤ)))) := by ring
      have hreassoc2 :
          (∏ i : Fin n, A_chan (αs i)) *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(D_nat : ℤ)))) =
            (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(D_nat : ℤ))) := by ring
      linarith
  refine ⟨hC_ge1, hshell, ?_⟩
  intro S_mix hZero hBnd n αs δ hδ F hsupp
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [hZero αs F]
    have hint0 : (∫ x : SpacetimeN 0, ‖F.1 x‖) = ‖F.1 0‖ := by
      have hconst : (fun x : SpacetimeN 0 ↦ ‖F.1 x‖) = fun _ ↦ ‖F.1 0‖ :=
        funext fun x ↦ congrArg (fun z ↦ ‖F.1 z‖) (Subsingleton.elim x 0)
      rw [hconst, integral_const]
      have hvol1 : (volume : Measure (SpacetimeN 0)).real Set.univ = 1 := by
        change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure Spacetime4)) Set.univ).toReal = 1
        rw [Measure.pi_univ]; simp
      rw [hvol1, one_smul]
    rw [hint0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Nat.factorial_zero,
      Nat.cast_one, one_pow, neg_zero, zpow_zero, one_mul]
    nlinarith [norm_nonneg (F.1 0)]
  · have hb := hBnd n αs hδ F hsupp
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ norm_nonneg _))
    set P_A : ℝ := ∏ i : Fin n, A_chan (αs i)
    set D_z : ℤ := ∑ i : Fin n, (p_uv (αs i) : ℤ)
    have hPA_ge1 : 1 ≤ P_A := by
      calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∏ i : Fin n, A_chan (αs i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun i _ ↦ hA_ge1 (αs i))
    have hfac2_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 :=
      one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n))
    have hδ_nn : 0 ≤ δ ^ (-D_z) := zpow_nonneg hδ.le _
    have hM_nn : 0 ≤ M_shell_sc n αs δ := by
      dsimp only [M_shell_sc]; positivity
    have hmax_eq : max 0 (max 0 (M_shell_sc n αs δ) + 1) = P_A * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-D_z)) + 2 := by
      rw [max_eq_right hM_nn, max_eq_right (by linarith)]
      dsimp only [M_shell_sc, P_A, D_z]; ring
    rw [hmax_eq]
    have hC_prod : (∏ i : Fin n, C_chan (αs i)) = (3 : ℝ) ^ n * P_A := by
      dsimp only [C_chan, P_A]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn_pos
    rw [hC_prod]
    have hstep1 : P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) + 2 ≤
        3 * P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) := by
      have h1 : 1 ≤ P_A * (Nat.factorial n : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hPA_ge1 hfac2_ge1
      have hsh1 : 1 ≤ 1 + δ ^ (-D_z) := by linarith
      have hprod1 : 1 ≤ P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) :=
        one_le_mul_of_one_le_of_one_le h1 hsh1
      linarith
    have hstep2 : 3 * P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) ≤
        (3 : ℝ) ^ n * P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) := by
      have hnn : 0 ≤ P_A * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) := by positivity
      have hm := mul_le_mul_of_nonneg_right h3_le hnn
      linarith
    exact hstep1.trans hstep2

private lemma latticeMixedSchwinger_perm_symm_mgfw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a : ℝ) (n : ℕ)
    (φ : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) (schwartzPermN n σ F) =
      latticeMixedSchwinger s β (cube4 M) a n φ F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have he_app : ∀ x : SpacetimeN n, e x = permEquivN n σ x := by
    intro x; funext k
    change (Equiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm) x k = x (σ k)
    simp [Equiv.piCongrLeft]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
    (hmp.integral_comp' (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β (cube4 M) a n φ y : ℝ) : ℂ)))
  have hF_eq : schwartzPermN n σ F x = F (e x) := by
    change F (permEquivN n σ x) = F (e x)
    rw [he_app x]
  have hcorr_eq : latticeMixedSiteCorr s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) x =
      latticeMixedSiteCorr s β (cube4 M) a n φ (e x) := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    congr 1; funext U
    have hcell : ∀ k : Fin n, cellIdx a n (e x) k = cellIdx a n x (σ k) := fun k ↦ by
      rw [he_app x]; rfl
    simp_rw [hcell]
    refine (Equiv.prod_comp σ (fun i : Fin n ↦
      φ (σ.symm i) (idxSite (cube4 M) (cellIdx a n x i)) U)).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  rw [hF_eq, hcorr_eq]

/-- **`MGFW2-gap1` (`mcGapClause_of_former`), added 2026-11-29 (the stake page, 9W.3).** The
    clustering clause in the form it had until that date (constants that converge to
    `K_mesh x`) gives the clause in its present form (constants bounded, up to the error, by
    the larger of `K_mesh x` and the variance of the member). -/
theorem mcGapClause_of_former {ι : Type*} {θ_sign : ι → ℝ}
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (K_mesh : (MCPChain ι →₀ ℝ) → ℝ) {Δ_full δ_mesh : ℝ}
    (hformer : ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq m) θ_sign x x -
          (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m := by
  intro x n
  obtain ⟨κ_m, e_m, hκ, he, hev⟩ := hformer x n
  have hκ0 : Tendsto (fun m : ℕ ↦ |κ_m m - K_mesh x|) atTop (𝓝 0) := by
    have h := (hκ.sub_const (K_mesh x)).abs
    rw [sub_self, abs_zero] at h
    exact h
  have he0 : Tendsto (fun m : ℕ ↦ |e_m m| + |κ_m m - K_mesh x|) atTop (𝓝 0) := by
    have h := he.abs.add hκ0
    rw [abs_zero, add_zero] at h
    exact h
  refine ⟨κ_m, fun m ↦ |e_m m| + |κ_m m - K_mesh x|, he0,
    Filter.Eventually.of_forall fun m ↦ ?_, ?_⟩
  · have h1 : κ_m m ≤ K_mesh x + |κ_m m - K_mesh x| := by
      linarith [le_abs_self (κ_m m - K_mesh x)]
    have h2 := le_max_left (K_mesh x)
      (mcForm (S_seq m) θ_sign x x -
        (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2)
    linarith [abs_nonneg (e_m m)]
  · filter_upwards [hev] with m hm
    linarith [le_abs_self (e_m m), abs_nonneg (κ_m m - K_mesh x)]

/-- **`MGFW2-gap2` (`mcGapE_along_subsequence`), added 2026-11-29 (the stake page, 9W.3).** The
    clustering clause, along a subsequence on which the families converge, in the form
    `mcOffDiag_hasMassGap_of_mesh_limit` asks: constants that converge, to the larger of
    `K_mesh x` and the variance of the limit. -/
theorem mcGapE_along_subsequence {ι : Type*} {θ_sign : ι → ℝ}
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hconv : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq (ν k) n αs F) atTop (𝓝 (S_mix n αs F)))
    (K_mesh : (MCPChain ι →₀ ℝ) → ℝ) {Δ_full δ_mesh : ℝ}
    (hgapE : ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq m) θ_sign x x -
          (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_k e_k : ℕ → ℝ,
      Tendsto κ_k atTop (𝓝 (max (K_mesh x)
        (mcForm S_mix θ_sign x x -
          (mcForm S_mix θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2))) ∧
      Tendsto e_k atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
        |mcForm (S_seq (ν k)) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq (ν k)) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_k k * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_k k := by
  have hform : ∀ x y : MCPChain ι →₀ ℝ,
      Tendsto (fun k : ℕ ↦ mcForm (S_seq (ν k)) θ_sign x y) atTop
        (𝓝 (mcForm S_mix θ_sign x y)) := by
    intro x y
    simp_rw [mcForm_apply]
    refine tendsto_finsetSum x.support fun P _ ↦ tendsto_finsetSum y.support fun Q _ ↦ ?_
    have hpv : ∀ A B : MCPChain ι,
        Tendsto (fun k : ℕ ↦ (mcPairVal (S_seq (ν k)) θ_sign A B).re)
          atTop (𝓝 ((mcPairVal S_mix θ_sign A B).re)) := fun A B ↦ by
      unfold mcPairVal
      exact (Complex.continuous_re.tendsto _).comp
        ((hconv (A.1 + B.1) (mcPairChan A B) _).const_mul _)
    exact (((hpv P Q).add (hpv Q P)).div_const 2).const_mul (x P * y Q)
  intro x n
  obtain ⟨κ_m, e_m, he_lim, hκ_le, hev_m⟩ := hgapE x n
  have hvar := (hform x x).sub ((hform x (Finsupp.single (mcVac ι) 1)).pow 2)
  have hmax := (tendsto_const_nhds (x := K_mesh x)).max hvar
  have he' := (he_lim.comp hν.tendsto_atTop).mul_const
    (Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + 1)
  rw [zero_mul] at he'
  refine ⟨fun k ↦ max (K_mesh x)
      (mcForm (S_seq (ν k)) θ_sign x x -
        (mcForm (S_seq (ν k)) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2),
    fun k ↦ e_m (ν k) * (Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + 1), hmax, he', ?_⟩
  filter_upwards [hν.tendsto_atTop.eventually hκ_le, hν.tendsto_atTop.eventually hev_m]
    with k hk1 hk2
  have hE0 : 0 ≤ Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) := (Real.exp_pos _).le
  have hk3 := mul_le_mul_of_nonneg_right hk1 hE0
  linarith

/-- **`MGFW2b` (`subExpMGF_cover_to_quotient_schwinger_and_shell_growth`):**
    `#395`- & `[W1-3]`-sound replacement for `#589 MCGS3a`: routes multi-channel cover-to-quotient
    extraction exclusively through `MGFW2a` (`mcJointWeibull_shell_and_e0prime_of_annulus_mgf`),
    retiring uniform sup-norm `hcov_good`, single-site linear `d_α ≥ 8` MGF, and single-site
    Holder `(n L)!`. -/
theorem subExpMGF_cover_to_quotient_schwinger_and_shell_growth
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (P_full : CurvatureRenormTower4D)
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {γ_lf M_mgf r_UV : ℝ} (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                      (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full : 0 < Δ_full) (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * C_loc α) * (max 1 r_UV⁻¹) ^ (p_uv α)
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_G : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      max 0 ((∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) + 1) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν k)
      let β'_G := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν k)
      let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_G k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D P_full ν
      let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
          Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
        fun α k ↦
          have : NeZero (N'_lat k) := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          centredShiftScale F_sc.wilsonPlaq
            (c_amp α * (a'_lat k)⁻¹ ^ (p_uv α))
            (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
      StrictMono ν ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
                F_s.1 -
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (αs i) k) F_s.1)
            atTop (𝓝 0)) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              y| ≤ M_shell_G n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤
              (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
                (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) *
                ∫ x : SpacetimeN n, ‖F_s.1 x‖) ∧
        ∃ hmc_os : MCOffDiagOSHyp S_mix θ_sign,
          Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full := by
  intro C_loc A_chan C_chan M_shell_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α := fun α ↦ by
    have hA : 1 ≤ A_chan α :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (one_le_pow₀ (le_max_left 1 _))
    dsimp only [C_chan]; linarith
  refine ⟨hC_ge1, ?_⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have hN_pos_all : ∀ m : ℕ, 0 < N_lat m := fun m ↦ twoLoopTorusSide_pos hM₁ K m
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos_all m).ne'⟩
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR_all := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  let φ_0pp_all : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m))
  let φ_G_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp_all P_full α m
  let φ_sc_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a_lat m)⁻¹ ^ (p_uv α)) (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc r_max_sc hr_sc_zero L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
    hψ_shift hψ_bdd hψ_loc hweib_joint
  let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
    (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) + 1
  have hbr := mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII F_sc π_G L.carrier.wilsonPlaq
    N_lat a_lat ha_props.1 hIR_all β_G β_sc hδ_Z L_box q_ord C_mon φ_G_all φ_tamed φ_sc_all
    M_shell_sc huv.2.1 hbridge1_loc hbridge2 hν₀
  have hM_shell_ν₀ : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat (ν₀ k) : ℝ) * a_lat (ν₀ k) / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k)))
          (a_lat (ν₀ k)) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
            (subseqRenormTower4D P_full ν₀) (αs i) k) y| ≤ M_shell_G n αs δ := by
    intro n αs δ hδ
    filter_upwards [hbr.2.1 n αs hδ] with k hk y hy_sh hy_bl
    have hfun : (fun i : Fin n ↦ latticeChannelObs4D L.carrier F_faith.rep
        (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
        (subseqRenormTower4D P_full ν₀) (αs i) k) =
        fun i ↦ φ_G_all (αs i) (ν₀ k) :=
      funext fun i ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν₀
        (αs i) k
    rw [hfun]
    exact hk y hy_sh hy_bl
  obtain ⟨_hΛ_pos, μ, hμ, hν, _hN_pos, hN_even, ha'_pos, ha'_zero, hIR', _hβ_pos, _hβ_top,
    _hbase, ⟨S_mix, hLat_mix0, hM_shell0, hS_scal, hS_shift, hS_zero, hS_shell0⟩⟩ :=
    layer3B_multichannel_subseq_and_parametric_jw2 L F_faith hℓ hβc hδ_lo hδ_zero K hK_top
      hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF hLat_af_ν₀
      (subseqRenormTower4D P_full ν₀) M_shell_G hM_shell_ν₀
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp := fun k : ℕ ↦ φ_0pp_all (ν k)
  let renorm' := subseqRenormTower4D P_full ν
  have hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1)
        atTop (𝓝 (S_mix n αs F_s)) := hLat_mix0
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k = φ_G_all α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν α k
  have hdiff_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
            F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hbr.2.2 n αs F_s).comp hμ.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ φ_G_all (αs i) (ν k)) =
        fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k :=
      funext fun i ↦ (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_apply]
    change latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ φ_G_all (αs i) (ν k)) F_s.1 -
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1 = _
    rw [hf]
  have hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    huv.2.2 S_mix hS_zero hS_shell0
  have hReal_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0 := by
    intro n αs F_s hFim
    have ht_im := (Complex.continuous_im.tendsto _).comp (hLat_mix n αs F_s)
    have hlat_im : ∀ k : ℕ,
        (latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1).im = 0 :=
      fun k ↦ latticeMixedSchwinger_im_eq_zero L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (a'_lat k) n _ F_s.1 hFim
    exact tendsto_nhds_unique ht_im (tendsto_const_nhds.congr fun k ↦ (hlat_im k).symm)
  have hPerm_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s := by
    intro n αs σ F_s
    refine tendsto_nhds_unique (hLat_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s))
      ((hLat_mix n αs F_s).congr fun k ↦ ?_)
    exact (latticeMixedSchwinger_perm_symm_mgfw L.carrier.wilsonPlaq (β'_G k) (a'_lat k) n
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) σ
      F_s.1).symm
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hobs_laws := fun α k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' α k
  let r_chan : FullChannelIdx4D → ℕ → ℕ := fun α k ↦
    channelLocalityRadius4D (fun _ ↦ 1) renorm'.r_mix α k
  have hr_chan_zero : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ (r_chan α k : ℝ) * a'_lat k) atTop (𝓝 0) :=
    fun α ↦ channelLocalityRadius4D_tendsto_zero ha'_pos ha'_zero (by simpa using ha'_zero) α
  have hdiff_refl_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hdiff_refl n αs F_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_all (αs i) (ν k))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
          (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) :=
      funext fun i ↦ congrArg (cellRefl0SymPartner (θ_sign (αs i))) (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_apply]
    change latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_all (αs i) (ν k))) F_s.1 -
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1 = _
    rw [hf]
  have hrefl_sc_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) :=
    fun n αs F_s ↦ (hrefl_sc_asymp n αs F_s).comp hν.tendsto_atTop
  have hS_seq_conv : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq_full (ν k) n αs F_s) atTop (𝓝 (S_mix n αs F_s)) := by
    intro n αs F_s
    have h1 := (hS_seq_diff n αs F_s).comp hν.tendsto_atTop
    have hsc_lim : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1) atTop (𝓝 (S_mix n αs F_s)) := by
      have h := (hLat_mix n αs F_s).sub (hdiff_ν n αs F_s)
      rw [sub_zero] at h
      exact h.congr fun k ↦ by ring
    have h := h1.add hsc_lim
    rw [zero_add] at h
    exact h.congr fun k ↦ sub_add_cancel _ _
  have hgapE_ν :=
    mcGapE_along_subsequence S_seq_full S_mix hν hS_seq_conv K_mesh hgapE_full
  have hShell_ex : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤ B * ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    fun n αs {δ} hδ ↦ ⟨max 0 (M_shell_G n αs δ), le_max_left 0 _, hS_shell0 n αs hδ⟩
  have hmclu2c := mixed_cellRefl0_schwinger_and_os_gap_transfer N'_lat hN_even a'_lat β'_G
    (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' L.carrier.continuous_wilsonPlaq
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv F_sc.wilsonPlaq
    (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
    (fun α k ↦ φ_sc_all α (ν k)) r_chan hr_chan_zero
    (fun α k x U V hUV ↦ (hobs_laws α k).2.2.1 x U V hUV)
    (fun α k x ↦ (hobs_laws α k).2.2.2 x) θ_sign hθ_sq S_mix hLat_mix hdiff_ν hdiff_refl_ν
    hrefl_sc_ν hS_zero hS_shift hShell_ex hΔ_full hδ_mesh
    (fun x ↦ max (K_mesh x) (mcForm S_mix θ_sign x x -
      (mcForm S_mix θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2))
    (fun k ↦ S_seq_full (ν k))
    hS_seq_conv hgapE_ν
  have hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s := by
    refine timeRefl_mix_of_asymptotic_cellRefl0 N'_lat a'_lat β'_G ha'_pos
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
      θ_sign hθ_sq S_mix hLat_mix ?_
    intro n αs F_s
    have h := (hLat_mix n αs F_s).sub (hmclu2c.2.2.1 n αs F_s)
    rw [sub_self] at h
    exact h
  exact ⟨μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell0, hS_scal, hReal_mix, hPerm_mix,
    hTimeRefl, hShell_growth, hmclu2c.2.2.2⟩

/-- **`MGFW2c` (`layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope`):**
    `#395`- & `[W1-3]`-sound replacement for `#589 MCGS4a`: plugs `MGFW2b` (joint Weibull MGF)
    directly into `MCGS3b`, `MCLU3b`, `MCUV4c`, and `MCGS2` to inhabit both
    `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope
    {E_ope : OPERemainderExponent4D}
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {γ_lf M_mgf r_UV : ℝ} (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                  (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K)
                    (fun j ↦ rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                      (twoLoopBetaSchedule G L β_cross δβ j)
                      (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
                latticeMixedSiteCorr
                  (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                    (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                  β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
                ε_loc₁ m +
                  |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                    (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                      Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                        (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hdiff_refl :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
          atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0))
    (hward_G :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0))
    {R_0mp t_0mp v_0mp : ℝ} (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp) (hv_0mp : 0 < v_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0)
    (hrefl_0mp : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D .pseudoscalar0mp) *
          a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
      v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    {R_st t_st v_st : ℝ} (hR_st : 0 < R_st) (ht_st : 0 < t_st) (hv_st : 0 < v_st)
    (f_st : SchwartzMap Spacetime4 ℂ)
    (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
    (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0)
    (hrefl_st : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.stress2pp 0 1)) *
          a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (q_norm : ℕ)
    (hSpec_witnesses :
      ∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩;
         IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix) →
      ∀ (sys : MCTensorSO4System S S_mix θ_sign)
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
        let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
          (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
          (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
        let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
        let ch := mcGNSChannelState W_sys hpos_sys
        let Ω_f := mcGNSVacuum W_sys hpos_sys
        let ms := mcGNSState W_sys hpos_sys
        (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
          ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
            ch (embedTag4D (.curvQuad i j k l)) f ≠
              c₀ • ch (embedTag4D .scalar0pp) f +
                c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                  c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∀ f : SchwartzMap Spacetime4 ℂ,
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
            ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
            ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
            (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
        (∀ D : ℕ,
          ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
            (f : Fin D → SchwartzMap Spacetime4 ℂ),
            (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
            (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
            (∀ i : Fin D,
              D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
            (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
        (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν_dir : Fin 4),
          let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
          let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
          Tendsto (fun R_idx : ℕ ↦
            ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
            atTop
            (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m_idx).ne'⟩
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a = .scalar0pp ∧ b = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
                (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
                  (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G)
                (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a b
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope m_idx|) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    subExpMGF_cover_to_quotient_schwinger_and_shell_growth F_sc π_G L F_faith hℓ hβc hδ_lo
      hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF
      hLat_af_ν₀ P_ctr β_sc r_max_sc hr_sc_zero hγ_lf hM_mgf hr_uv L_weib p_uv c_amp c_weib B_raw
      hc_weib hB_nn hB_sub ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc hweib_joint
      hδ_Z L_box q_ord C_mon φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k))
      (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hToBasis_schwinger : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs F_s =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
    intro n αs k_slot F_s
    have hRHS_lim : Tendsto (fun k : ℕ ↦
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1)
        atTop
        (𝓝 (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s)) :=
      tendsto_finsetSum _ fun u _ ↦ (hLat_mix n (Function.update αs k_slot (basisChan u))
        F_s).const_mul _
    refine tendsto_nhds_unique (hLat_mix n αs F_s) (hRHS_lim.congr fun k ↦ ?_)
    rw [latticeMixedSchwinger_apply_siteCorr]
    simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
    rw [← integral_finsetSum _ fun u _ ↦ by
      have hm : AEStronglyMeasurable (fun x : SpacetimeN n ↦
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)) volume :=
        (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          _).aestronglyMeasurable
      exact ((F_s.1.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) n _) hm
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
          (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
    have hpull_F : (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) :
                ℂ))) =
        F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull_F]
    congr 1
    refine Eq.symm ?_
    have hcorr_lin : latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
          (a'_lat k) n (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          toBasis (αs k_slot) u *
            latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      have hfn_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦
          ∏ i : Fin n, φ'_G (αs i) k
            (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support,
            toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U := by
        funext U
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot)]
        have hslot := hToBasis_lat_eq (ν k) (αs k_slot)
          (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x k_slot)) U
        rw [← hobs_eq_ν (αs k_slot) k] at hslot
        rw [hslot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
          Function.update_self, ← hobs_eq_ν (basisChan u) k, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hφ_cont_all : ∀ (β : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k))),
          Continuous (φ'_G β k z) := by
        intro β z
        have hφ0_g : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (g : Site4D (cube4 (N'_lat m)) → G) (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m y (fun e ↦ g e.1 * V e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp m y V :=
          fun _ _ _ _ ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_gauge_inv L.carrier]
        have hφ0_s : ∀ (m : ℕ) (y v : Site4D (cube4 (N'_lat m)))
            (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m (y + v) (shiftConfig v V) = φ'_0pp m y V :=
          fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
        have hφ0_l : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (V₁ V₂ : Link4D (cube4 (N'_lat m)) → G),
            (∀ e : Link4D (cube4 (N'_lat m)), SiteNear4D (cube4 (N'_lat m)) 1 y e.1 →
              V₁ e = V₂ e) → φ'_0pp m y V₁ = φ'_0pp m y V₂ :=
          fun _ y V₁ V₂ hV ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_local L.carrier.wilsonPlaq y V₁ V₂ hV]
        have hφ0_c : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m))), Continuous (φ'_0pp m y) :=
          fun _ y ↦ cont_aff _ _
            (fun w ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq w) y
        exact (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
          hφ0_g hφ0_s hφ0_l hφ0_c renorm' β k).2.2.2 z
      rw [hfn_sum]
      have hexp_sum : ∀ s_set : Finset (Σ s : SectorIdx, Fin (secDim s)),
          ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ s_set, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          ∑ u ∈ s_set, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) := by
        intro s_set
        induction s_set using Finset.cons_induction with
        | empty =>
            simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
              L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) 0
        | cons u₀ t_set hu₀ ih =>
            have hc_head : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                toBasis (αs k_slot) u₀ *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u₀) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            have hc_tail : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                ∑ u ∈ t_set, toBasis (αs k_slot) u *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_finsetSum _ fun u _ ↦
                continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            simp_rw [Finset.sum_cons]
            rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G
                L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) hc_head hc_tail,
              Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
      exact hexp_sum _
    rw [hcorr_lin, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (Complex.ofReal_mul _ _).symm
  have hrot_sc_ν : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0) :=
    fun n us R F ↦ (hrot_sc n us R F).comp hν.tendsto_atTop
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 p_uv hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4 hrot_sc_ν
  have hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
    intro R F_s
    let us : Fin 2 → Σ s : SectorIdx, Fin (secDim s) :=
      ![⟨secScalar, idxScalar⟩, ⟨secPseudo, idxPseudo⟩]
    have hus_chan : (fun k : Fin 2 ↦ basisChan (us k)) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
      funext k; fin_cases k
      · exact hBasis_scalar
      · exact hBasis_pseudo
    have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
        blockSO3Orthogonal R := Subtype.ext rfl
    have hcov : S_mix 2 (fun k ↦ basisChan (us k))
          (offDiagO4N 2 ⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ F_s) =
        ∑ js : (∀ i : Fin 2, Fin (secDim (us i).1)),
          ((∏ i : Fin 2, D_so4 (us i).1 (so4BlockSO3 R) (js i) (us i).2 : ℝ) : ℂ) *
            S_mix 2 (fun i ↦ basisChan ⟨(us i).1, js i⟩) F_s :=
      sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
    rw [hus_chan, hblk_eq] at hcov
    rw [hcov]
    let js₀ : ∀ i : Fin 2, Fin (secDim (us i).1) := fun i ↦ (us i).2
    have huniq : ∀ js : (∀ i : Fin 2, Fin (secDim (us i).1)), js = js₀ := by
      intro js; funext i; fin_cases i
      · exact hSecScalar_dim (js 0)
      · exact hSecPseudo_dim (js 1)
    rw [Finset.sum_eq_single js₀
      (fun js _ hne ↦ (hne (huniq js)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
    have hprod1 : (∏ k : Fin 2, D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
      rw [Fin.prod_univ_two]
      change D_so4 secScalar (so4BlockSO3 R) idxScalar idxScalar *
        D_so4 secPseudo (so4BlockSO3 R) idxPseudo idxPseudo = 1
      rw [hD_scalar, hD_pseudo, mul_one]
    have hjs0_chan : (fun k : Fin 2 ↦ basisChan ⟨(us k).1, js₀ k⟩) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := hus_chan
    rw [hprod1, Complex.ofReal_one, one_mul, hjs0_chan]
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k :=
    fun k ↦ (twoLoopSpacing_properties hℓ hM₁).1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
    intro m_ord ξ₀ i₀ ν_dir G_s _hord
    have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
      (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G
      (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _
      hM_shell_ν m_ord ξ₀ i₀ ν_dir G_s).2.1
    have hw_ν : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
      refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      refine congrArg (fun f ↦ latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k)
        (cube4 (N'_lat k)) (a'_lat k) (m_ord + 1) f G_s.1) (funext fun j ↦ ?_)
      by_cases hj : j = i₀
      · subst hj
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hj]
        exact (hobs_eq_ν (ξ₀ j) k).symm
    have hsum0 := hw_iff.mp hw_ν
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun μ_dir _ ↦ congrArg _ ?_
    apply Subtype.ext; ext x
    change (schwartzDirDerivCLM (slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir)) G_s.1) x =
      (schwartzDirDerivCLM (Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir))
        G_s.1) x
    have hv_eq : slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir) =
        Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir) := by
      funext j; by_cases hj : j = i₀ <;> simp [slotBasisVec, hj]
    rw [hv_eq]
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_G_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G β k (x + v) (shiftConfig v U) = φ'_G β k x U :=
    fun β k ↦ (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
      hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.1
  have hφ0_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)) x) = 0 := by
    intro m x
    unfold rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) L.carrier.wilsonPlaq (β_G m)
      (plaqCubeCellField L.carrier.wilsonPlaq) (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hexp0_all := (mcMixCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_lat β_G base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0).1
  have hmean0_tag : ∀ t : CurvatureChannelTag4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G (embedTag4D t) k 0)) atTop (𝓝 0) := by
    intro t
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hobs_eq_ν]
    exact (hexp0_all t (ν k) 0).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp) (hmean0_tag .pseudoscalar0mp)
    hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1)) (hmean0_tag (.stress2pp 0 1))
    hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos (hν.tendsto_atTop.eventually hrefl_st)).2
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hsite_ope_ν :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((N'_lat k : ℝ) * a'_lat k / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                  (a'_lat k) (n + 2)
                  (fun i ↦ φ'_sc ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) k)
                  x : ℝ) : ℂ) -
              (cid_G a b z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) n (fun j ↦ φ'_sc (γs j) k)
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) (n + 1)
                    (fun i ↦ φ'_sc ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i) k)
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope k| := by
    intro a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
      hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope hsite_ope_ν
  obtain ⟨hExc_weyl, hPoly_exc, hLoop_up, hLoop_lo, hDim_unb, hLoc_noether⟩ :=
    hSpec_witnesses μ hμ S_mix hLat_mix sys hTimeRefl
  have hconv_G_ν : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (φ'_0pp k) n F_s.1)
        atTop (𝓝 (S n F_s)) :=
    fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop
  have hLat_af_ν : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_0pp k) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
    exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
      hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩
  exact layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws hconv_G_ν ho4 hEuclid hgap
    hUrs hc_AF hLat_af_ν renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix _ hM_shell_ν hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm hLoop_up hLoop_lo hDim_unb
    hLoc_noether r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound _ hOPE_rem

/-! ## Section 3 (`MGFW3`). `#395`- & `[W1-2]`..`[W1-5]`-Sound End-to-End Four-Layer Master Weld -/

private lemma faithfulTwoLoopBetaSchedule_pos_mgfw
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (m : ℕ) :
    0 < faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m := by
  unfold faithfulTwoLoopBetaSchedule
  set c₁ : ℝ := faithfulOneLoopSlope F_sc
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁, faithfulOneLoopSlope]
    have hcr_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
  have hdiv : 2 ≤ β_sc₁ / c₁ := (le_div_iff₀ hc₁_pos).mpr hβ_sc₁
  have harg : 1 ≤ β_sc₁ / c₁ + (m : ℝ) * Real.log 2 := by
    have hml : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
    linarith
  have hlog_nn : 0 ≤ Real.log (β_sc₁ / c₁ + (m : ℝ) * Real.log 2) := Real.log_nonneg harg
  have h2loop_nn :
      0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₁ / c₁ + (m : ℝ) * Real.log 2) := by
    positivity
  have hδ := hδ_sc₁_lo m
  linarith

/-- Transparent `#395`-sound Layer-2A sub-exponential MGF hypothesis bundle on a simply-connected
    cover `(G_sc, L_sc, F_sc)` accepting EITHER `USAA3b` rigid-annulus `hmgf + hlf` OR
    `Covariant §45 SDSM3`-compatible stopping-domain `stopCondCentred` `hmgf_stop + hlf`, paired
    with midpoint isotropic approximation, coarse iterated AF, and 4-point Ursell non-Gaussianity.
    Zero uniform sup-norm `hcov_good`/`hosc_good`. -/
def CoverSubExpMGFLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf C_lf δ_uv : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 ≤ C_lf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (m R : ℕ), MeasurableSet (G_good m R)) ∧
    ((∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R) (fun U ↦
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∨
      (∃ stopCentred : ∀ m : ℕ, ℕ → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
        (∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          Measurable (stopCentred m R z)) ∧
        (∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
          |stopCentred m R z U| ≤ 2) ∧
        (∀ (m R : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))) (k : ℕ),
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ |stopCentred m R z U| ^ k) =
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ |stopCentred m R 0 U| ^ k)) ∧
        (∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin k, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i : Fin k, centred F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (plaqCubeCellField F_sc.wilsonPlaq) (σ i) U) =
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i : Fin k, stopCentred m
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) (σ i) U)) ∧
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (G_good m R) (fun U ↦
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |stopCentred m R 0 U|))) ≤ M_mgf))) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- Transparent `[W1-3]`-sound Layer-3B multi-channel joint sum-of-Weibulls MGF, Bridge I/II,
    `SO(4)` covariance, Ward identity, excited-channel witnesses, and short-distance OPE
    hypothesis bundle consumed by `MGFW2c`. Zero uniform sup-norm `hcov_good` and zero
    single-site linear `d_α ≥ 8` MGF. -/
def Layer3BSubExpMGFWardOPEHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ : ℝ) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (r_max_sc : ℕ → ℕ) (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (δ_Z : ℝ) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (Δ_full δ_mesh : ℝ) (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d') ∧
    Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    0 < δ_Z ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                      (δ_Z / 2))))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    0 < Δ_full ∧ Δ_full ≤ Δ ∧ 0 < δ_mesh ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0)) ∧
    (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D .pseudoscalar0mp) *
              a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.stress2pp 0 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      let ms := mcGNSState W_sys hpos_sys
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
    0 < r_base ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        let cid_m : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ∀ x : SpacetimeN (n + 2),
          x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
          x ∈ ballN (n + 2) R_pkt →
          x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
          euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
          (∀ i j : Fin n, i ≠ j →
            δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
          ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                  (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_m z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
              |ε_ope m_idx|)

/-- **`MGFW3-lim` (`Layer3BSubExpMGFAtLatticeLimitHyp`), added 2026-11-28.** The Layer-3B
    hypothesis of the four-layer weld: the bundle `Layer3BSubExpMGFWardOPEHyp`, asked only under
    the premises that its one call site in `MGFW3a` holds (the template is `hLayer3B` of
    `MMCG3a`): the schedule conditions of the quotient, `K → ∞`, the match of the cover's
    coupling with the quotient's, the cold boxes of the cover along it, a strictly increasing
    `ν₀`, the convergence of the lattice scalar functionals to `S` along `ν₀`, and the facts
    `MGFW3a` has derived for `S` by then (the Euclidean fields, the gap of the limit, the
    vanishing one-point function, a nonzero fourth cumulant, the short-distance two-point law
    along `ν₀`). Before this date `MGFW3a` asked the bundle of every family `S` with the limit
    laws and of arbitrary sequences `δβ_G`, `β_sc` and `K` (the stake page's section 9C).
    Since 2026-11-29 (section 9W) one more premise: `m ≤ K m` at every level. -/
def Layer3BSubExpMGFAtLatticeLimitHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (Δβ_1loop : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BSubExpMGFWardOPEHyp F_sc π_G L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf)

/-- **`MGFW3a` (`subExpMGF_fourLayer_clayComplete4D`):**
    `#395`- & `[W1-2]`..`[W1-5]`-sound end-to-end 4-layer master weld composing
    `#584 PeterWeylFiniteCenterCore`, `MGFW1c`/`MGFW1d` (both `USAA3b` rigid-annulus and
    `Covariant §45 SDSM3` `stopCondCentred`), `#587 CLLC5`, universal Layer-3A two-bridge
    transfer `(Δβ_1loop, hsite_diff_ge2)` (compatible with `QHBD4b` / Dynamic `t`-Centered
    `Wall-5 §37 QSTB` without frozen `t = 1` mean `μ_1`), `exists_rescaled_doublings`, `QCUv1c`,
    `QMTD4c-2`, and `MGFW2c` (joint sum-of-Weibulls MGF for all `d_α = 4 L ≥ 4`). -/
theorem subExpMGF_fourLayer_clayComplete4D
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_sc : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (hlayer3A_transfer : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨d_F, ⟨F_faith⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  obtain ⟨m₁, β_sc₁, δβ_sc₁, β_cross, δβ_G, hM₁_pos, hβ_sc₁, hδ_sc₁_lo, hδ_sc₁_zero,
    hcold₁, hβc, hδG_lo, hδG_zero, _hsp_eq, hβ_match⟩ :=
    hasenfratz_quotientSchedule_of_faithfulFormB F_sc L ℓ_conf hβ_sc₀ hδ_sc_lo
      hδ_sc_zero hcold_sc Δβ_1loop
  let M₁ : ℕ := dyadicConfBase M₀ m₁
  have : NeZero M₁ := ⟨hM₁_pos.ne'⟩
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  obtain ⟨K₀, hK_spec⟩ := exists_rescaled_doublings (fun m : ℕ ↦ 1 + |Z_F m|)
  obtain ⟨K, hK_ge, hK_level⟩ :
      ∃ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) ∧ ∀ m : ℕ, m ≤ K m :=
    ⟨fun m ↦ max (K₀ m) m, fun m ↦ le_max_left _ _, fun m ↦ le_max_right _ _⟩
  obtain ⟨hK_top, hdecay_raw⟩ := hK_spec K hK_ge
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) := by
    intro p
    refine (hdecay_raw p).congr fun m ↦ ?_
    have hnn : 0 ≤ 1 + |Z_F m| := by linarith [abs_nonneg (Z_F m)]
    rw [abs_of_nonneg hnn]
  obtain ⟨C_ann₀, M_mgf, C_lf, δ_uv, aSeq, s₁, G_good, T₀, δ4, hC₀_ann, hM_mgf, hClf_nn,
    huv_pos, huv_le1, hδ4, hG_meas, hmgf_branch, hlf_sc, hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    hlayer2A_sc K hK_top β_sc₁ δβ_sc₁ hβ_sc₁ hδ_sc₁_lo hδ_sc₁_zero hcold₁
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    rcases hmgf_branch with hmgf_rigid | ⟨stopCentred, hstop_meas, hstop_bdd, hstop_shift,
        hstop_tower, hmgf_stop⟩
    · obtain ⟨_hCann, hClin_ge1, hcAF_sc_pos, _hann, hoffB_lin, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf huv_pos huv_le1 hK_top β_sc aSeq s₁ G_good hG_meas
          hmgf_rigid hlf_sc hmid_tendsto hcoarse_af
      refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
        hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
      intro k δ hδ
      refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
      have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
        nlinarith
      have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
        pow_nonneg (le_trans zero_le_one hClin_ge1) k
      have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
      exact (hm y hy_sh hy_bl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)
    · obtain ⟨hCstop_ge1, hcAF_sc_pos, hoffB_sq, _hiso, hrot_F, hLat_af_F,
        ⟨s₀, _c_uv, v₀, _hc_uv, hv₀, hv_floor_F⟩, _hperm384⟩ :=
        faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc hℓ
          hC₀_ann hM_mgf hClf_nn huv_pos huv_le1 hK_top β_sc aSeq s₁ stopCentred
          hstop_meas hstop_bdd hstop_shift hstop_tower G_good hG_meas
          hmgf_stop hlf_sc hmid_tendsto hcoarse_af
      exact ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ)), hCstop_ge1,
        hcAF_sc_pos, hoffB_sq, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L_sc := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.1
  have hcAF_eq :
      ρ ^ 2 * cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) =
        cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  have hcold_match : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := fun m ↦ by
    rw [hβ_match m]
    exact hcold₁ m
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ :=
    hlayer3A_transfer hβc hδG_lo hδG_zero K hK_top hcold_match
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    set δ_eff : ℝ := min δ r_UV_3A
    have hδ_eff_pos : 0 < δ_eff := lt_min hδ hr_uv_3A
    have hδ_eff_le_δ : δ_eff ≤ δ := min_le_left δ r_UV_3A
    have hδ_eff_le_uv : δ_eff ≤ r_UV_3A := min_le_right δ r_UV_3A
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk hδ_eff_pos hδ_eff_le_uv
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k δ_eff := fun i j hij ↦
      le_trans (pow_le_pow_left₀ hδ_eff_pos.le hδ_eff_le_δ 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'
    rw [hβ_match m] at hm'
    exact hm'
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc m := fun m ↦
    faithfulTwoLoopBetaSchedule_pos_mgfw F_sc hβ_sc₁ hδ_sc₁_lo m
  obtain ⟨_hΛ_pos, ν₀, hν₀, _hN'_pos, _ha'_pos, _ha'_0, _hIR', _hβ'_pos, _hβ'_top,
    _hgi, _hsh, _hr0, _hloc, _hcont, _h2l, _h1l,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hβ_sc_pos Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad :
        twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) =
          ρ ^ 2 * twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
            (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]
      unfold twoPointRadialAF
      ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul :
        ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))|) ≤ ρ ^ 2 * (ε / ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ :=
    quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
      (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc)))
      K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf_mc, r_UV_mc, L_weib, p_uv, c_amp, c_weib,
    B_raw, ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign, Δ_full, δ_mesh, K_mesh,
    S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf_mc, hr_uv_mc,
    hc_weib, hB_nn, hB_sub,
    hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint, hδ_Z,
    hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hΔ_full_pos, hΔ_full_le, hδ_mesh, hS_seq_diff, hgapE_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ :=
    hlayer3B (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀_ge1 S hlaws ho4 hreal ν₀
      hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
      hSchw1_zero hUrs
      hLat_af_ν₀
  obtain ⟨hcc, hccf⟩ :=
    layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope (iFinKerG := hπG_ker_fin.fintype)
      F_sc π_G L F_faith hℓ hβc hδG_lo
      hδG_zero K hK_top hν₀ hC₀_ge1 S hlaws hconv_G ho4 hEuclid hgap hUrs
      hcAF_G_pos hLat_af_ν₀ base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm hMix_symm β_sc r_max_sc
      hr_sc_zero
      hγ_lf hM_mgf_mc hr_uv_mc L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
      hψ_shift hψ_bdd hψ_loc hweib_joint hδ_Z L_box q_ord C_mon φ_tamed
      hbridge1_loc hbridge2 θ_sign hθ_tag hθ_dichot hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hΔ_full_le hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
      SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar
      secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress
      secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_lat_eq
      D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta
      M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
      hrot_sc_mc hward_G hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos hrefl_0mp
      hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos hrefl_st q_norm hSpec_witnesses
      r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound C_ope hsite_ope_sc
  exact ⟨hgrounded, hcc, ⟨d_F, F_faith, hccf⟩⟩

/-- **`MGFW3b` (`subExpMGF_allSimple_clayStatements4D`):**
    All-simple-group `#395`- & `[W1-2]`..`[W1-5]`-sound finish-line quantification into
    `ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D`. -/
theorem subExpMGF_allSimple_clayStatements4D
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
        (β_sc₀ : ℝ) (_hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
        (δβ_sc : ℕ → ℝ) (_hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
        (_hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0)) (Δβ_1loop : ℝ),
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) ∧
        (∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ m
                let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let Z_sc := killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField F_sc Z_sc β_sc
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
        Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
          L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  have hunif : ClayYangMillsUniformCarrierStatement4D := by
    intro G _ _ _ _ _ _ _ _ L
    obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
      ℓ_conf, hℓ, M₀, hM₀, β_sc₀, hβ_sc₀, δβ_sc, hδ_sc_lo, hδ_sc_zero, Δβ_1loop,
      hcold_sc, hlayer2A_sc, hlayer3A_transfer, hlayer3B⟩ := hall G L
    exact (subExpMGF_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin
      hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_sc Δβ_1loop hlayer3A_transfer hlayer3B).2.1
  exact ⟨hunif, clayYangMillsUniformCarrier_implies_statement4D hunif⟩

/-! ## Section 4 (`MGFW4`). Zero-Open-Hypothesis `#395` / `[W1-3]` Refutations & `SU(2)` Anchor -/

private def stdGaussDens (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

private lemma stdGaussDens_pos (x : ℝ) : 0 < stdGaussDens x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

private lemma stdGaussDens_measurable : Measurable stdGaussDens :=
  measurable_const.mul (Real.continuous_exp.measurable.comp
    ((measurable_id.pow_const 2).div_const 2).neg)

private lemma stdGaussDens_integrable : Integrable stdGaussDens volume := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  unfold stdGaussDens
  congr 2; ring

private lemma stdGaussDens_integral_eq_one : ∫ x : ℝ, stdGaussDens x = 1 := by
  have hfun : stdGaussDens = fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x; unfold stdGaussDens; congr 2; ring
  rw [hfun, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact inv_mul_cancel₀ hpos

private def stdGaussMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (stdGaussDens x))

private lemma stdGaussMeasure_isProbability : IsProbabilityMeasure stdGaussMeasure := by
  refine ⟨?_⟩
  rw [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal stdGaussDens_integrable
      (Eventually.of_forall fun x ↦ (stdGaussDens_pos x).le),
    stdGaussDens_integral_eq_one, ENNReal.ofReal_one]

private lemma stdGaussMeasure_exp_integrable_and_integral (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) stdGaussMeasure ∧
    ∫ x : ℝ, Real.exp (t * x) ∂stdGaussMeasure = Real.exp (t ^ 2 / 2) := by
  have hd_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (stdGaussDens x)) :=
    stdGaussDens_measurable.ennreal_ofReal
  have hd_lt : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (stdGaussDens x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hprod_eq : ∀ x : ℝ,
      (ENNReal.ofReal (stdGaussDens x)).toReal • Real.exp (t * x) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2)) *
          Real.exp (-(1 / 2 : ℝ) * (x - t) ^ 2) := by
    intro x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (stdGaussDens_pos x).le, stdGaussDens]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hbase_int : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (x - t) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right t
  have hprod_int : Integrable
      (fun x : ℝ ↦ (ENNReal.ofReal (stdGaussDens x)).toReal • Real.exp (t * x)) volume := by
    refine (hbase_int.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2))).congr
      (Eventually.of_forall fun x ↦ (hprod_eq x).symm)
  have hint_γ : Integrable (fun x : ℝ ↦ Real.exp (t * x)) stdGaussMeasure := by
    rw [stdGaussMeasure, integrable_withDensity_iff_integrable_smul' hd_meas hd_lt]
    exact hprod_int
  refine ⟨hint_γ, ?_⟩
  rw [stdGaussMeasure, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
  have hcongr :
      ∫ x : ℝ, (ENNReal.ofReal (stdGaussDens x)).toReal • Real.exp (t * x) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2)) *
          ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (x - t) ^ 2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hprod_eq)
  rw [hcongr, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) t,
    integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t ^ 2 / 2) * Real.sqrt (2 * Real.pi)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) * Real.exp (t ^ 2 / 2) := by ring
    _ = 1 * Real.exp (t ^ 2 / 2) := by rw [inv_mul_cancel₀ hne]
    _ = Real.exp (t ^ 2 / 2) := one_mul _

private lemma stdGaussMeasure_tail_pos (M : ℝ) (hM : 0 ≤ M) :
    stdGaussDens (M + 1) ≤ (stdGaussMeasure (Set.Ioi M)).toReal := by
  have : IsProbabilityMeasure stdGaussMeasure := stdGaussMeasure_isProbability
  have hsub : Set.Ioc M (M + 1) ⊆ Set.Ioi M := fun x hx ↦ hx.1
  have hmono_meas : stdGaussMeasure (Set.Ioc M (M + 1)) ≤ stdGaussMeasure (Set.Ioi M) :=
    measure_mono hsub
  have hd_le : ∀ x ∈ Set.Ioc M (M + 1),
      ENNReal.ofReal (stdGaussDens (M + 1)) ≤ ENNReal.ofReal (stdGaussDens x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    unfold stdGaussDens
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hx0 : 0 ≤ x := le_trans hM hx.1.le
    have hsq : x ^ 2 ≤ (M + 1) ^ 2 := by nlinarith [hx.2]
    linarith
  have hlow : ENNReal.ofReal (stdGaussDens (M + 1)) ≤ stdGaussMeasure (Set.Ioc M (M + 1)) := by
    rw [stdGaussMeasure, withDensity_apply _ measurableSet_Ioc]
    have hconst : ∫⁻ _x in Set.Ioc M (M + 1), ENNReal.ofReal (stdGaussDens (M + 1)) =
        ENNReal.ofReal (stdGaussDens (M + 1)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      have hsub1 : M + 1 - M = 1 := by ring
      rw [hsub1, ENNReal.ofReal_one, mul_one]
    rw [← hconst]
    exact setLIntegral_mono' measurableSet_Ioc hd_le
  have hle_enn : ENNReal.ofReal (stdGaussDens (M + 1)) ≤ stdGaussMeasure (Set.Ioi M) :=
    hlow.trans hmono_meas
  have hfin : stdGaussMeasure (Set.Ioi M) ≠ ⊤ := measure_ne_top stdGaussMeasure _
  have hto := ENNReal.toReal_mono hfin hle_enn
  rwa [ENNReal.toReal_ofReal (stdGaussDens_pos (M + 1)).le] at hto

/-- **`MGFW4` (`gaussian_subExpMGF_vs_supNorm_goodEvent_refutation_4d`):**
    Zero-open-hypothesis formalization of `#395` Counterexample 2, `[W1-3]` higher-power `L ≥ 2`
    super-Gaussian divergence (`WJMC2`), and concrete `SU2Group` `linkHaar4D` MGF anchor (`0` open
    hypotheses):
    1. On the standard 1D Gaussian probability measure `γ` and `Y_R(x) = (c₀ / R⁴) * x`:
       - Sub-exponential MGF `∫ exp(((max 1 c₀)⁻¹ R⁴) |Y_R x|) dγ ≤ 2 exp(1 / 2)` holds for ALL
         `R ≥ 1`;
       - NO measurable family `G : ℕ → Set ℝ` satisfies both `∀ x ∈ G R, |Y_R x| ≤ C_sup / R⁴`
         and `(γ (G R)ᶜ).toReal ≤ C_lf * exp(-(κ * R))` for any `C_sup ≥ 0`, `C_lf ≥ 0`, `κ > 0`.
    2. For every `L ≥ 2` (`fullChanDim4D ≥ 8`), `lam > 0`, `M : ℝ`, there exists `R ≥ 1` with
       `M < lam * (c₀ * R) ^ (2 * L) - (c₀ * R) ^ 2 / 2` (`[W1-3]` refutation of single-site
       linear MGF on `L ≥ 2` channels).
    3. Concrete `SU2Group` `linkHaar4D` instantiation of `subexp_mgf_of_twoSided_subgaussian_mgf`
       on `plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0`. -/
theorem gaussian_subExpMGF_vs_supNorm_goodEvent_refutation_4d
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧
      (∀ (R : ℕ), 1 ≤ R →
        ∫ x : ℝ, Real.exp (((max 1 c₀)⁻¹ * (R : ℝ) ^ 4) *
          |(c₀ / (R : ℝ) ^ 4) * x|) ∂γ ≤ 2 * Real.exp (1 / 2)) ∧
      (∀ (C_sup C_lf κ : ℝ), 0 ≤ C_sup → 0 ≤ C_lf → 0 < κ →
        ¬ ∃ G : ℕ → Set ℝ,
          (∀ R : ℕ, 1 ≤ R → MeasurableSet (G R)) ∧
          (∀ R : ℕ, 1 ≤ R → ∀ x ∈ G R,
            |(c₀ / (R : ℝ) ^ 4) * x| ≤ C_sup / (R : ℝ) ^ 4) ∧
          (∀ R : ℕ, 1 ≤ R →
            (γ (G R)ᶜ).toReal ≤ C_lf * Real.exp (-(κ * (R : ℝ)))))) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (lam M : ℝ), 0 < lam →
      ∃ R : ℕ, 1 ≤ R ∧ M < lam * (c₀ * (R : ℝ)) ^ (2 * L) - (c₀ * (R : ℝ)) ^ 2 / 2) ∧
    (∀ (M : ℕ) [NeZero M] (d R : ℕ), 1 ≤ R →
      let s_su2 := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      let X : (Link4D (cube4 M) → SU2Group) → ℝ :=
        fun U ↦ plaqCubeCellField s_su2 0 U
      ∀ (G : Set (Link4D (cube4 M) → SU2Group)), MeasurableSet G →
        ∀ (M_sg : ℝ),
          (∫ U, G.indicator (fun U ↦ Real.exp (((R : ℝ) ^ d / c₀) * X U)) U
            ∂(linkHaar4D SU2Group (cube4 M)) ≤ M_sg) →
          (∫ U, G.indicator (fun U ↦ Real.exp (-(((R : ℝ) ^ d / c₀) * X U))) U
            ∂(linkHaar4D SU2Group (cube4 M)) ≤ M_sg) →
          ∫ U, G.indicator (fun U ↦ Real.exp (((max 1 c₀)⁻¹ * (R : ℝ) ^ d) * |X U|)) U
            ∂(linkHaar4D SU2Group (cube4 M)) ≤ 2 * M_sg) := by
  refine ⟨⟨stdGaussMeasure, stdGaussMeasure_isProbability, ?_, ?_⟩, ?_, ?_⟩
  · intro R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR)
    have hR4_ne : ((R : ℝ) ^ 4) ≠ 0 := (pow_pos hR_pos 4).ne'
    have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
    have hmul_cancel : ∀ x : ℝ, ((R : ℝ) ^ 4 / c₀) * ((c₀ / (R : ℝ) ^ 4) * x) = x := fun x ↦ by
      calc ((R : ℝ) ^ 4 / c₀) * ((c₀ / (R : ℝ) ^ 4) * x)
          = (((R : ℝ) ^ 4 * ((R : ℝ) ^ 4)⁻¹) * (c₀ * c₀⁻¹)) * x := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (1 * 1) * x := by rw [mul_inv_cancel₀ hR4_ne, mul_inv_cancel₀ hc₀_ne]
        _ = x := by ring
    obtain ⟨hint_p, heq_p⟩ := stdGaussMeasure_exp_integrable_and_integral 1
    obtain ⟨hint_n, heq_n⟩ := stdGaussMeasure_exp_integrable_and_integral (-1)
    have hpos_eq :
        (fun x : ℝ ↦ Set.univ.indicator
          (fun x ↦ Real.exp (((R : ℝ) ^ 4 / c₀) * ((c₀ / (R : ℝ) ^ 4) * x))) x) =
          fun x ↦ Real.exp (1 * x) := by
      funext x; simp only [Set.indicator_univ, hmul_cancel x, one_mul]
    have hneg_eq :
        (fun x : ℝ ↦ Set.univ.indicator
          (fun x ↦ Real.exp (-(((R : ℝ) ^ 4 / c₀) * ((c₀ / (R : ℝ) ^ 4) * x)))) x) =
          fun x ↦ Real.exp ((-1 : ℝ) * x) := by
      funext x; simp only [Set.indicator_univ, hmul_cancel x, neg_one_mul]
    have hsub := subexp_mgf_of_twoSided_subgaussian_mgf stdGaussMeasure Set.univ MeasurableSet.univ
      (fun x : ℝ ↦ (c₀ / (R : ℝ) ^ 4) * x) (measurable_const.mul measurable_id)
      (M_sg := Real.exp (1 / 2)) hc₀ 4 R hR (by rw [hpos_eq]; exact hint_p)
      (by rw [hneg_eq]; exact hint_n)
      (by rw [hpos_eq, heq_p]; norm_num)
      (by rw [hneg_eq, heq_n]; norm_num)
    simpa only [Set.indicator_univ] using hsub
  · intro C_sup C_lf κ hCsup hClf hκ ⟨G, _hG_meas, hsup, htail⟩
    have : IsProbabilityMeasure stdGaussMeasure := stdGaussMeasure_isProbability
    set M : ℝ := C_sup / c₀
    have hM_nn : 0 ≤ M := div_nonneg hCsup hc₀.le
    have hdens_pos : 0 < stdGaussDens (M + 1) := stdGaussDens_pos (M + 1)
    have htail_low : stdGaussDens (M + 1) ≤ (stdGaussMeasure (Set.Ioi M)).toReal :=
      stdGaussMeasure_tail_pos M hM_nn
    have hzero : Tendsto (fun R : ℕ ↦ C_lf * Real.exp (-(κ * (R : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℕ ↦ -(κ * (R : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop hκ tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun R : ℕ ↦ Real.exp (-(κ * (R : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 := h2.const_mul C_lf
      rwa [mul_zero] at h3
    have hev_lt : ∀ᶠ R : ℕ in atTop, C_lf * Real.exp (-(κ * (R : ℝ))) < stdGaussDens (M + 1) :=
      hzero.eventually (Iio_mem_nhds hdens_pos)
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_lt
    set R : ℕ := max 1 R₀
    have hR1 : 1 ≤ R := le_max_left 1 R₀
    have hR_lt : C_lf * Real.exp (-(κ * (R : ℝ))) < stdGaussDens (M + 1) :=
      hR₀ R (le_max_right 1 R₀)
    have hsub : Set.Ioi M ⊆ (G R)ᶜ := by
      intro x hx hxG
      have hR_pos : (0 : ℝ) < (R : ℝ) ^ 4 :=
        pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)) 4
      have hx_gt : C_sup / c₀ < x := hx
      have hx_pos : 0 < x := lt_of_le_of_lt hM_nn hx_gt
      have hmul : C_sup < c₀ * x := by
        have h := (div_lt_iff₀ hc₀).mp hx_gt
        linarith
      have hdiv_gt : C_sup / (R : ℝ) ^ 4 < (c₀ / (R : ℝ) ^ 4) * x := by
        have h := div_lt_div_of_pos_right hmul hR_pos
        rwa [mul_div_right_comm] at h
      have hsup_x := hsup R hR1 x hxG
      have habs_eq : |(c₀ / (R : ℝ) ^ 4) * x| = (c₀ / (R : ℝ) ^ 4) * x :=
        abs_of_pos (mul_pos (div_pos hc₀ hR_pos) hx_pos)
      linarith
    have hmeas_le : (stdGaussMeasure (Set.Ioi M)).toReal ≤ (stdGaussMeasure (G R)ᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top stdGaussMeasure _) (measure_mono hsub)
    have htail_R := htail R hR1
    linarith
  · intro L hL lam M hlam
    set m : ℕ := 2 * L - 2
    have hm_ge1 : 1 ≤ m := by omega
    have h2L : 2 * L = 2 + m := by omega
    set B : ℝ := max 1 (max (1 / lam + 1) (|M| + 2))
    obtain ⟨R, hR_gt⟩ := exists_nat_gt (B / c₀)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_pos_real : (0 : ℝ) < (R : ℝ) := lt_trans (div_pos hB_pos hc₀) hR_gt
    have hR_ge1 : 1 ≤ R := by
      have h0 : 0 < R := Nat.cast_pos.mp hR_pos_real
      omega
    refine ⟨R, hR_ge1, ?_⟩
    set x : ℝ := c₀ * (R : ℝ)
    have hx_gt_B : B < x := by
      dsimp only [x]
      have h := mul_lt_mul_of_pos_left hR_gt hc₀
      rwa [mul_div_cancel₀ B hc₀.ne'] at h
    have hx_ge1 : 1 ≤ x := (le_max_left 1 _).trans hx_gt_B.le
    have hx_gt_inv : 1 / lam + 1 < x :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 1 _)) hx_gt_B
    have hx_gt_M : |M| + 2 < x :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 1 _)) hx_gt_B
    have hxm_ge_x : x ≤ x ^ m := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ m := pow_le_pow_right₀ hx_ge1 hm_ge1
    have hlam_xm : 1 ≤ lam * x ^ m := by
      have h1 : 1 / lam < x ^ m := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hlam
      rw [mul_one_div_cancel hlam.ne'] at h2
      linarith
    have hsplit : x ^ (2 * L) = x ^ 2 * x ^ m := by rw [h2L, pow_add]
    rw [hsplit]
    have hmain : (1 / 2 : ℝ) * x ^ 2 ≤ lam * (x ^ 2 * x ^ m) - x ^ 2 / 2 := by
      have hprod : 1 * x ^ 2 ≤ (lam * x ^ m) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_xm (sq_nonneg x)
      linarith
    have habs_nn : 0 ≤ |M| := abs_nonneg M
    have h2x : 2 * x ≤ x ^ 2 := by nlinarith
    have hM_le_abs : M ≤ |M| := le_abs_self M
    linarith
  · intro M _ d R hR s_su2 X G hG M_sg hpos_le hneg_le
    have hX_cont : Continuous X :=
      continuous_plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
        0
    have hint_p : Integrable
        (fun U ↦ G.indicator (fun U ↦ Real.exp (((R : ℝ) ^ d / c₀) * X U)) U)
        (linkHaar4D SU2Group (cube4 M)) :=
      ((Real.continuous_exp.comp (continuous_const.mul hX_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hG
    have hint_n : Integrable
        (fun U ↦ G.indicator (fun U ↦ Real.exp (-(((R : ℝ) ^ d / c₀) * X U))) U)
        (linkHaar4D SU2Group (cube4 M)) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul hX_cont).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hG
    exact subexp_mgf_of_twoSided_subgaussian_mgf (linkHaar4D SU2Group (cube4 M)) G hG X
      hX_cont.measurable hc₀ d R hR hint_p hint_n hpos_le hneg_le

end

end Aperanton.SubExpMGFFourLayerMasterWeld4D
