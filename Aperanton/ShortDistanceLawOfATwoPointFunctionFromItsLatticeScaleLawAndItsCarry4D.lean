/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D

/-!
# The short-distance law of a two-point function from its lattice-scale law and its carry

Namespace
`Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Any sequence of real functions `S m` of a pair of points of `ℝ⁴`, spacings `a m` that halve and
couplings `β m`; for a compact group with a faithful carrier, the site two-point function
`torusPair` of the rescaled cube field of root 2391, the two-point clause of
`CoverSpanningCutSetLayer2AHyp` (root 626; the second input of the end theorem of root 1594) and
its constant `cAFCube d c_R N_g`.

## What it proves

* `shortDistance_of_law_and_carry`: THE SHORT-DISTANCE LAW, for functions alone. Let `a m > 0`
  halve at every step, `log (1 / a m) / β m → 1 / c_1`, and let windows `t j` be monotone and
  unbounded with `(t j)³ ≤ β j` from a level on. If (the law) for every `ε`, from a level on,
  `| |n|⁸ (β j)² (c (a j)⁴)² S j x - Lc | ≤ ε` at every pair `x` whose cells at the spacing
  `a j` are `n` apart with the largest coordinate of `n` between `t j` and `8 t j - 1`, and
  (the carry) for every `ε`, from a level `j` on, at all but finitely many levels `m`,
  `|S m x - S j x| ≤ ε |S j x|` at those pairs, then for every `ε` there is `r₀ > 0` such that
  for `0 < r ≤ r₀` and `4 δ ≤ r`, at all but finitely many `m`, at every pair with the first
  point within `δ` of the origin and the second within `δ` of `(r, 0, 0, 0)`,

      r⁸ log² (1 / r) | S m x - twoPointRadialAF (Lc / (c² c_1²)) ρ | ≤ ε,    ρ their distance.

* `TwoPointLawAndCarry`, `two_point_clause_of_law_and_carry`: FOR EVERY GROUP. For a compact
  group, a faithful carrier `F` of the dimension `d` and a datum `L`: the law and the carry of
  `torusPair`, with `c = F.c_R` and the constant
  `Lc = cAFCube d F.c_R (simpleLieDim L) · (F.c_R² c_1²)`, `c_1` the one-loop slope of `F`,
  give the two-point clause of `CoverSpanningCutSetLayer2AHyp` with its constant
  `cAFCube d F.c_R (simpleLieDim L)`, for every `aSeq` and every `s₁`.
  `cAFCube_mul_scale_mul_slope`: that constant is `N_g / (12 π⁴ d²)`.
* `CoverTwoPointLawAndCarryLayer2AHyp`, `coverSpanningCutSetLayer2AHyp_of_law_and_carry`,
  `coverSpanningCutSetLayer2AHyp_of_law_and_carry_twoLoop`: the bundle of the second input with
  the law and the carry in the place of its two-point clause gives
  `CoverSpanningCutSetLayer2AHyp`, for every group; along every two-loop schedule the one-loop
  relation is a theorem.
* `su2_twoPointLawAndCarry_of_carry`: for SU(2) in the fundamental representation the law is a
  theorem (root 2354): the carry `TwoPointCarry` of root 2391 gives `TwoPointLawAndCarry` with
  the constant `1 / (16 π⁴)`.

## The constant at the values the hypotheses force

For SU(2), `d = 2`, `c_R = 4`, `N_g = 3`: `Lc = 3 / (12 π⁴ · 4) = 1 / (16 π⁴)`, the constant of
root 2354. For SU(3) in the fundamental representation, `d = 3` and `N_g = 8`:
`Lc = 8 / (108 π⁴) = 2 / (27 π⁴)`. The proof asks windows `t j ≥ 13`; the law is asked on the
windows alone, at couplings `β j ≥ (t j)³`.

## The controls

If `S m x` does not depend on `m` the carry holds with the error zero, and the statement says:
a function of the pair that has the law at the windows of every level has the model at short
distance. A law with another constant `Lc'` gives the model with `Lc' / (c² c_1²)`: the
constant of the conclusion is the constant of the law. For SU(2) the bundle
`TwoPointLawAndCarry` follows from the carry alone (`su2_twoPointLawAndCarry_of_carry`), so the
hypothesis of the statement for every group is not empty.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), for every compact simple group: it is here FROM two statements on
Wilson's own two-point function of the cube field along the schedule, its value at a window of
lattice distances and its carry beyond the window.
-/

namespace Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D

open Filter Topology MeasureTheory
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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
  (clause_form_bound tail_le)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D (pairWindow_dist_sandwich)
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The arithmetic of one level, with any scale -/

/-- The arithmetic of the comparison with any scale: `clause_form_bound` with `κ` in the place
of `16`. -/
theorem clause_form_bound_gen {u ρ ℓ L c₁ cA η δ κ : ℝ} (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (hL : 0 ≤ L) (hcA : 0 ≤ cA) (hrel : cA * c₁ ^ 2 = L / κ) (hu : |u - L| ≤ η)
    (hρ : |ρ - 1 / c₁| ≤ δ) (hδ : δ ≤ 1 / c₁) :
    |ρ ^ 2 * u / κ - cA * (ℓ ^ 2 / (1 + ℓ ^ 2))| ≤
      (4 / c₁ ^ 2 * η + L * (3 / c₁ * δ)) / κ + cA / (1 + ℓ ^ 2) := by
  have hpos : (0 : ℝ) < 16 / κ := by positivity
  have hu' : |16 * u / κ - 16 * L / κ| ≤ 16 * η / κ := by
    have e : 16 * u / κ - 16 * L / κ = 16 / κ * (u - L) := by ring
    rw [e, abs_mul, abs_of_pos hpos]
    have h := mul_le_mul_of_nonneg_left hu hpos.le
    have e2 : 16 / κ * η = 16 * η / κ := by ring
    rw [e2] at h
    exact h
  have hrel' : cA * c₁ ^ 2 = 16 * L / κ / 16 := by
    rw [hrel]
    ring
  have hL' : (0 : ℝ) ≤ 16 * L / κ := by positivity
  have h := clause_form_bound (ℓ := ℓ) hc₁ hL' hcA hrel' hu' hρ hδ
  have e1 : ρ ^ 2 * (16 * u / κ) / 16 = ρ ^ 2 * u / κ := by ring
  have e2 : (4 / c₁ ^ 2 * (16 * η / κ) + 16 * L / κ * (3 / c₁ * δ)) / 16 =
      (4 / c₁ ^ 2 * η + L * (3 / c₁ * δ)) / κ := by ring
  rw [e1, e2] at h
  exact h

/-- The expression of the clause in the variables of the law, with any scale `c`. -/
theorem clause_expression_gen {a b Q S cA r ℓ c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hr0 : 0 < r) (hr8 : r ^ 8 = a ^ 8 * Q ^ 4) (hℓ : ℓ = Real.log (1 / r)) :
    r ^ 8 * ℓ ^ 2 * |S - twoPointRadialAF cA r| =
      |(ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) / c ^ 2 -
        cA * (ℓ ^ 2 / (1 + ℓ ^ 2))| := by
  have hnn : 0 ≤ r ^ 8 * ℓ ^ 2 := by positivity
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hr8ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0.ne'
  have e1 : (ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) / c ^ 2 =
      r ^ 8 * ℓ ^ 2 * S := by
    rw [hr8]
    calc (ℓ / b) ^ 2 * (Q ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) / c ^ 2
        = a ^ 8 * Q ^ 4 * ℓ ^ 2 * S * ((b * b⁻¹) ^ 2 * (c * c⁻¹) ^ 2) := by ring
      _ = a ^ 8 * Q ^ 4 * ℓ ^ 2 * S := by rw [hbb, hcc, one_pow, mul_one, mul_one]
  have e2 : r ^ 8 * ℓ ^ 2 * twoPointRadialAF cA r = cA * (ℓ ^ 2 / (1 + ℓ ^ 2)) := by
    unfold twoPointRadialAF
    rw [← hℓ]
    have h : r ^ 8 * ℓ ^ 2 * (cA / (r ^ 8 * (1 + ℓ ^ 2))) =
        r ^ 8 * (ℓ ^ 2 * cA) / (r ^ 8 * (1 + ℓ ^ 2)) := by ring
    rw [h, mul_div_mul_left _ _ hr8ne]
    ring
  rw [e1, ← e2, ← mul_sub, abs_mul, abs_of_nonneg hnn]

/-- ONE LEVEL, with any scale: the weighted distance of a value `S` to the model at the true
distance of the pair, from the law at the displacement of the cells. -/
theorem level_estimate_gen {a b ρ S Qn L c c₁ cA η θ δ' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (hQn : 0 < Qn) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hL : 0 ≤ L) (hcA : 0 ≤ cA) (hrel : cA * c₁ ^ 2 = L / c ^ 2)
    (hu : |Qn ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S)) - L| ≤ η) (hθ1 : θ ≤ 1)
    (hQ : |(ρ / a) ^ 2 / Qn - 1| ≤ θ)
    (hratio : |Real.log (1 / ρ) / b - 1 / c₁| ≤ δ') (hδ' : δ' ≤ 1 / c₁) :
    ρ ^ 8 * Real.log (1 / ρ) ^ 2 * |S - twoPointRadialAF cA ρ| ≤
      (4 / c₁ ^ 2 * (15 * θ * (L + η) + η) + L * (3 / c₁ * δ')) / c ^ 2 +
        cA / (1 + Real.log (1 / ρ) ^ 2) := by
  have hρ8 : ρ ^ 8 = a ^ 8 * ((ρ / a) ^ 2) ^ 4 := by
    have h : a ^ 8 * ((ρ / a) ^ 2) ^ 4 = (ρ / a * a) ^ 8 := by ring
    rw [h, div_mul_cancel₀ ρ ha.ne']
  rw [clause_expression_gen hb hc hρ hρ8 rfl]
  have hw : ((ρ / a) ^ 2) ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S)) =
      ((ρ / a) ^ 2 / Qn) ^ 4 * (Qn ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) := by
    have h : ((ρ / a) ^ 2 / Qn) ^ 4 * (Qn ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S))) =
        ((ρ / a) ^ 2 / Qn * Qn) ^ 4 * (b ^ 2 * ((c * a ^ 4) ^ 2 * S)) := by ring
    rw [h, div_mul_cancel₀ _ hQn.ne']
  exact clause_form_bound_gen (pow_pos hc 2) hc₁ hL hcA hrel
    (scaled_law_bound hL hu hθ1 hQ hw) hratio hδ'

/-- The total of one level under the thresholds, with any scale. -/
theorem level_total_gen {c c₁ L cA η₂ δ' ℓ E₀ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) (hL : 0 < L)
    (hE₀ : 0 < E₀) (hη₂ : η₂ ≤ E₀ * c₁ ^ 2 * c ^ 2 / 16)
    (hδ' : δ' ≤ E₀ * c₁ * c ^ 2 / (12 * L)) (h1 : 2 * cA / E₀ ≤ ℓ) (h2 : 1 ≤ ℓ) :
    (4 / c₁ ^ 2 * η₂ + L * (3 / c₁ * δ')) / c ^ 2 + cA / (1 + ℓ ^ 2) ≤ E₀ := by
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have e1 : 4 / c₁ ^ 2 * η₂ ≤ E₀ * c ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_left hη₂ (by positivity : (0 : ℝ) ≤ 4 / c₁ ^ 2)
    have hne : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc₁.ne'
    have e : 4 / c₁ ^ 2 * (E₀ * c₁ ^ 2 * c ^ 2 / 16) = E₀ * c ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      ring
    linarith
  have e2 : L * (3 / c₁ * δ') ≤ E₀ * c ^ 2 / 4 := by
    have h3 : δ' * (12 * L) ≤ E₀ * c₁ * c ^ 2 := (le_div_iff₀ (by positivity)).mp hδ'
    have e : L * (3 / c₁ * δ') = 3 * (δ' * L) / c₁ := by ring
    rw [e, div_le_iff₀ hc₁]
    linarith
  have e3 := tail_le hE₀ h1 h2
  have e4 : (4 / c₁ ^ 2 * η₂ + L * (3 / c₁ * δ')) / c ^ 2 ≤ E₀ / 2 := by
    rw [div_le_iff₀ hc2]
    linarith
  linarith

/-- THE GEOMETRY OF A PAIR IN THE WINDOW. For a pair whose cells are in the window `t ≥ 13`:
the squared norm of the gap of the cells is positive, the squared distance in spacings is
within `θ` of it in ratio, and the logarithm of the inverse distance over the coupling is
within `δ'` of `1 / c_1`. -/
theorem window_geometry {t : ℕ} {a β ρ c₁ θ δ' : ℝ} {x : SpacetimeN 2} (ha : 0 < a)
    (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = euclidNormSq4 (x 0 - x 1)) (ht : 13 ≤ t)
    (hβ3 : (t : ℝ) ^ 3 ≤ β) (hw1 : t ≤ infNormZ4 (cellGap a x))
    (hw2 : infNormZ4 (cellGap a x) + 1 ≤ 8 * t) (hθ0 : 0 < θ) (hθ : 12 / θ < (t : ℝ))
    (hδ0 : 0 < δ') (hδ : 256 / δ' < (t : ℝ))
    (hAF : |Real.log (1 / a) / β - 1 / c₁| < δ' / 2) :
    0 < normSq (cellGap a x) ∧ |(ρ / a) ^ 2 / normSq (cellGap a x) - 1| ≤ θ ∧
      |Real.log (1 / ρ) / β - 1 / c₁| ≤ δ' := by
  have htR : (13 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith only [htR]
  have hNt : (t : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) := by exact_mod_cast hw1
  have hN8 : (infNormZ4 (cellGap a x) : ℝ) ≤ 8 * (t : ℝ) := by
    have h : infNormZ4 (cellGap a x) ≤ 8 * t := by omega
    exact_mod_cast h
  have hN13 : (13 : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) := htR.trans hNt
  have hQn := sq_infNorm_le_normSq (cellGap a x)
  have hnear := normSq_cellGap_near (a := a) x
  have hQ'eq : (ρ / a) ^ 2 = euclidNormSq4 (x 0 - x 1) / a ^ 2 := by rw [div_pow, hρ2]
  rw [← hQ'eq] at hnear
  have hNN : 13 * (infNormZ4 (cellGap a x) : ℝ) ≤ (infNormZ4 (cellGap a x) : ℝ) ^ 2 := by
    nlinarith only [hN13, sq_nonneg ((infNormZ4 (cellGap a x) : ℝ) - 13)]
  have hnear' := abs_le.mp hnear
  have hQnpos : 0 < normSq (cellGap a x) := by linarith only [hQn, hNN, hN13]
  have hratioQ : |(ρ / a) ^ 2 / normSq (cellGap a x) - 1| ≤ θ :=
    ratio_normSq_near (by linarith only [hN13]) hQn hnear (lt_of_lt_of_le hθ hNt) hθ0
  have hQlo : 1 ≤ (ρ / a) ^ 2 := by linarith only [hQn, hnear'.2, hNN, hN13]
  have hN2 : (infNormZ4 (cellGap a x) : ℝ) ^ 2 ≤ 64 * (t : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (infNormZ4 (cellGap a x))) hN8 2
    have e : (8 * (t : ℝ)) ^ 2 = 64 * (t : ℝ) ^ 2 := by ring
    rwa [e] at h
  have ht2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htR, sq_nonneg ((t : ℝ) - 1)]
  have hQhi : (ρ / a) ^ 2 ≤ 512 * (t : ℝ) ^ 2 := by
    linarith only [hnear'.1, normSq_le (cellGap a x), hN2, hN8, ht2, htR]
  exact ⟨hQnpos, hratioQ, log_ratio_at_distance ha hρ hδ0 htpos hβ3 hδ hQlo hQhi hAF⟩

/-- From a level on the window is at most the coupling, the coupling is positive, and the
coupling times the spacing is at most `4 c` times the square root of the spacing; for windows
with `(t j) ^ n ≤ β j`, `n ≠ 0`. -/
theorem eventually_coupling_spacing_pow {a β : ℕ → ℝ} {t : ℕ → ℕ} {c : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hc : 0 < c) (ha : ∀ j, 0 < a j)
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c)))
    (hβ : ∀ᶠ j in atTop, (t j : ℝ) ^ n ≤ β j) (ht : Tendsto t atTop atTop) :
    ∀ᶠ j in atTop, (t j : ℝ) ≤ β j ∧ 0 < β j ∧ β j * a j ≤ 4 * c * Real.sqrt (a j) := by
  have hhalf : 1 / (2 * c) < 1 / c := one_div_lt_one_div_of_lt hc (by linarith)
  filter_upwards [(tendsto_order.1 hAF).1 _ hhalf, hβ, ht.eventually_ge_atTop 1] with
    j h1 h2 h3
  have ht1 : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h3
  have htβ : (t j : ℝ) ≤ β j := (le_self_pow₀ ht1 hn).trans h2
  have hβpos : 0 < β j := lt_of_lt_of_le (by linarith) htβ
  refine ⟨htβ, hβpos, ?_⟩
  have hs : 0 < Real.sqrt (a j) := Real.sqrt_pos.mpr (ha j)
  have has : Real.sqrt (a j) * Real.sqrt (a j) = a j := Real.mul_self_sqrt (ha j).le
  have hlog : Real.log (1 / a j) ≤ 2 / Real.sqrt (a j) := by
    have e : 1 / a j = (1 / Real.sqrt (a j)) ^ 2 := by
      rw [div_pow, one_pow, sq, has]
    rw [e, Real.log_pow, Nat.cast_ofNat]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / Real.sqrt (a j))
    have e2 : 2 * (1 / Real.sqrt (a j)) = 2 / Real.sqrt (a j) := by ring
    linarith
  have hβle : β j ≤ 2 * c * Real.log (1 / a j) := by
    rw [lt_div_iff₀ hβpos] at h1
    have h := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * c)
    have hc2 : (2 * c) ≠ 0 := by positivity
    have e : 2 * c * (1 / (2 * c) * β j) = β j := by
      rw [← mul_assoc, mul_one_div_cancel hc2, one_mul]
    rwa [e] at h
  have e3 : 2 / Real.sqrt (a j) * a j = 2 * Real.sqrt (a j) := by
    have h := div_mul_cancel₀ (2 : ℝ) hs.ne'
    calc 2 / Real.sqrt (a j) * a j
        = 2 / Real.sqrt (a j) * Real.sqrt (a j) * Real.sqrt (a j) := by rw [mul_assoc, has]
      _ = 2 * Real.sqrt (a j) := by rw [h]
  calc β j * a j ≤ 2 * c * Real.log (1 / a j) * a j :=
        mul_le_mul_of_nonneg_right hβle (ha j).le
    _ ≤ 2 * c * (2 / Real.sqrt (a j)) * a j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (ha j).le
    _ = 2 * c * (2 / Real.sqrt (a j) * a j) := by ring
    _ = 4 * c * Real.sqrt (a j) := by
        rw [e3]
        ring

/-! ## The short-distance law, for functions alone -/

/-- THE SHORT-DISTANCE LAW OF A TWO-POINT FUNCTION FROM ITS LAW AT THE SCALE OF THE LATTICE AND
ITS CARRY. For functions `S m` of a pair of points, spacings that halve, couplings with
`log (1 / a m) / β m → 1 / c_1`, and windows `t j`, monotone and unbounded, with
`(t j)³ ≤ β j` from a level on: the law at the windows, with the constant `Lc` and the scale
`c`, and the carry beyond the windows give the model `twoPointRadialAF (Lc / (c² c_1²))` at
every small fixed distance, at the weight `r⁸ log² (1 / r)`. -/
theorem shortDistance_of_law_and_carry
    {a β : ℕ → ℝ} {t : ℕ → ℕ} {S : ℕ → SpacetimeN 2 → ℝ} {c c₁ Lc : ℝ}
    (hc : 0 < c) (hc₁ : 0 < c₁) (hLc : 0 < Lc)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁)))
    (htmono : Monotone t) (httop : Tendsto t atTop atTop)
    (hβt : ∀ᶠ j in atTop, (t j : ℝ) ^ 3 ≤ β j)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        |normSq (cellGap (a j) x) ^ 4 * (β j ^ 2 * ((c * a j ^ 4) ^ 2 * S j x)) - Lc| ≤ ε)
    (hcarry : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        |S m x - S j x| ≤ ε * |S j x|) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |S m x - twoPointRadialAF (Lc / (c ^ 2 * c₁ ^ 2)) (euclidNorm4 (x 0 - x 1))| ≤
            ε := by
  intro ε hε
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ, cA = Lc / (c ^ 2 * c₁ ^ 2) := ⟨_, rfl⟩
  have hcA : 0 ≤ cA := by
    rw [hcAdef]
    positivity
  have hrel : cA * c₁ ^ 2 = Lc / c ^ 2 := by
    rw [hcAdef, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [← hcAdef]
  -- the thresholds
  obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = ε / 4096 := ⟨_, rfl⟩
  have hE₀ : 0 < E₀ := by
    rw [hE₀def]
    positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = E₀ * c₁ ^ 2 * c ^ 2 / 16 := ⟨_, rfl⟩
  have hX : 0 < X := by
    rw [hXdef]
    positivity
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = min 1 (X / 2) := ⟨_, rfl⟩
  have hη₁ : 0 < η₁ := by
    rw [hη₁def]
    exact lt_min one_pos (by positivity)
  have hη₁1 : η₁ ≤ 1 := by
    rw [hη₁def]
    exact min_le_left _ _
  have hη₁2 : η₁ ≤ X / 2 := by
    rw [hη₁def]
    exact min_le_right _ _
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min 1 (X / (30 * (Lc + 1))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθdef]
    exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    exact min_le_left _ _
  have hθ2 : θ ≤ X / (30 * (Lc + 1)) := by
    rw [hθdef]
    exact min_le_right _ _
  have hη₂ : 15 * θ * (Lc + η₁) + η₁ ≤ E₀ * c₁ ^ 2 * c ^ 2 / 16 := by
    rw [← hXdef]
    exact eta_two_le hLc.le hθ0.le hη₁1 hη₁2 hθ2
  obtain ⟨δ', hδdef⟩ :
      ∃ δ' : ℝ, δ' = min (1 / (2 * c₁)) (E₀ * c₁ * c ^ 2 / (12 * Lc)) := ⟨_, rfl⟩
  have h2c : (0 : ℝ) < 1 / (2 * c₁) := by positivity
  have hδ0 : 0 < δ' := by
    rw [hδdef]
    exact lt_min h2c (by positivity)
  have hδ1 : δ' ≤ 1 / (2 * c₁) := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ' ≤ E₀ * c₁ * c ^ 2 / (12 * Lc) := by
    rw [hδdef]
    exact min_le_right _ _
  have hδc : δ' ≤ 1 / c₁ :=
    hδ1.trans (one_div_le_one_div_of_le hc₁ (by linarith only [hc₁]))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max 1 (2 * cA / E₀) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact le_max_left _ _
  have hB2 : 2 * cA / E₀ ≤ B := by
    rw [hBdef]
    exact le_max_right _ _
  have hcA1 : (0 : ℝ) < 1 + cA := by linarith only [hcA]
  obtain ⟨ηs, hηsdef⟩ : ∃ ηs : ℝ, ηs = min 1 (E₀ / (1 + cA)) := ⟨_, rfl⟩
  have hηs0 : 0 < ηs := by
    rw [hηsdef]
    exact lt_min one_pos (div_pos hE₀ hcA1)
  have hηs1 : ηs ≤ 1 := by
    rw [hηsdef]
    exact min_le_left _ _
  have hηs2 : ηs * (1 + cA) ≤ E₀ := by
    have h : ηs ≤ E₀ / (1 + cA) := by
      rw [hηsdef]
      exact min_le_right _ _
    exact (le_div_iff₀ hcA1).mp h
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (max (12 / θ) (max (256 / δ') (2 * c₁ * B)))
  have hT1a : 12 / θ < (T₁ : ℝ) := (le_max_left _ _).trans_lt hT₁
  have hT1b : 256 / δ' < (T₁ : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT₁
  have hT1c : 2 * c₁ * B < (T₁ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT₁
  -- the levels
  have hfacts := eventually_coupling_spacing_pow (n := 3) (by norm_num) hc₁ ha hAF hβt httop
  have hta := tendsto_window_mul_spacing ha ha0 hfacts
  have hAF' := (Metric.tendsto_nhds.mp hAF) (δ' / 2) (half_pos hδ0)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((httop.eventually_ge_atTop (max 13 T₁)).and
      (hβt.and ((hlaw η₁ hη₁).and (hAF'.and (hcarry ηs hηs0)))))
  have hr₀ : 0 < min (1 / 4) (a J) := lt_min (by norm_num) (ha J)
  refine ⟨_, hr₀, ?_⟩
  intro r hr hrr₀ δ hδ h4δ
  have hr4 : r ≤ 1 / 4 := hrr₀.trans (min_le_left _ _)
  have hrJ : r < 2 * a J := by
    have h := hrr₀.trans (min_le_right _ _)
    linarith only [h, ha J]
  obtain ⟨j, hJj, hlow, hup⟩ := exists_level ha hhalf htmono hta ha0 J hr hrJ
  obtain ⟨htj, hβj, hlawj, hAFj, hcarj⟩ := hJ j hJj
  have h13j : 13 ≤ t j := (le_max_left _ _).trans htj
  have hT1j : T₁ ≤ t j := (le_max_right _ _).trans htj
  have hT1R : (T₁ : ℝ) ≤ (t j : ℝ) := by exact_mod_cast hT1j
  have h13R : (13 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h13j
  have htpos : (0 : ℝ) < (t j : ℝ) := by linarith only [h13R]
  have hβ1 : (t j : ℝ) ≤ β j :=
    (le_self_pow₀ (by linarith only [h13R]) (by norm_num : (3 : ℕ) ≠ 0)).trans hβj
  have hβpos : 0 < β j := lt_of_lt_of_le htpos hβ1
  rw [Real.dist_eq] at hAFj
  filter_upwards [hcarj] with m hm
  intro x hx0 hx1
  have hsand := pairWindow_dist_sandwich hr hδ h4δ hx0 hx1
  have hρpos : 0 < euclidNorm4 (x 0 - x 1) := by linarith only [hsand.1, hr]
  have hρ2 : euclidNorm4 (x 0 - x 1) ^ 2 = euclidNormSq4 (x 0 - x 1) :=
    Real.sq_sqrt (euclidNormSq4_nonneg _)
  have hwin := cellGap_window (ha j) hδ h4δ (by omega : 4 ≤ t j) hlow hup hx0 hx1
  obtain ⟨hQnpos, hratioQ, hratio⟩ := window_geometry (ha j) hρpos hρ2 h13j hβj hwin.1
    hwin.2 hθ0 (hT1a.trans_le hT1R) hδ0 (hT1b.trans_le hT1R) hAFj
  have hlev1 := level_estimate_gen (ha j) hβpos hρpos hQnpos hc hc₁ hLc.le hcA hrel
    (hlawj x hwin.1 hwin.2) hθ1 hratioQ hratio hδc
  have hℓB := log_ge_of_ratio hc₁ hβpos hβ1 htpos hratio hδ1 (hT1c.trans_le hT1R)
  have hlevE := hlev1.trans
    (level_total_gen hc hc₁ hLc hE₀ hη₂ hδ2 (hB2.trans hℓB) (hB1.trans hℓB))
  have hfin := carry_combine (wr := r ^ 8 * Real.log (1 / r) ^ 2) (by positivity)
    (clause_weight_le hr hr4 hsand.1 hsand.2) hE₀.le (le_refl ηs) hηs1 hηs0.le hηs2
    (hm x hwin.1 hwin.2) hlevE (weight_mul_model_le hcA hρpos)
  exact hfin.trans_eq (by
    rw [hE₀def]
    ring)

/-! ## Every group -/

theorem cAFCube_pos_of_pos {d N : ℕ} {c : ℝ} (hd : 0 < d) (hc : 0 < c) (hN : 0 < N) :
    0 < cAFCube d c N := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold cAFCube
  positivity

/-- The constant of the law of the pair of a group: `cAFCube d c N · (c² c_1²)` with
`c_1 = (11 / (24 π²)) c` is `N / (12 π⁴ d²)`. -/
theorem cAFCube_mul_scale_mul_slope (d N : ℕ) {c : ℝ} (hc : 0 < c) :
    cAFCube d c N * (c ^ 2 * (11 / (24 * π ^ 2) * c) ^ 2) =
      (N : ℝ) / (12 * π ^ 4 * (d : ℝ) ^ 2) := by
  have hcc : c ^ 4 * (c ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hc.ne')
  unfold cAFCube
  calc 48 * (N : ℝ) / (121 * (d : ℝ) ^ 2 * c ^ 4) * (c ^ 2 * (11 / (24 * π ^ 2) * c) ^ 2)
      = (N : ℝ) / (12 * π ^ 4 * (d : ℝ) ^ 2) * (c ^ 4 * (c ^ 4)⁻¹) := by ring
    _ = (N : ℝ) / (12 * π ^ 4 * (d : ℝ) ^ 2) := by rw [hcc, mul_one]

/-- THE LAW AND THE CARRY of the two-point function of the rescaled cube field along a
schedule, with the constant `Lc`: windows `t j`, monotone and unbounded, with `(t j)³ ≤ β j`
from a level on, such that (the law) for every `ε`, from a level on, at every pair whose cells
are in the window of the level, `|n|⁸ (β j)² (c_R (a j)⁴)²` times the two-point function is
within `ε` of `Lc`, and (the carry) for every `ε`, from a level `j` on, at all but finitely
many levels `m`, the two-point function at the level `m` is within `ε` times the size of its
value at the level `j` of that value. -/
def TwoPointLawAndCarry {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (Lc : ℝ) : Prop :=
  ∃ t : ℕ → ℕ, Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 3 ≤ β_sc j) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
            (β_sc j ^ 2 * ((F.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 *
              torusPair F ℓ_conf M₁ K β_sc j x)) - Lc| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |torusPair F ℓ_conf M₁ K β_sc m x - torusPair F ℓ_conf M₁ K β_sc j x| ≤
          ε * |torusPair F ℓ_conf M₁ K β_sc j x|)

/-- THE CLAUSE FROM THE LAW AND THE CARRY, FOR EVERY GROUP. For a compact group with a faithful
carrier `F` of the dimension `d` and a datum `L`, along couplings with the one-loop relation
`log (1 / a m) / β m → 1 / c_1`, `c_1` the one-loop slope of `F`: the law and the carry with
the constant `cAFCube d F.c_R (simpleLieDim L) · (F.c_R² c_1²)` give the two-point clause of
`CoverSpanningCutSetLayer2AHyp` (written with its two `let`s carried out), for every `aSeq`
and every `s₁`. -/
theorem two_point_clause_of_law_and_carry
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / faithfulOneLoopSlope F_sc)))
    (h : TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube d F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)))
    (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G F_sc.wilsonPlaq (aSeq m) (β_sc m)
              (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m)))) 2 x -
            twoPointRadialAF (cAFCube d F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  obtain ⟨t, htmono, httop, hβt, hlaw, hcarry⟩ := h
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    positivity
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim
  have hN : 0 < simpleLieDim L_sc :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc)
  have hcAF : 0 < cAFCube d F_sc.c_R (simpleLieDim L_sc) := cAFCube_pos_of_pos hd hcR hN
  have hLc : 0 < cAFCube d F_sc.c_R (simpleLieDim L_sc) *
      (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2) := by positivity
  have hmain := shortDistance_of_law_and_carry (S := torusPair F_sc ℓ_conf M₁ K β_sc) hcR hc₁
    hLc hapos hahalf ha0 hAF htmono httop hβt hlaw hcarry
  have hne : F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ hne] at hmain
  intro ε hε
  obtain ⟨r₀, hr₀, hr⟩ := hmain ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr0 hrr₀ δ hδ h4δ
  filter_upwards [hr r hr0 hrr₀ hδ h4δ] with m hm
  intro hsm x hx0 hx1
  rw [iterCoarse_eq_siteCorr_torus F_sc (M₁ := M₁) K (aSeq m) (β_sc m)
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (twoLoopSpacing ℓ_conf M₁ m)
    hsm x]
  exact hm x hx0 hx1

/-! ## The second input with the law and the carry in the place of its two-point clause -/

/-- The bundle `CoverSpanningCutSetLayer2AHyp` with the law and the carry
`TwoPointLawAndCarry`, at the constant of the group, in the place of its two-point clause. The
three other clauses are those of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverTwoPointLawAndCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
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
    TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- THE SECOND INPUT FROM THE LAW AND THE CARRY, FOR EVERY GROUP. Along couplings with the
one-loop relation, the bundle with the law and the carry gives
`CoverSpanningCutSetLayer2AHyp`. -/
theorem coverSpanningCutSetLayer2AHyp_of_law_and_carry
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / faithfulOneLoopSlope F_sc)))
    (h : CoverTwoPointLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, T₀, δ4, hC₀, hM, huv, huv1, hε₀, hδ4, hmgf, hmid, hlc,
    hUrs⟩ := h
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, fun _ _ => 0, 0, T₀, δ4, hC₀, hM, huv, huv1, hε₀, hδ4, hmgf,
    hmid, two_point_clause_of_law_and_carry L_sc F_sc hℓ K hAF hlc (fun _ _ => 0) 0, hUrs⟩

/-- THE SECOND INPUT FROM THE LAW AND THE CARRY ALONG A TWO-LOOP SCHEDULE, FOR EVERY GROUP. -/
theorem coverSpanningCutSetLayer2AHyp_of_law_and_carry_twoLoop
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverTwoPointLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    rw [one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact coverSpanningCutSetLayer2AHyp_of_law_and_carry L_sc F_sc hℓ K h1 h

/-! ## SU(2): the law is a theorem -/

theorem scale_cancel {c a C : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) :
    (c * a ^ 4) ^ 2 * ((c⁻¹ * a⁻¹ ^ 4) ^ 2 * C) = C := by
  have h : (c * a ^ 4) ^ 2 * ((c⁻¹ * a⁻¹ ^ 4) ^ 2 * C) =
      C * ((c * c⁻¹) ^ 2 * (a * a⁻¹) ^ 8) := by ring
  rw [h, mul_inv_cancel₀ hc, mul_inv_cancel₀ ha, one_pow, one_pow, mul_one, mul_one]

/-- FOR SU(2) THE LAW IS A THEOREM. For SU(2) in the fundamental representation the carry
`TwoPointCarry` gives the law and the carry with the constant `1 / (16 π⁴)`: the law is
`su2_cube_pair_law`. -/
theorem su2_twoPointLawAndCarry_of_carry (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (hcarry : TwoPointCarry F_sc ℓ_conf M₁ K β_sc) :
    TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc (1 / (16 * π ^ 4)) := by
  obtain ⟨t, η, htmono, httop, hβt, hηzero, hcar⟩ := hcarry
  obtain ⟨hapos, _, _, _⟩ := twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  have hfacts := eventually_coupling_spacing hc₁ hapos hAF hβt httop
  have hside := eventually_side_of_window K hℓ hβt httop hfacts
  refine ⟨t, htmono, httop, ?_, ?_, ?_⟩
  · filter_upwards [hβt, httop.eventually_ge_atTop 1] with j h1 h2
    have ht1 : (1 : ℝ) ≤ (t j : ℝ) := by exact_mod_cast h2
    exact (pow_le_pow_right₀ ht1 (by norm_num : 3 ≤ 300)).trans h1
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hε
    filter_upwards [httop.eventually_ge_atTop T₀, hβt, hside, eventually_ge_atTop 1] with
      j hj0 hjβ hjs hj1 x hw1 hw2
    have hlawx := hT₀ (M := twoLoopTorusSide M₁ K j) (m := 2 ^ K j * dyadicConfBase M₁ j) rfl
      (two_le_half_side K hj1) hj0 hjs hjβ
      (idxSite (cube4 (twoLoopTorusSide M₁ K j))
        (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0)) hw1 hw2
    have e : (F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 *
        torusPair F_sc ℓ_conf M₁ K β_sc j x =
        cubeCubeCov G₂ χ (β_sc j)
          (idxSite (cube4 (twoLoopTorusSide M₁ K j))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0))
          (atSite (idxSite (cube4 (twoLoopTorusSide M₁ K j))
            (cellIdx (twoLoopSpacing ℓ_conf M₁ j) 2 x 0))
            (cellGap (twoLoopSpacing ℓ_conf M₁ j) x)) := by
      unfold torusPair canonicalCubeScale
      rw [siteCorr_two_eq_cov, hplaq, idxSite_one_eq]
      exact scale_cancel F_sc.hc_R_pos.ne' (hapos j).ne'
    rw [e]
    exact hlawx
  · intro ε hε
    filter_upwards [(tendsto_order.1 hηzero).2 ε hε, hcar] with j hj1 hj2
    filter_upwards [hj2] with m hm x hw1 hw2
    exact (hm x hw1 hw2).trans (mul_le_mul_of_nonneg_right hj1.le (abs_nonneg _))

/-- For SU(2) the constant of the law of the group is `1 / (16 π⁴)`, and the carry gives the
law and the carry at the constant of the group. -/
theorem su2_twoPointLawAndCarry_at_group_constant
    (L_sc : IsCompactConnectedSimpleLieGroup G₂) (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4) (hdim : simpleLieDim L_sc = 3)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (hcarry : TwoPointCarry F_sc ℓ_conf M₁ K β_sc) :
    TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube 2 F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)) := by
  have e : cAFCube 2 F_sc.c_R (simpleLieDim L_sc) *
      (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2) = 1 / (16 * π ^ 4) := by
    unfold faithfulOneLoopSlope
    rw [hcR, hdim, cAFCube_mul_scale_mul_slope 2 3 (by norm_num)]
    push_cast
    ring
  rw [e]
  exact su2_twoPointLawAndCarry_of_carry F_sc hplaq hℓ K hAF hcarry

end

end Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
