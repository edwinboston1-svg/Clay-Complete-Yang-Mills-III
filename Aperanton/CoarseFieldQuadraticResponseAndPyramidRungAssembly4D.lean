/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
import Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
import Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D

/-!
# Gauge-Unfixed Local Axial-Comb Smooth Patch, Exact Unitary Plaquette-Deficit
# Decomposition, Quadratic Chart Mean Response, and Multi-Rung Pyramid MGF Weld

## What this file proves

* CFQR1 (`localCarrierLogRadius`, `localCarrierLogRadius_props`, `card_boxPlaqs4D_le`,
  `ballAnchorSite4D`, `gaugeUnfixed_ball_curvedChartExtraction4D`,
  `gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le`).
  Composes contractible-box 4D axial-comb gauge fixing (UCPC1c) on a shifted sub-box
  [0, 2 * (R_loc + 4)]^4 inside cube4 M_c with the local carrier exponential inverse
  (logVec) to extract a coarse gauge field and bounded Lie-chart vector field from any
  gauge-unfixed coarse configuration with small plaquette deficits on
  concentricBlockBall4D, and feeds them into CTSP2 to obtain a unit-tree-gauge smooth
  trilinear fine field with one-sixteenth-contracted fine plaquette deficits and bounded
  active stapled-path deficits.
* CFQR2 (`unitary_plaqDeficit_mul_eq`, `unitary_plaqDeficit_mul_sub_le`,
  `boxIterIntegral_neg_symm`, `boxProbExpect_odd_eq_zero_of_even`,
  `boxProbExpect_oddLinear_le_of_almostEven`,
  `chartBox_shiftedPlaqDeficit_quadratic_response_le`).
  Proves the exact unitary plaquette-deficit product decomposition and Cauchy-Schwarz
  cross-term bound, proves reflection symmetry of boxIterIntegral on [-r, r]^D and
  even-symmetrized odd-pickup expectation bounds under midpoint-convex densities, and
  deduces purely quadratic squared-Frobenius mean response of shifted plaquette deficits
  across all compact connected simple Lie groups.
* CFQR3 (`plaqReadsOutsideBall`, `exteriorPlaqDeficitSum4D`,
  `continuousExteriorPlaqBump4D`, `continuousExteriorPlaqBump4D_laws`,
  `pyramidRungTelescope_annulusCondCentred_uvWindow_mgf`,
  `quarticScale_mul_sixteenthPow_bounded_vs_fourthPow_unbounded`).
  Constructs a continuous [0, 1] exterior plaquette cutoff outside ballLinkPred,
  welds CTSP4's zero-Holder nested-link-set exponential-moment telescope directly into
  BCT5's annulus MGF and complement-weight theorem, and proves uniform boundedness of
  R^4 * (1 / 16)^(r + 1) contrasted against divergence of the linear (1 / 4)^(r + 1)
  scaling.

## Domain of the theorems

The unitary matrix identities in CFQR2 hold for all square dimensions d, and the
reflection and mean-response theorems hold for all continuous midpoint-convex densities on
symmetric boxes [-r, r]^D (0 < r, 0 < kappa). CFQR1 holds for every compact connected
simple Lie group (G, L) on non-wrapping four-dimensional cubes 2 * R_loc + 9 < M_c
and doubled fine lattices. CFQR3 holds for every compact topological group across all
four-dimensional pyramid towers.
GRADE AT ENTRY (2026-12-08, the desk; root 952; the text read has the digest
1305161132 70745).

WHAT IT BINDS. Wilson's expectation ymExpect4D on the cubes, the pyramid conditional mean
pyrCondExpect and the trajectory conditional mean trajCondExpect of the block ladder, root
892's soft good exterior event and its annulus mean (softGoodExteriorEvent,
annulusCondCentred, ballCondExpect, fieldMean), the pair deficit of a plaquette holonomy
and the stapled path deficit of an active coarse link at a coarse field (pairDeficit,
stapledPathDeficit, regCollarPlaquettes, regActiveCoarseLinks, treeLinkFinset), root 929's
curved trilinear smooth field, and the chart-box mean boxProbExpect of a density on a
symmetric box.

WHAT IT PROVES.
(CFQR1) localCarrierLogRadius, localCarrierLogRadius_props, card_boxPlaqs4D_le,
    ballAnchorSite4D, gaugeUnfixed_ball_curvedChartExtraction4D,
    gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le: THE SMOOTH FINE FIELD OF A
    COARSE FIELD THAT IS SMOOTH ON A BALL, WITH NO GAUGE FIXED. For a coarse field Vc on a
    cube of side M_c with 2 (R_loc + 4) + 1 < M_c whose coarse plaquettes based in the ball
    of radius R_loc + 4 around z0 have pair deficit at most T_c, and
    r_Y = 12 (2 (R_loc + 4) + 1)^2 sqrt(2 (R_loc + 4)) sqrt(T_c) at most the group's log
    radius (which is at most 1/40): there is a fine field U_sm on the doubled torus that is
    1 on every tree link, whose plaquettes in regCollarPlaquettes of the ball of radius
    R_loc have pair deficit at most
    delta_sm = ((1 + theta)^2 / 16) T_c + 527000 (1 + theta)(1 + tau) r_Y^4,
    and whose stapled path deficit against Vc at every active coarse link of that ball is
    at most 64 delta_sm (theta > 0, theta tau = 1). The count of the plaquettes of a box,
    at most 6 (R + 1)^4, is free of the side of the torus.
(CFQR2) unitary_plaqDeficit_mul_eq, unitary_plaqDeficit_mul_sub_le,
    boxIterIntegral_neg_symm, boxProbExpect_odd_eq_zero_of_even,
    boxProbExpect_oddLinear_le_of_almostEven,
    chartBox_shiftedPlaqDeficit_quadratic_response_le: THE RESPONSE OF A PLAQUETTE DEFICIT
    TO A SMOOTH BACKGROUND HAS NO LINEAR TERM. For unitary P, Q the deficit of P Q is the
    sum of the two deficits plus Re tr((P - 1)^H P (Q - 1)), and the cross term is at most
    the product of the Frobenius norms of P - 1 and Q - 1, which equals
    2 sqrt(deficit P * deficit Q). On a symmetric box an odd function has mean 0 under an
    even density; under a kappa-strongly midpoint convex density whose odd part has slope
    l_asym an odd pickup with Lipschitz constant L_lip has mean at most
    L_lip l_asym / kappa. So the mean of the deficit of P_sm Q(x) under W_1 minus the mean
    of the deficit of Q(x) under W_0 is at most
    |P_sm - 1|^2 + (1/2)(C_lin (l_D + l_asym) / kappa + C_rem r^2)^2 + L_def l_D / kappa,
    with l_D the slope of W_1 - W_0.
(CFQR3) plaqReadsOutsideBall, exteriorPlaqDeficitSum4D, continuousExteriorPlaqBump4D,
    continuousExteriorPlaqBump4D_laws,
    pyramidRungTelescope_annulusCondCentred_uvWindow_mgf,
    quarticScale_mul_sixteenthPow_bounded_vs_fourthPow_unbounded: THE OUTSIDE CUTOFF AND
    THE TELESCOPE OF THE RUNGS. A continuous cutoff with values in [0, 1] that reads only
    the links outside a ball, equals 1 where every outside plaquette has deficit at most
    eps0 / 2, and is 0 unless every outside plaquette has deficit below eps0. FROM a
    telescope of the pyramid conditional mean minus the field mean into J rung terms d_j,
    each not reading the trajectory links of its set Q_j (the sets nested), with the
    conditional means over Q_(j+1) of exp(a d_j) and of exp(-a d_j) at most exp(s_j) and
    the sum of the s_j at most S_tot: the mean under Wilson's weight of
    exp(a |annulus mean|) on the soft good exterior event is at most e (2 e^(S_tot) + 1),
    and the weight of the complement of that event is at most R (a B + 1) times the mean
    of 1 - cutoff. For R at most 2^(r+1) (R' + 1): R^4 (1/16)^(r+1) is at most (R' + 1)^4
    for every r, while at R = 2^(r+1) (R' + 1) - 1 the product R^4 (1/4)^(r+1) is at least
    4^(r+1).

HOW IT MEETS THE OTHER ROOTS. It is part (b) of the rung theorem (the finish line page,
section 2): the one-sixteenth response of a pickup in the coarse chart. CFQR1 carries root
929's smooth field from a region in axial gauge to a ball with no gauge fixed; CFQR2 is
the chart-box form of the quadratic response; CFQR3 is the weld of per-rung exponential
moments into root 892's two pyramid bounds, which the finish line's S3 (hmgf) asks: S3 is
reached FROM the telescope and the per-rung bounds. For part (c): U_sm is 1 on the tree
links, so it is a reference field in one gauge for root 951's link form
(PocketMeanLinkDistanceHyp), and its own cost is bounded through delta_sm.

ITS STRENGTH. CFQR1, CFQR2, the cutoff's laws and the two scale bounds have no hypothesis
beyond the ones they name (the coarse deficits at most T_c on the ball and the cap on r_Y;
the convexity, the slopes and the Lipschitz constants of the box densities).
pyramidRungTelescope_annulusCondCentred_uvWindow_mgf takes the telescope htel_eq and the
per-rung bounds hstep_pos, hstep_neg, hS_sum as hypotheses; no statement of the module
derives them. CFQR2's statements are on chart boxes and bind no lattice weight.

THE DOMAIN OF ITS THEOREMS. CFQR1: every compact connected simple Lie group with its
matrix carrier, every cube of side M_c with 2 (R_loc + 4) + 1 < M_c and its doubled torus,
T_c >= 0, theta > 0, theta tau = 1. CFQR2: unitary matrices of every dimension, symmetric
boxes of every dimension, r > 0, kappa > 0. CFQR3: every compact second countable
Hausdorff group with a continuous plaquette function, every cube, every ladder of r + 1
rungs with 2^(r+1) (R' + 1) <= R + 1, a >= 0, eps0 > 0.

THE CONTROL WORKS: the false claim (2 - Re tr(1 * 1) = 1 for the identity of U(2), drawn
from the product identity, whose right side there is 0 + 0 + 0) is rejected with a type
mismatch at the claim, LEAN_RC=1.

Every one of the eighteen names of the module's header is a declaration of the module; its
probe has seventeen axiom statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

noncomputable section

private lemma ite_pos_cfqr {P : Prop} [Decidable P] (h : P) {α : Type*} (a b : α) :
    (if P then a else b) = a := by
  by_cases h' : P
  · simp [h']
  · exact absurd h h'

private lemma ite_neg_cfqr {P : Prop} [Decidable P] (h : ¬ P) {α : Type*} (a b : α) :
    (if P then a else b) = b := by
  by_cases h' : P
  · exact absurd h' h
  · simp [h']

/-!
## Section 1 (CFQR1): Gauge-Unfixed Local Axial-Comb Chart Extraction and Smooth
   Subdivision Feed into CTSP2
-/

/-- **`CFQR1` (`localCarrierLogRadius`).**
    Group-intrinsic positive Frobenius radius (`≤ 1 / 40`) within which `logVec` inverts
    `expEucl` on `carrierRange L` with norm `≤ 2 * frobNorm (g - 1) ≤ 1 / 20`. -/
def localCarrierLogRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  min (Classical.choose
    (exists_ball_subset_exp_lieTangent (carrierRange L) (isClosed_carrierRange L))) (1 / 40)

/-- **`CFQR1` (`localCarrierLogRadius_props`).**
    Positivity, `≤ 1 / 40` ceiling, and exact `logVec` inversion on `carrierRange L`
    whenever `2 * frobNorm (g.1.1 - 1) ≤ localCarrierLogRadius L`. -/
theorem localCarrierLogRadius_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < localCarrierLogRadius L ∧
    localCarrierLogRadius L ≤ 1 / 40 ∧
    ∀ (g : carrierRange L),
      2 * frobNorm (((g.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ≤ localCarrierLogRadius L →
      ‖logVec (carrierRange L) (isClosed_carrierRange L) g‖ ≤
        2 * frobNorm (((g.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ∧
      ‖logVec (carrierRange L) (isClosed_carrierRange L) g‖ ≤ 1 / 20 ∧
      expEucl (carrierRange L) (isClosed_carrierRange L)
        (logVec (carrierRange L) (isClosed_carrierRange L) g) = g := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hδ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hCl)).1
  have hpos : 0 < localCarrierLogRadius L := lt_min hδ (by norm_num)
  have hle40 : localCarrierLogRadius L ≤ 1 / 40 := min_le_right _ _
  refine ⟨hpos, hle40, fun g hg ↦ ?_⟩
  have hfn_nn : 0 ≤ frobNorm (((g.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) := frobNorm_nonneg _
  have hlt_rad : frobNorm (((g.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) <
      Classical.choose (exists_ball_subset_exp_lieTangent H hCl) := by
    have h1 : localCarrierLogRadius L ≤
        Classical.choose (exists_ball_subset_exp_lieTangent H hCl) := min_le_left _ _
    linarith
  obtain ⟨P, hP, hP_le, hP_eq⟩ :=
    (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hCl)).2 g.1 g.2 hlt_rad
  let xP := (chartToLie H hCl).symm ⟨P, hP⟩
  have hxP_norm : ‖xP‖ = frobNorm P := by
    have h := frobNorm_chartToLie H hCl xP
    rw [(chartToLie H hCl).apply_symm_apply] at h
    exact h.symm
  have hxP_20 : ‖xP‖ ≤ 1 / 20 := by
    rw [hxP_norm]
    linarith
  have hxP_10 : ‖xP‖ ≤ 1 / 10 := hxP_20.trans (by norm_num)
  have hexp_xP : expEucl H hCl xP = g := by
    apply Subtype.ext
    apply Subtype.ext
    have hg_mat : ((g.1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp P :=
      congrArg Subtype.val hP_eq
    rw [hg_mat]
    change NormedSpace.exp (chartToLie H hCl xP).1 = NormedSpace.exp P
    exact congrArg (fun M ↦ NormedSpace.exp M)
      (congrArg Subtype.val ((chartToLie H hCl).apply_symm_apply ⟨P, hP⟩))
  have hlog : logVec H hCl g = xP := by
    rw [← hexp_xP, logVec_expEucl H hCl hxP_10]
  rw [hlog, hxP_norm]
  exact ⟨hP_le, by rw [← hxP_norm]; exact hxP_20, hexp_xP⟩

/-- **`CFQR1` (`card_boxPlaqs4D_le`).**
    Volume-free cardinality bound `#(boxPlaqs4D M R z_anchor) ≤ 6 * (R + 1) ^ 4` on
    `cube4 M` (`[NeZero M]`), independent of the global torus side `M`. -/
theorem card_boxPlaqs4D_le (M R : ℕ) [NeZero M] (z_anchor : Site4D (cube4 M)) :
    (boxPlaqs4D M R z_anchor).card ≤ 6 * (R + 1) ^ 4 := by
  let toGrid : { p : Plaquette4D (cube4 M) // p ∈ boxPlaqs4D M R z_anchor } →
      (Fin 4 → Fin (R + 1)) × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
    fun ⟨p, hp⟩ ↦
      (fun α ↦ ⟨relBoxCoord4D z_anchor p.1 α,
        Nat.lt_succ_of_le ((Finset.mem_filter.mp hp).2 α)⟩, p.2)
  have hinj : Function.Injective toGrid := by
    rintro ⟨⟨y₁, pl₁⟩, hp₁⟩ ⟨⟨y₂, pl₂⟩, hp₂⟩ heq
    have hpl : pl₁ = pl₂ := congrArg Prod.snd heq
    have hy : y₁ = y₂ := by
      funext α
      have hcoord : relBoxCoord4D z_anchor y₁ α = relBoxCoord4D z_anchor y₂ α :=
        congrArg Fin.val (congrFun (congrArg Prod.fst heq) α)
      unfold relBoxCoord4D at hcoord
      have : NeZero (cube4 M α) := inferInstance
      have hsub : y₁ α - z_anchor α = y₂ α - z_anchor α := by
        rw [← ZMod.natCast_zmod_val (y₁ α - z_anchor α),
          ← ZMod.natCast_zmod_val (y₂ α - z_anchor α), hcoord]
      exact sub_left_inj.mp hsub
    subst hpl; subst hy; rfl
  have hcard_le := Fintype.card_le_of_injective toGrid hinj
  rw [Fintype.card_coe] at hcard_le
  have hpl6 : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpl6,
    Nat.mul_comm] at hcard_le
  exact hcard_le

/-- **`CFQR1` (`ballAnchorSite4D`).**
    Shifted box anchor `z₀ - (K, K, K, K)` placing the symmetric `ℓ^∞` ball of radius `K`
    around `z₀` inside `[0, 2 * K]^4` relative to `ballAnchorSite4D z₀ K`. -/
def ballAnchorSite4D {M : ℕ} (z₀ : Site4D (cube4 M)) (K : ℕ) : Site4D (cube4 M) :=
  fun α ↦ z₀ α - (K : ZMod (cube4 M α))

private lemma ballAnchor_coord_iff {M : ℕ} [NeZero M] (z₀ x : Site4D (cube4 M)) {K : ℕ}
    (hKM : 2 * K < M) :
    (siteInfDist z₀ x ≤ K → ∀ α : Fin 4, relBoxCoord4D (ballAnchorSite4D z₀ K) x α ≤ 2 * K) ∧
    ((∀ α : Fin 4, relBoxCoord4D (ballAnchorSite4D z₀ K) x α ≤ 2 * K) →
      siteInfDist z₀ x ≤ K) := by
  refine ⟨fun hdist α ↦ ?_, fun hbox ↦ ?_⟩
  · have hα : torusCoordDist (cube4 M α) (z₀ α) (x α) ≤ K := by
      have hsup : torusCoordDist (cube4 M α) (z₀ α) (x α) ≤ siteInfDist z₀ x :=
        Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist (cube4 M μ) (z₀ μ) (x μ))
          (Finset.mem_univ α)
      exact hsup.trans hdist
    unfold torusCoordDist at hα
    have : NeZero (cube4 M α) := inferInstance
    have hM_eq : cube4 M α = M := rfl
    unfold relBoxCoord4D ballAnchorSite4D
    have hrew : x α - (z₀ α - (K : ZMod (cube4 M α))) =
        (x α - z₀ α) + (K : ZMod (cube4 M α)) := by ring
    rw [hrew]
    rcases min_cases (z₀ α - x α).val (x α - z₀ α).val with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hα
      set d := (z₀ α - x α).val
      have hd_cast : (d : ZMod (cube4 M α)) = z₀ α - x α := ZMod.natCast_zmod_val _
      have hsum : (x α - z₀ α) + (K : ZMod (cube4 M α)) = ((K - d : ℕ) : ZMod (cube4 M α)) := by
        rw [Nat.cast_sub hα, hd_cast]; ring
      rw [hsum, ZMod.val_natCast_of_lt (by rw [hM_eq]; omega)]
      omega
    · rw [hm] at hα
      set d := (x α - z₀ α).val
      have hd_cast : (d : ZMod (cube4 M α)) = x α - z₀ α := ZMod.natCast_zmod_val _
      have hsum : (x α - z₀ α) + (K : ZMod (cube4 M α)) = ((d + K : ℕ) : ZMod (cube4 M α)) := by
        rw [Nat.cast_add, hd_cast]
      rw [hsum, ZMod.val_natCast_of_lt (by rw [hM_eq]; omega)]
      omega
  · unfold siteInfDist
    refine Finset.sup_le fun α _ ↦ ?_
    have hr_le : relBoxCoord4D (ballAnchorSite4D z₀ K) x α ≤ 2 * K := hbox α
    set r := relBoxCoord4D (ballAnchorSite4D z₀ K) x α
    have : NeZero (cube4 M α) := inferInstance
    have hM_eq : cube4 M α = M := rfl
    have hr_cast : (r : ZMod (cube4 M α)) = (x α - z₀ α) + (K : ZMod (cube4 M α)) := by
      have h1 : (r : ZMod (cube4 M α)) = x α - ballAnchorSite4D z₀ K α :=
        ZMod.natCast_zmod_val _
      rw [h1]; unfold ballAnchorSite4D; ring
    unfold torusCoordDist
    by_cases hKr : K ≤ r
    · have hdiff : x α - z₀ α = ((r - K : ℕ) : ZMod (cube4 M α)) := by
        rw [Nat.cast_sub hKr, hr_cast]; ring
      have hv : (x α - z₀ α).val = r - K := by
        rw [hdiff]; exact ZMod.val_natCast_of_lt (by rw [hM_eq]; omega)
      exact (min_le_right _ _).trans (by omega)
    · have hrK : r ≤ K := by omega
      have hdiff : z₀ α - x α = ((K - r : ℕ) : ZMod (cube4 M α)) := by
        rw [Nat.cast_sub hrK, hr_cast]; ring
      have hv : (z₀ α - x α).val = K - r := by
        rw [hdiff]; exact ZMod.val_natCast_of_lt (by rw [hM_eq]; omega)
      exact (min_le_left _ _).trans (by omega)

private lemma regCollar4_ball_subset_ball_add4 {M : ℕ} [NeZero M]
    (z₀ : Site4D (cube4 M)) (R_loc : ℕ) :
    regCollarBlocks (cube4 M) 4 (concentricBlockBall4D z₀ R_loc) ⊆
      concentricBlockBall4D z₀ (R_loc + 4) := by
  intro x hx
  obtain ⟨_, w, hw, hxw⟩ := Finset.mem_filter.mp hx
  have hzw : siteInfDist z₀ w ≤ R_loc := (Finset.mem_filter.mp hw).2
  have hwx : siteInfDist w x ≤ 4 := by rw [siteInfDist_symm]; exact hxw
  have htr := siteInfDist_triangle z₀ w x
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩

private lemma frobNorm_sq_eq_sum_normSq_cfqr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (A i j) := by
  rw [← frobInner_self_eq_frobNorm_sq]
  unfold frobInner Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **`CFQR1` (`gaugeUnfixed_ball_curvedChartExtraction4D`).**
    For any gauge-unfixed coarse field `Vc : Link4D (cube4 M_c) → G` on a non-wrapping cube
    `2 * (R_loc + 4) + 1 < M_c` whose coarse plaquettes based in
    `concentricBlockBall4D z₀ (R_loc + 4)` have `pairDeficit ≤ T_c`, once the local
    axial-comb bound `12 * (2 * (R_loc + 4) + 1)^2 * √(2 * (R_loc + 4)) * √T_c ≤
    localCarrierLogRadius L` holds, there exist `g_c` and `Y` representing `Vc` in
    `carrierRange L` on `regCollarBlocks (cube4 M_c) 4 (concentricBlockBall4D z₀ R_loc)`
    with uniform norm ceiling `‖Y ℓ‖ ≤ r_Y ≤ 1 / 20` everywhere. -/
theorem gaugeUnfixed_ball_curvedChartExtraction4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M_c R_loc : ℕ} [NeZero M_c] (hM_c : 2 * (R_loc + 4) + 1 < M_c)
    (z₀ : Site4D (cube4 M_c)) (Vc : Link4D (cube4 M_c) → G)
    {T_c : ℝ} (hTc_nn : 0 ≤ T_c)
    (hVc_plaq : ∀ P : Plaquette4D (cube4 M_c),
      P.1 ∈ concentricBlockBall4D z₀ (R_loc + 4) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    (hTc_cap : 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
      localCarrierLogRadius L) :
    let r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
    ∃ (g_c : Site4D (cube4 M_c) → G)
      (Y : Link4D (cube4 M_c) → EuclideanSpace ℝ (Fin (blockFibreLieDim L))),
      0 ≤ r_Y ∧ r_Y ≤ 1 / 20 ∧
      (∀ ℓ : Link4D (cube4 M_c), ‖Y ℓ‖ ≤ r_Y) ∧
      (∀ ℓ : Link4D (cube4 M_c),
        ℓ.1 ∈ regCollarBlocks (cube4 M_c) 4 (concentricBlockBall4D z₀ R_loc) →
        carrierOnto L (Vc ℓ) =
          carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ)) := by
  intro r_Y
  let K := R_loc + 4
  let z_a := ballAnchorSite4D z₀ K
  let Λ₄ := regCollarBlocks (cube4 M_c) 4 (concentricBlockBall4D z₀ R_loc)
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  obtain ⟨_, hrad_40, hlog_inv⟩ := localCarrierLogRadius_props L
  have hrY_nn : 0 ≤ r_Y := by dsimp only [r_Y]; positivity
  have hrY_20 : r_Y ≤ 1 / 20 := hTc_cap.trans (hrad_40.trans (by norm_num))
  let g_c : Site4D (cube4 M_c) → G := fun x ↦ (boxAxialTreeHolonomy4D Vc z_a x)⁻¹
  let Y : Link4D (cube4 M_c) → EuclideanSpace ℝ (Fin (blockFibreLieDim L)) :=
    fun ℓ ↦
      if ℓ.1 ∈ Λ₄ then logVec H hCl (carrierOnto L (boxAxialGauge4D Vc z_a ℓ)) else 0
  have hplaq_sum : ∑ p ∈ boxPlaqs4D M_c (2 * K) z_a,
      ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc p)) ≤
      (6 * (2 * (K : ℝ) + 1) ^ 4) * T_c := by
    have hterm : ∀ p ∈ boxPlaqs4D M_c (2 * K) z_a,
        (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc p) ≤ T_c := by
      intro p hp
      have hbox := (Finset.mem_filter.mp hp).2
      have hdist := (ballAnchor_coord_iff z₀ p.1 (by dsimp [K]; omega)).2 hbox
      have hmem : p.1 ∈ concentricBlockBall4D z₀ K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hdist⟩
      have hp_le := hVc_plaq p hmem
      rwa [pairDeficit_one_left] at hp_le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((boxPlaqs4D M_c (2 * K) z_a).card : ℝ) ≤ 6 * (2 * (K : ℝ) + 1) ^ 4 := by
      have hc := card_boxPlaqs4D_le M_c (2 * K) z_a
      exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hcard hTc_nn
  have hfrob_on_Λ₄ : ∀ ℓ : Link4D (cube4 M_c), ℓ.1 ∈ Λ₄ →
      2 * frobNorm ((((carrierOnto L (boxAxialGauge4D Vc z_a ℓ)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ≤ r_Y := by
    intro ℓ hℓ
    have hball : ℓ.1 ∈ concentricBlockBall4D z₀ K :=
      regCollar4_ball_subset_ball_add4 z₀ R_loc hℓ
    have hdist : siteInfDist z₀ ℓ.1 ≤ K := (Finset.mem_filter.mp hball).2
    have hbox : ∀ α : Fin 4, relBoxCoord4D z_a ℓ.1 α ≤ 2 * K :=
      (ballAnchor_coord_iff z₀ ℓ.1 (by dsimp [K]; omega)).1 hdist
    have hladder := (boxAxialGauge4D_plaqLadder_deficit_and_frob_le
      (R := 2 * K) hM_c L.carrier.rep Vc z_a ℓ.1 hbox ℓ.2).2.2
    have hfrob_sq : frobNorm ((((carrierOnto L (boxAxialGauge4D Vc z_a ℓ)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 ≤
        6 * (2 * (K : ℝ)) * ((6 * (2 * (K : ℝ) + 1) ^ 4) * T_c) := by
      rw [frobNorm_sq_eq_sum_normSq_cfqr]
      refine hladder.trans ?_
      have h6K : (0 : ℝ) ≤ 6 * ((2 * K : ℕ) : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hplaq_sum h6K
      have hcast : 6 * ((2 * K : ℕ) : ℝ) * ((6 * (2 * (K : ℝ) + 1) ^ 4) * T_c) =
          6 * (2 * (K : ℝ)) * ((6 * (2 * (K : ℝ) + 1) ^ 4) * T_c) := by push_cast; ring
      rwa [hcast] at hm
    have h4_sq : (2 * frobNorm ((((carrierOnto L (boxAxialGauge4D Vc z_a ℓ)).1 :
        Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)) ^ 2 ≤ r_Y ^ 2 := by
      have hrhs_sq : r_Y ^ 2 =
          4 * (6 * (2 * (K : ℝ)) * ((6 * (2 * (K : ℝ) + 1) ^ 4) * T_c)) := by
        dsimp only [r_Y, K]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hTc_nn]
        ring
      rw [hrhs_sq, mul_pow]
      linarith
    have habs := sq_le_sq.mp h4_sq
    rwa [abs_of_nonneg (mul_nonneg zero_le_two (frobNorm_nonneg _)),
      abs_of_nonneg hrY_nn] at habs
  refine ⟨g_c, Y, hrY_nn, hrY_20, fun ℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · dsimp only [Y]
    by_cases hℓ : ℓ.1 ∈ Λ₄
    · rw [ite_pos_cfqr hℓ]
      have hf := hfrob_on_Λ₄ ℓ hℓ
      exact (hlog_inv _ (hf.trans hTc_cap)).1.trans hf
    · rw [ite_neg_cfqr hℓ, norm_zero]
      exact hrY_nn
  · have hf := hfrob_on_Λ₄ ℓ hℓ
    have hexp := (hlog_inv _ (hf.trans hTc_cap)).2.2
    have hY_eq : Y ℓ = logVec H hCl (carrierOnto L (boxAxialGauge4D Vc z_a ℓ)) := by
      dsimp only [Y]; rw [ite_pos_cfqr hℓ]
    have hcc : carrierOnto L (curvedCoarseChartField4D L Y ℓ) =
        carrierOnto L (boxAxialGauge4D Vc z_a ℓ) := by
      unfold curvedCoarseChartField4D
      rw [(liftFromCarrier_laws L).2, hY_eq, hexp]
    have hgt_id : Vc ℓ = gaugeTransform4D g_c (boxAxialGauge4D Vc z_a) ℓ := by
      dsimp only [g_c]
      unfold boxAxialGauge4D gaugeTransform4D
      dsimp only
      group
    rw [hgt_id]
    unfold gaugeTransform4D
    rw [map_mul, map_mul, map_mul, map_mul, hcc]

/-- **`CFQR1` (`gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le`).**
    Gauge-unfixed smooth trilinear subdivision theorem on `concentricBlockBall4D z₀ R_loc`:
    for any `Vc : Link4D (cube4 M_c) → G` with small coarse plaquette deficits `≤ T_c` on
    `concentricBlockBall4D z₀ (R_loc + 4)`, there exists a smooth fine field `U_sm` equal to
    `1` on all tree links (`treeGaugeFixedNonTree hNf U_sm w = U_sm w.1`) whose fine
    plaquette deficits on `regCollarPlaquettes` contract by `(1 + θ)^2 / 16 * T_c + O(T_c^2)`
    and whose active stapled-path deficits against `Vc` are `≤ 64 * δ_sm`. -/
theorem gaugeUnfixed_curvedTrilinearSmoothField4D_ball_deficits_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M_c R_loc : ℕ} [NeZero M_c] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * cube4 M_c μ)
    (hM_c : 2 * (R_loc + 4) + 1 < M_c)
    (z₀ : Site4D (cube4 M_c)) (Vc : Link4D (cube4 M_c) → G)
    {T_c : ℝ} (hTc_nn : 0 ≤ T_c)
    (hVc_plaq : ∀ P : Plaquette4D (cube4 M_c),
      P.1 ∈ concentricBlockBall4D z₀ (R_loc + 4) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) ≤ T_c)
    (hTc_cap : 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
      localCarrierLogRadius L)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    let r_Y := 12 * (2 * ((R_loc + 4 : ℕ) : ℝ) + 1) ^ 2 *
      Real.sqrt (2 * ((R_loc + 4 : ℕ) : ℝ)) * Real.sqrt T_c
    let δ_sm := ((1 + θ) ^ 2 / 16) * T_c + 527000 * (1 + θ) * (1 + τ) * r_Y ^ 4
    let Λ := concentricBlockBall4D z₀ R_loc
    ∃ U_sm : Link4D Nf → G,
      (∀ e : Link4D Nf, e ∈ treeLinkFinset (Nc := cube4 M_c) (Nf := Nf) → U_sm e = 1) ∧
      (∀ p ∈ regCollarPlaquettes hNf Λ,
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D U_sm p) ≤ δ_sm) ∧
      (∀ ℓ ∈ regActiveCoarseLinks (cube4 M_c) Λ,
        stapledPathDeficit L.carrier.rep U_sm ℓ (Vc ℓ) ≤ 64 * δ_sm) := by
  intro r_Y δ_sm Λ
  obtain ⟨g_c, Y, hrY_nn, hrY_20, hY_all, hVc_on⟩ :=
    gaugeUnfixed_ball_curvedChartExtraction4D L hM_c z₀ Vc hTc_nn hVc_plaq hTc_cap
  let Vc_loc : Link4D (cube4 M_c) → G := gaugeTransform4D g_c (curvedCoarseChartField4D L Y)
  have hchar_eq : ∀ {a b : G}, carrierOnto L a = carrierOnto L b →
      charPlaq G L.carrier.rep a = charPlaq G L.carrier.rep b := fun {a b} hab ↦ by
    have h1 : charPlaq G L.carrier.rep a = L.carrier.wilsonPlaq a := rfl
    have h2 : charPlaq G L.carrier.rep b = L.carrier.wilsonPlaq b := rfl
    rw [h1, h2, wilsonPlaq_eq_matrixPlaq L a, wilsonPlaq_eq_matrixPlaq L b, hab]
  have hVloc_plaq : ∀ P : Plaquette4D (cube4 M_c),
      P.1 ∈ regCollarBlocks (cube4 M_c) 2 Λ →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc_loc P) ≤ T_c := by
    intro P hP2
    have hP4 : P.1 ∈ regCollarBlocks (cube4 M_c) 4 Λ :=
      regCollarBlocks_mono Λ (by norm_num) hP2
    have hsh4 : ∀ ρ : Fin 4, shiftSite4D P.1 ρ ∈ regCollarBlocks (cube4 M_c) 4 Λ :=
      fun ρ ↦ mem_regCollarBlocks_of_shift Λ (by norm_num) hP2 ρ
    have hhol : carrierOnto L (plaquetteHolonomy4D Vc_loc P) =
        carrierOnto L (plaquetteHolonomy4D Vc P) := by
      unfold plaquetteHolonomy4D
      dsimp only
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        ← hVc_on (P.1, P.2.1.1) hP4,
        ← hVc_on (shiftSite4D P.1 P.2.1.1, P.2.1.2) (hsh4 P.2.1.1),
        ← hVc_on (shiftSite4D P.1 P.2.1.2, P.2.1.1) (hsh4 P.2.1.2),
        ← hVc_on (P.1, P.2.1.2) hP4,
        ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    have hdef_eq : pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc_loc P) =
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P) := by
      rw [pairDeficit_one_left, pairDeficit_one_left, hchar_eq hhol]
    rw [hdef_eq]
    exact hVc_plaq P (regCollar4_ball_subset_ball_add4 z₀ R_loc hP4)
  have hctsp := curvedTrilinearSmoothField4D_plaq_and_stapled_deficits_le L hNf Λ g_c Y Vc_loc
    (fun _ ↦ rfl) hrY_nn hrY_20 hTc_nn (fun ℓ _ ↦ hY_all ℓ) hVloc_plaq hθ hθτ
  refine ⟨curvedTrilinearSmoothField4D L hNf g_c Y,
    (curvedTrilinearSmoothField4D_tree_and_corner_exact L hNf g_c Y).1, hctsp.1,
    fun ℓ hℓ ↦ ?_⟩
  have hℓ1 : ℓ.1 ∈ regCollarBlocks (cube4 M_c) 1 Λ := (regActive_endpoints_mem_collar Λ hℓ).1
  have hℓ4 : ℓ.1 ∈ regCollarBlocks (cube4 M_c) 4 Λ :=
    regCollarBlocks_mono Λ (by norm_num) hℓ1
  have hstap_eq : stapledPathDeficit L.carrier.rep
        (curvedTrilinearSmoothField4D L hNf g_c Y) ℓ (Vc ℓ) =
      stapledPathDeficit L.carrier.rep
        (curvedTrilinearSmoothField4D L hNf g_c Y) ℓ (Vc_loc ℓ) := by
    unfold stapledPathDeficit
    congr 2
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ hchar_eq ?_
    rw [map_mul, map_mul, hVc_on ℓ hℓ4]
  rw [hstap_eq]
  exact hctsp.2 ℓ hℓ

/-!
## Section 2 (CFQR2): Exact Unitary Plaquette-Deficit Decomposition, Even-Symmetrized
   Linear Cancellation, and Quadratic Chart Mean Response
-/

/-- **`CFQR2` (`unitary_plaqDeficit_mul_eq`).**
    Exact unitary plaquette-deficit product identity: for any `d : ℕ` and
    `P, Q ∈ Matrix.unitaryGroup (Fin d) ℂ`,
    `(d - Re Tr (P * Q)) = (d - Re Tr P) + (d - Re Tr Q) + Re Tr ((P - 1)ᴴ P (Q - 1))`. -/
theorem unitary_plaqDeficit_mul_eq {d : ℕ}
    (P Q : Matrix.unitaryGroup (Fin d) ℂ) :
    ((d : ℝ) - (Matrix.trace (P * Q).1).re) =
      ((d : ℝ) - (Matrix.trace P.1).re) +
      ((d : ℝ) - (Matrix.trace Q.1).re) +
      (Matrix.trace ((P.1 - 1)ᴴ * P.1 * (Q.1 - 1))).re := by
  have hP : P.1ᴴ * P.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp P.2
  have halg : (P.1 - 1)ᴴ * P.1 * (Q.1 - 1) =
      P.1 + Q.1 - (1 : Matrix (Fin d) (Fin d) ℂ) - P.1 * Q.1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, hP,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    abel
  have htr1 : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hmul : (P * Q).1 = P.1 * Q.1 := rfl
  have htr_alg : (Matrix.trace ((P.1 - 1)ᴴ * P.1 * (Q.1 - 1))).re =
      (Matrix.trace P.1).re + (Matrix.trace Q.1).re - (d : ℝ) -
        (Matrix.trace (P.1 * Q.1)).re := by
    rw [halg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htr1]
  rw [hmul, htr_alg]
  ring

private lemma abs_frobInner_le_mul_cfqr {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner X Y| ≤ frobNorm X * frobNorm Y := by
  by_cases hX0 : X = 0
  · rw [hX0, frobNorm_zero, zero_mul]; unfold frobInner; simp
  · have hXp : 0 < frobNorm X := frobNorm_pos_iff.mpr hX0
    let t : ℝ := frobInner X Y / frobNorm X ^ 2
    have hnn : 0 ≤ frobInner (Y - t • X) (Y - t • X) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm Y X, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm Y ^ 2 - t * frobInner X Y -
          (t * frobInner X Y - t * (t * frobNorm X ^ 2)) =
        frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2 := by
      dsimp [t]; field_simp [hXp.ne']; ring
    rw [hsimp] at hnn
    have hsq : (frobInner X Y) ^ 2 ≤ (frobNorm X * frobNorm Y) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hnn (sq_nonneg (frobNorm X))
      have hdiv : (frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2) * frobNorm X ^ 2 =
          (frobNorm X * frobNorm Y) ^ 2 - (frobInner X Y) ^ 2 := by
        field_simp [hXp.ne']
      rw [hdiv] at hm
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at habs

private lemma frobNorm_unitary_conjTranspose_mul_cfqr {d : ℕ}
    (P : Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (P.1ᴴ * A) = frobNorm A := by
  have hsq : frobNorm (P.1ᴴ * A) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    have hPP : P.1 * P.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
    have h1 : (P.1ᴴ * A)ᴴ * (P.1ᴴ * A) = Aᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc P.1 P.1ᴴ A, hPP, Matrix.one_mul]
    rw [h1]
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at habs

/-- **`CFQR2` (`unitary_plaqDeficit_mul_sub_le`).**
    Cauchy-Schwarz cross-term bound on unitary plaquette deficits:
    `|((d - Re Tr(P * Q)) - (d - Re Tr Q)) - (d - Re Tr P)| ≤
      frobNorm (P.1 - 1) * frobNorm (Q.1 - 1)` and equals
    `2 * √((d - Re Tr P) * (d - Re Tr Q))`. -/
theorem unitary_plaqDeficit_mul_sub_le {d : ℕ}
    (P Q : Matrix.unitaryGroup (Fin d) ℂ) :
    |(((d : ℝ) - (Matrix.trace (P * Q).1).re) -
        ((d : ℝ) - (Matrix.trace Q.1).re)) -
      ((d : ℝ) - (Matrix.trace P.1).re)| ≤
      frobNorm (P.1 - 1) * frobNorm (Q.1 - 1) ∧
    frobNorm (P.1 - 1) * frobNorm (Q.1 - 1) =
      2 * Real.sqrt (((d : ℝ) - (Matrix.trace P.1).re) *
        ((d : ℝ) - (Matrix.trace Q.1).re)) := by
  have hmul := unitary_plaqDeficit_mul_eq P Q
  have hdiff : (((d : ℝ) - (Matrix.trace (P * Q).1).re) -
        ((d : ℝ) - (Matrix.trace Q.1).re)) -
      ((d : ℝ) - (Matrix.trace P.1).re) =
      (Matrix.trace ((P.1 - 1)ᴴ * P.1 * (Q.1 - 1))).re := by linarith
  have hfrob_eq : (Matrix.trace ((P.1 - 1)ᴴ * P.1 * (Q.1 - 1))).re =
      frobInner (P.1ᴴ * (P.1 - 1)) (Q.1 - 1) := by
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [hdiff, hfrob_eq]
    have hcs := abs_frobInner_le_mul_cfqr (P.1ᴴ * (P.1 - 1)) (Q.1 - 1)
    rwa [frobNorm_unitary_conjTranspose_mul_cfqr P (P.1 - 1)] at hcs
  · have hP := unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq P
    have hQ := unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq Q
    have hnnP : 0 ≤ (d : ℝ) - (Matrix.trace P.1).re := by linarith [sq_nonneg (frobNorm (P.1 - 1))]
    have hsq : (frobNorm (P.1 - 1) * frobNorm (Q.1 - 1)) ^ 2 =
        (2 * Real.sqrt (((d : ℝ) - (Matrix.trace P.1).re) *
          ((d : ℝ) - (Matrix.trace Q.1).re))) ^ 2 := by
      have hprod_nn : 0 ≤ ((d : ℝ) - (Matrix.trace P.1).re) *
          ((d : ℝ) - (Matrix.trace Q.1).re) :=
        mul_nonneg hnnP (by linarith [sq_nonneg (frobNorm (Q.1 - 1))])
      rw [mul_pow, mul_pow, Real.sq_sqrt hprod_nn]
      nlinarith
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)),
      Real.sqrt_sq (by positivity)] at habs

/-- **`CFQR2` (`boxIterIntegral_neg_symm`).**
    Reflection invariance `x ↦ -x` of `boxIterIntegral` on any symmetric box `[-r, r]^D`. -/
theorem boxIterIntegral_neg_symm :
    ∀ (D : ℕ) (r : ℝ) (f : (Fin D → ℝ) → ℝ),
      boxIterIntegral D (-r) r (fun x ↦ f (-x)) = boxIterIntegral D (-r) r f
  | 0, _, f => by
      dsimp only [boxIterIntegral]
      congr 1; funext i; exact Fin.elim0 i
  | D + 1, r, f => by
      dsimp only [boxIterIntegral]
      have hcons : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
          -(@Fin.cons D (fun _ ↦ ℝ) x₀ xs) = @Fin.cons D (fun _ ↦ ℝ) (-x₀) (-xs) := by
        intro x₀ xs; funext i
        refine @Fin.cases D (fun k ↦ -(@Fin.cons D (fun _ ↦ ℝ) x₀ xs) k =
          @Fin.cons D (fun _ ↦ ℝ) (-x₀) (-xs) k) rfl (fun _ ↦ rfl) i
      have hstep : ∀ x₀ : ℝ,
          boxIterIntegral D (-r) r (fun xs ↦ f (-(Fin.cons x₀ xs))) =
            boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons (-x₀) xs)) := by
        intro x₀
        simp_rw [hcons x₀]
        exact boxIterIntegral_neg_symm D r (fun xs ↦ f (Fin.cons (-x₀) xs))
      simp_rw [hstep]
      have hint := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ boxIterIntegral D (-r) r (fun xs ↦ f (Fin.cons u xs))) (a := -r) (b := r)
      simpa only [neg_neg] using hint

/-- **`CFQR2` (`boxProbExpect_odd_eq_zero_of_even`).**
    On any symmetric box `[-r, r]^D`, any odd function `φ (-x) = -φ x` has zero expectation
    under any even log-density `W (-x) = W x`. -/
theorem boxProbExpect_odd_eq_zero_of_even {D : ℕ} (r : ℝ)
    {W φ : (Fin D → ℝ) → ℝ}
    (hW_even : ∀ x, W (-x) = W x) (hφ_odd : ∀ x, φ (-x) = -φ x) :
    boxProbExpect D (-r) r W φ = 0 := by
  unfold boxProbExpect
  have hnum : boxIterIntegral D (-r) r (fun x ↦ φ x * Real.exp (-W x)) = 0 := by
    have hsym := boxIterIntegral_neg_symm D r (fun x ↦ φ x * Real.exp (-W x))
    have hneg_fn : (fun x : Fin D → ℝ ↦ φ (-x) * Real.exp (-W (-x))) =
        fun x ↦ -(φ x * Real.exp (-W x)) := by
      funext x; rw [hφ_odd x, hW_even x, neg_mul]
    rw [hneg_fn] at hsym
    have hneg_int : ∀ (d : ℕ) (g : (Fin d → ℝ) → ℝ),
        boxIterIntegral d (-r) r (fun x ↦ -g x) = -boxIterIntegral d (-r) r g := by
      intro d
      induction d with
      | zero => intro g; rfl
      | succ n ih =>
          intro g
          dsimp only [boxIterIntegral]
          simp_rw [ih]
          exact intervalIntegral.integral_neg
    rw [hneg_int] at hsym
    linarith
  rw [hnum, zero_div]

/-- **`CFQR2` (`boxProbExpect_oddLinear_le_of_almostEven`).**
    Even-symmetrized odd-pickup cancellation on `[-r, r]^D` (`0 < r`, `0 < κ`): if `W` is
    continuous and `κ`-strongly midpoint convex on `[-r, r]^D` with parity-asymmetry slope
    `|(W x - W (-x)) - (W y - W (-y))| ≤ 2 * ℓ_asym * ‖x - y‖_2`, then every odd
    `L_lip`-Lipschitz pickup `L_odd` satisfies
    `|boxProbExpect D (-r) r W L_odd| ≤ L_lip * ℓ_asym / κ`. -/
theorem boxProbExpect_oddLinear_le_of_almostEven {D : ℕ} {r κ L_lip ℓ_asym : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hL : 0 ≤ L_lip) (hℓ : 0 ≤ ℓ_asym)
    {W L_odd : (Fin D → ℝ) → ℝ} (hW_c : Continuous W) (hL_c : Continuous L_odd)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW_asym : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W x - W (-x)) - (W y - W (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hL_odd : ∀ x, L_odd (-x) = -L_odd x)
    (hL_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |L_odd x - L_odd y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D (-r) r W L_odd| ≤ L_lip * ℓ_asym / κ := by
  have hlt : -r < r := by linarith
  let W_fam : ℝ → (Fin D → ℝ) → ℝ :=
    fun τ x ↦ (1 - τ) * ((W x + W (-x)) / 2) + τ * W x
  have hW_neg_c : Continuous (fun x : Fin D → ℝ ↦ W (-x)) := hW_c.comp continuous_neg
  have hfam_c : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Continuous (W_fam τ) := fun τ _ ↦
    (continuous_const.mul ((hW_c.add hW_neg_c).div_const 2)).add (continuous_const.mul hW_c)
  have hneg_box : ∀ {x : Fin D → ℝ}, (∀ i, x i ∈ Set.Icc (-r) r) →
      ∀ i, (-x) i ∈ Set.Icc (-r) r := fun {x} hx i ↦ by
    change -x i ∈ Set.Icc (-r) r
    exact ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hfam_sc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_fam τ (fun i ↦ (x i + y i) / 2) ≤
        (W_fam τ x + W_fam τ y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro τ hτ x y hx hy
    have h1 := hW_sc x y hx hy
    have h2 := hW_sc (-x) (-y) (hneg_box hx) (hneg_box hy)
    have hmid_neg : (fun i : Fin D ↦ ((-x) i + (-y) i) / 2) =
        -(fun i : Fin D ↦ (x i + y i) / 2) := by
      funext i; change (-x i + -y i) / 2 = -((x i + y i) / 2); ring
    have hsq_neg : (∑ i : Fin D, ((-x) i - (-y) i) ^ 2) = ∑ i : Fin D, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by change (-x i - -y i) ^ 2 = _; ring
    rw [hmid_neg, hsq_neg] at h2
    have hα : 0 ≤ (1 + τ) / 2 := by linarith [hτ.1]
    have hβ : 0 ≤ (1 - τ) / 2 := by linarith [hτ.2]
    have hm1 := mul_le_mul_of_nonneg_left h1 hα
    have hm2 := mul_le_mul_of_nonneg_left h2 hβ
    dsimp only [W_fam]
    linarith
  have hfam_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y)| ≤
        ℓ_asym * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro s _ s' _ x y hx hy
    have hid : (W_fam s' x - W_fam s x) - (W_fam s' y - W_fam s y) =
        ((s' - s) / 2) * ((W x - W (-x)) - (W y - W (-y))) := by
      dsimp only [W_fam]; ring
    rw [hid, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hm := mul_le_mul_of_nonneg_left (hW_asym x y hx hy)
      (div_nonneg (abs_nonneg (s' - s)) zero_le_two)
    linarith [show (|s' - s| / 2) * (2 * ℓ_asym * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
      ℓ_asym * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) by ring]
  have hresp := boxProbExpect_mean_response_le_of_family hlt hκ hL hℓ
    hfam_c hL_c hfam_sc hL_lip hfam_cross
  have h0_even : ∀ x : Fin D → ℝ, W_fam 0 (-x) = W_fam 0 x := fun x ↦ by
    dsimp only [W_fam]; rw [neg_neg]; ring
  have h0_zero : boxProbExpect D (-r) r (W_fam 0) L_odd = 0 :=
    boxProbExpect_odd_eq_zero_of_even r h0_even hL_odd
  have h1_eq : W_fam 1 = W := by funext x; dsimp only [W_fam]; ring
  rw [h0_zero, h1_eq, sub_zero] at hresp
  exact hresp

/-- **`CFQR2` (`chartBox_shiftedPlaqDeficit_quadratic_response_le`).**
    Purely quadratic background-shift response of unitary plaquette deficits on `[-r, r]^D`:
    for any background `P_sm ∈ Matrix.unitaryGroup (Fin d) ℂ` and chart holonomy `Q` with odd
    linearization `A_lin` (`frobNorm (A_lin x - A_lin y) ≤ C_lin * ‖x - y‖_2`,
    `frobNorm ((Q x).1 - 1 - A_lin x) ≤ C_rem * r ^ 2`), the expectation shift between
    `deficit(P_sm * Q x)` under `W_1` and `deficit(Q x)` under `W_0` is bounded by
    `frobNorm (P_sm.1 - 1) ^ 2 + (1 / 2) * (C_lin * (ℓ_Δ + ℓ_asym) / κ + C_rem * r ^ 2) ^ 2
     + L_def * ℓ_Δ / κ` (zero uncontracted linear `O(frobNorm (P_sm.1 - 1))` term). -/
theorem chartBox_shiftedPlaqDeficit_quadratic_response_le
    {d D : ℕ} {r κ C_lin C_rem L_def ℓ_Δ ℓ_asym : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hClin : 0 ≤ C_lin) (_hCrem : 0 ≤ C_rem)
    (hLdef : 0 ≤ L_def) (hℓΔ : 0 ≤ ℓ_Δ) (hℓasym : 0 ≤ ℓ_asym)
    (P_sm : Matrix.unitaryGroup (Fin d) ℂ)
    (Q : (Fin D → ℝ) → Matrix.unitaryGroup (Fin d) ℂ)
    (A_lin : (Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    {W_1 W_0 : (Fin D → ℝ) → ℝ}
    (hW1_c : Continuous W_1) (hW0_c : Continuous W_0)
    (hQ_c : Continuous (fun x ↦ (Q x).1))
    (hA_c : Continuous A_lin)
    (hW1_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_1 (fun i ↦ (x i + y i) / 2) ≤
        (W_1 x + W_1 y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW0_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_0 (fun i ↦ (x i + y i) / 2) ≤
        (W_0 x + W_0 y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hW_diff : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_1 x - W_0 x) - (W_1 y - W_0 y)| ≤
        ℓ_Δ * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hW0_asym : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_0 x - W_0 (-x)) - (W_0 y - W_0 (-y))| ≤
        2 * ℓ_asym * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hA_odd : ∀ x, A_lin (-x) = -A_lin x)
    (hA_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      frobNorm (A_lin x - A_lin y) ≤ C_lin * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hQ_rem : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      frobNorm ((Q x).1 - 1 - A_lin x) ≤ C_rem * r ^ 2)
    (hQ_def_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |((d : ℝ) - (Matrix.trace (Q x).1).re) - ((d : ℝ) - (Matrix.trace (Q y).1).re)| ≤
        L_def * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D (-r) r W_1 (fun x ↦ (d : ℝ) - (Matrix.trace (P_sm * Q x).1).re) -
        boxProbExpect D (-r) r W_0 (fun x ↦ (d : ℝ) - (Matrix.trace (Q x).1).re)| ≤
      frobNorm (P_sm.1 - 1) ^ 2 +
        (1 / 2 : ℝ) * (C_lin * (ℓ_Δ + ℓ_asym) / κ + C_rem * r ^ 2) ^ 2 +
        L_def * ℓ_Δ / κ := by
  have hlt : -r < r := by linarith
  let dP : ℝ := (d : ℝ) - (Matrix.trace P_sm.1).re
  let fQ : (Fin D → ℝ) → ℝ := fun x ↦ (d : ℝ) - (Matrix.trace (Q x).1).re
  let L_odd : (Fin D → ℝ) → ℝ :=
    fun x ↦ (Matrix.trace ((P_sm.1 - 1)ᴴ * P_sm.1 * A_lin x)).re
  let R_rem : (Fin D → ℝ) → ℝ :=
    fun x ↦ (Matrix.trace ((P_sm.1 - 1)ᴴ * P_sm.1 * ((Q x).1 - 1 - A_lin x))).re
  have htr_c : ∀ {F : (Fin D → ℝ) → Matrix (Fin d) (Fin d) ℂ}, Continuous F →
      Continuous (fun x ↦ (Matrix.trace (F x)).re) := fun {F} hF ↦
    Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hF))
  have hfQ_c : Continuous fQ := continuous_const.sub (htr_c hQ_c)
  have hL_c : Continuous L_odd := htr_c (continuous_const.mul hA_c)
  have hR_c : Continuous R_rem :=
    htr_c (continuous_const.mul ((hQ_c.sub continuous_const).sub hA_c))
  have hdecomp : (fun x ↦ (d : ℝ) - (Matrix.trace (P_sm * Q x).1).re) =
      fun x ↦ dP + fQ x + L_odd x + R_rem x := by
    funext x
    rw [unitary_plaqDeficit_mul_eq P_sm (Q x)]
    have hsplit : (P_sm.1 - 1)ᴴ * P_sm.1 * ((Q x).1 - 1) =
        (P_sm.1 - 1)ᴴ * P_sm.1 * A_lin x +
          (P_sm.1 - 1)ᴴ * P_sm.1 * ((Q x).1 - 1 - A_lin x) := by
      rw [← Matrix.mul_add]; congr 1; abel
    dsimp only [dP, fQ, L_odd, R_rem]
    rw [hsplit, Matrix.trace_add, Complex.add_re]
    ring
  have hconst_c : Continuous (fun _ : Fin D → ℝ ↦ dP) := continuous_const
  have hexp_sum : boxProbExpect D (-r) r W_1
        (fun x ↦ dP + fQ x + L_odd x + R_rem x) =
      dP + boxProbExpect D (-r) r W_1 fQ + boxProbExpect D (-r) r W_1 L_odd +
        boxProbExpect D (-r) r W_1 R_rem := by
    have h1 := boxProbExpect_add (a := -r) (b := r)
      (φ := fun x ↦ dP + fQ x + L_odd x) (ψ := R_rem)
      hW1_c ((hconst_c.add hfQ_c).add hL_c) hR_c
    have h2 := boxProbExpect_add (a := -r) (b := r)
      (φ := fun x ↦ dP + fQ x) (ψ := L_odd)
      hW1_c (hconst_c.add hfQ_c) hL_c
    have h3 := boxProbExpect_add (a := -r) (b := r)
      (φ := fun _ ↦ dP) (ψ := fQ) hW1_c hconst_c hfQ_c
    have h4 := boxProbExpect_const hlt hW1_c dP
    rw [h1, h2, h3, h4]
  rw [hdecomp, hexp_sum]
  -- Interpolating path `(1 - τ) W_0 + τ W_1`
  let W_seg : ℝ → (Fin D → ℝ) → ℝ := fun τ x ↦ (1 - τ) * W_0 x + τ * W_1 x
  have hseg_c : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Continuous (W_seg τ) := fun τ _ ↦
    (continuous_const.mul hW0_c).add (continuous_const.mul hW1_c)
  have hseg_sc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W_seg τ (fun i ↦ (x i + y i) / 2) ≤
        (W_seg τ x + W_seg τ y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro τ hτ x y hx hy
    have hm0 := mul_le_mul_of_nonneg_left (hW0_sc x y hx hy) (sub_nonneg.mpr hτ.2)
    have hm1 := mul_le_mul_of_nonneg_left (hW1_sc x y hx hy) hτ.1
    dsimp only [W_seg]
    linarith
  have hseg_cross : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |(W_seg s' x - W_seg s x) - (W_seg s' y - W_seg s y)| ≤
        ℓ_Δ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro s _ s' _ x y hx hy
    have hid : (W_seg s' x - W_seg s x) - (W_seg s' y - W_seg s y) =
        (s' - s) * ((W_1 x - W_0 x) - (W_1 y - W_0 y)) := by
      dsimp only [W_seg]; ring
    rw [hid, abs_mul]
    have hm := mul_le_mul_of_nonneg_left (hW_diff x y hx hy) (abs_nonneg (s' - s))
    linarith [show |s' - s| * (ℓ_Δ * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
      ℓ_Δ * |s' - s| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) by ring]
  have hseg0 : W_seg 0 = W_0 := by funext x; dsimp only [W_seg]; ring
  have hseg1 : W_seg 1 = W_1 := by funext x; dsimp only [W_seg]; ring
  -- 1. `fQ` density-shift bound
  have hfQ_shift : |boxProbExpect D (-r) r W_1 fQ - boxProbExpect D (-r) r W_0 fQ| ≤
      L_def * ℓ_Δ / κ := by
    have h := boxProbExpect_mean_response_le_of_family hlt hκ hLdef hℓΔ
      hseg_c hfQ_c hseg_sc hQ_def_lip hseg_cross
    rwa [hseg1, hseg0] at h
  -- 2. `L_odd` Lipschitz & odd properties + shift + parity bound
  let nP := frobNorm (P_sm.1 - 1)
  have hnP_nn : 0 ≤ nP := frobNorm_nonneg _
  have hdP_eq : dP = (1 / 2 : ℝ) * nP ^ 2 :=
    unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq P_sm
  have htr_cs : ∀ B : Matrix (Fin d) (Fin d) ℂ,
      |(Matrix.trace ((P_sm.1 - 1)ᴴ * P_sm.1 * B)).re| ≤ nP * frobNorm B := fun B ↦ by
    have heq : (Matrix.trace ((P_sm.1 - 1)ᴴ * P_sm.1 * B)).re =
        frobInner (P_sm.1ᴴ * (P_sm.1 - 1)) B := by
      unfold frobInner
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [heq]
    have hcs := abs_frobInner_le_mul_cfqr (P_sm.1ᴴ * (P_sm.1 - 1)) B
    rwa [frobNorm_unitary_conjTranspose_mul_cfqr P_sm (P_sm.1 - 1)] at hcs
  have hL_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      |L_odd x - L_odd y| ≤ (nP * C_lin) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have hsub : L_odd x - L_odd y =
        (Matrix.trace ((P_sm.1 - 1)ᴴ * P_sm.1 * (A_lin x - A_lin y))).re := by
      dsimp only [L_odd]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    refine (htr_cs (A_lin x - A_lin y)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA_lip x y hx hy) hnP_nn
  have hL_odd_prop : ∀ x, L_odd (-x) = -L_odd x := fun x ↦ by
    dsimp only [L_odd]
    rw [hA_odd x, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  have hL_shift : |boxProbExpect D (-r) r W_1 L_odd - boxProbExpect D (-r) r W_0 L_odd| ≤
      (nP * C_lin) * ℓ_Δ / κ := by
    have h := boxProbExpect_mean_response_le_of_family hlt hκ (mul_nonneg hnP_nn hClin) hℓΔ
      hseg_c hL_c hseg_sc hL_lip hseg_cross
    rwa [hseg1, hseg0] at h
  have hL_0 : |boxProbExpect D (-r) r W_0 L_odd| ≤ (nP * C_lin) * ℓ_asym / κ :=
    boxProbExpect_oddLinear_le_of_almostEven hr hκ (mul_nonneg hnP_nn hClin) hℓasym
      hW0_c hL_c hW0_sc hW0_asym hL_odd_prop hL_lip
  -- 3. `R_rem` uniform bound on `[-r, r]^D`
  have hR_bd : |boxProbExpect D (-r) r W_1 R_rem| ≤ nP * (C_rem * r ^ 2) := by
    have hpt : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |R_rem x| ≤ nP * (C_rem * r ^ 2) := fun x hx ↦
      (htr_cs ((Q x).1 - 1 - A_lin x)).trans
        (mul_le_mul_of_nonneg_left (hQ_rem x hx) hnP_nn)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hlo := boxProbExpect_mono hlt hW1_c
        (continuous_const : Continuous (fun _ : Fin D → ℝ ↦ -(nP * (C_rem * r ^ 2)))) hR_c
        (fun x hx ↦ (abs_le.mp (hpt x hx)).1)
      rwa [boxProbExpect_const hlt hW1_c] at hlo
    · have hhi := boxProbExpect_mono hlt hW1_c hR_c
        (continuous_const : Continuous (fun _ : Fin D → ℝ ↦ nP * (C_rem * r ^ 2)))
        (fun x hx ↦ (abs_le.mp (hpt x hx)).2)
      rwa [boxProbExpect_const hlt hW1_c] at hhi
  -- 4. Combine via triangle inequality and `a * b ≤ (1 / 2) a^2 + (1 / 2) b^2`
  let B_err := C_lin * (ℓ_Δ + ℓ_asym) / κ + C_rem * r ^ 2
  have htri : |(dP + boxProbExpect D (-r) r W_1 fQ + boxProbExpect D (-r) r W_1 L_odd +
        boxProbExpect D (-r) r W_1 R_rem) - boxProbExpect D (-r) r W_0 fQ| ≤
      |dP| + |boxProbExpect D (-r) r W_1 fQ - boxProbExpect D (-r) r W_0 fQ| +
        (|boxProbExpect D (-r) r W_1 L_odd - boxProbExpect D (-r) r W_0 L_odd| +
          |boxProbExpect D (-r) r W_0 L_odd|) +
        |boxProbExpect D (-r) r W_1 R_rem| := by
    have hid : (dP + boxProbExpect D (-r) r W_1 fQ + boxProbExpect D (-r) r W_1 L_odd +
          boxProbExpect D (-r) r W_1 R_rem) - boxProbExpect D (-r) r W_0 fQ =
        dP + (boxProbExpect D (-r) r W_1 fQ - boxProbExpect D (-r) r W_0 fQ) +
          ((boxProbExpect D (-r) r W_1 L_odd - boxProbExpect D (-r) r W_0 L_odd) +
            boxProbExpect D (-r) r W_0 L_odd) +
          boxProbExpect D (-r) r W_1 R_rem := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) le_rfl)
  have hdP_abs : |dP| = (1 / 2 : ℝ) * nP ^ 2 := by
    rw [hdP_eq, abs_of_nonneg (by positivity)]
  have hprod_eq : (nP * C_lin) * ℓ_Δ / κ + (nP * C_lin) * ℓ_asym / κ +
      nP * (C_rem * r ^ 2) = nP * B_err := by
    dsimp only [B_err]; ring
  have hamgm : nP * B_err ≤ (1 / 2 : ℝ) * nP ^ 2 + (1 / 2 : ℝ) * B_err ^ 2 := by
    nlinarith [sq_nonneg (nP - B_err)]
  linarith

/-!
## Section 3 (CFQR3): Continuous [0, 1] Exterior Plaquette Bump and Multi-Rung Pyramid
   Exponential-Moment Weld
-/

/-- **`CFQR3` (`plaqReadsOutsideBall`).**
    Decidable predicate stating that all four boundary links of plaquette `p` on `cube4 M`
    lie strictly outside `ballLinkPred M R z₀`. -/
def plaqReadsOutsideBall (M R : ℕ) (z₀ : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Prop :=
  ¬ ballLinkPred M R z₀ (p.1, p.2.1.1) ∧
  ¬ ballLinkPred M R z₀ (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
  ¬ ballLinkPred M R z₀ (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧
  ¬ ballLinkPred M R z₀ (p.1, p.2.1.2)

instance instDecidablePlaqReadsOutsideBall (M R : ℕ) (z₀ : Site4D (cube4 M)) :
    DecidablePred (plaqReadsOutsideBall M R z₀) :=
  fun p ↦ inferInstanceAs (Decidable
    (¬ ballLinkPred M R z₀ (p.1, p.2.1.1) ∧
     ¬ ballLinkPred M R z₀ (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
     ¬ ballLinkPred M R z₀ (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧
     ¬ ballLinkPred M R z₀ (p.1, p.2.1.2)))

/-- **`CFQR3` (`exteriorPlaqDeficitSum4D`).**
    Nonnegative soft penalty summing `max 0 ((deficit(U, p) - ε₀ / 2) / (ε₀ / 2))` over all
    plaquettes `p` outside `ballLinkPred M R z₀`. -/
def exteriorPlaqDeficitSum4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (M R : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) (ε₀ : ℝ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (plaqReadsOutsideBall M R z₀),
    max (0 : ℝ) ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) - ε₀ / 2) / (ε₀ / 2))

/-- **`CFQR3` (`continuousExteriorPlaqBump4D`).**
    Continuous `[0, 1]` exterior cutoff `max 0 (1 - exteriorPlaqDeficitSum4D ...)` reading
    only links outside `ballLinkPred M R z₀`, equal to `1` on `ε₀ / 2`-clean exteriors and
    supported inside `ε₀`-clean exteriors. -/
def continuousExteriorPlaqBump4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (M R : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) (ε₀ : ℝ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  max (0 : ℝ) (1 - exteriorPlaqDeficitSum4D rep M R z₀ ε₀ U)

/-- **`CFQR3` (`continuousExteriorPlaqBump4D_laws`).**
    Continuity, `[0, 1]` range, ball-exterior link locality, `ε₀ / 2`-clean value `= 1`,
    and `ε₀`-clean support of `continuousExteriorPlaqBump4D`. -/
theorem continuousExteriorPlaqBump4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (rep : ContUnitaryRep G d) (M R : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let χ := continuousExteriorPlaqBump4D rep M R z₀ ε₀
    Continuous χ ∧
    (∀ U, 0 ≤ χ U ∧ χ U ≤ 1) ∧
    (∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z₀ e → U₁ e = U₂ e) → χ U₁ = χ U₂) ∧
    (∀ U : Link4D (cube4 M) → G,
      (∀ p : Plaquette4D (cube4 M), plaqReadsOutsideBall M R z₀ p →
        (d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p) ≤ ε₀ / 2) →
      χ U = 1) ∧
    (∀ U : Link4D (cube4 M) → G, 0 < χ U →
      ∀ p : Plaquette4D (cube4 M), plaqReadsOutsideBall M R z₀ p →
        (d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p) < ε₀) := by
  intro χ
  have hchar_c : Continuous (charPlaq G rep) := by
    unfold charPlaq
    exact Complex.continuous_re.comp rep.continuous_char
  have hhol_c : ∀ p : Plaquette4D (cube4 M),
      Continuous (fun U : Link4D (cube4 M) → G ↦ plaquetteHolonomy4D U p) := fun p ↦ by
    unfold plaquetteHolonomy4D
    exact (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  have hsum_c : Continuous (exteriorPlaqDeficitSum4D rep M R z₀ ε₀) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.max
        (((continuous_const.sub (hchar_c.comp (hhol_c p))).sub continuous_const).div_const _)
  refine ⟨continuous_const.max (continuous_const.sub hsum_c), fun U ↦ ?_,
    fun U₁ U₂ hext ↦ ?_, fun U hclean ↦ ?_, fun U hpos p hp ↦ ?_⟩
  · have hsum_nn : 0 ≤ exteriorPlaqDeficitSum4D rep M R z₀ ε₀ U :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · dsimp only [χ, continuousExteriorPlaqBump4D, exteriorPlaqDeficitSum4D]
    congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
    have hhol_eq : plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hext _ h1, hext _ h2, hext _ h3, hext _ h4]
    rw [hhol_eq]
  · dsimp only [χ, continuousExteriorPlaqBump4D, exteriorPlaqDeficitSum4D]
    have h0 : (∑ p ∈ Finset.univ.filter (plaqReadsOutsideBall M R z₀),
        max (0 : ℝ) ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) - ε₀ / 2) /
          (ε₀ / 2))) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hle := hclean p (Finset.mem_filter.mp hp).2
        have hdiv_np : ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) - ε₀ / 2) /
            (ε₀ / 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        exact max_eq_left hdiv_np
    rw [h0, sub_zero, max_eq_right zero_le_one]
  · dsimp only [χ, continuousExteriorPlaqBump4D] at hpos
    have hsum_lt1 : exteriorPlaqDeficitSum4D rep M R z₀ ε₀ U < 1 := by
      by_contra hge
      have hmax0 : max (0 : ℝ) (1 - exteriorPlaqDeficitSum4D rep M R z₀ ε₀ U) = 0 :=
        max_eq_left (by linarith)
      linarith
    have hp_mem : p ∈ Finset.univ.filter (plaqReadsOutsideBall M R z₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    have hterm_le : max (0 : ℝ)
          ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) - ε₀ / 2) / (ε₀ / 2)) ≤
        exteriorPlaqDeficitSum4D rep M R z₀ ε₀ U :=
      Finset.single_le_sum
        (f := fun q ↦ max (0 : ℝ)
          ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U q)) - ε₀ / 2) / (ε₀ / 2)))
        (fun _ _ ↦ le_max_left _ _) hp_mem
    have hdiv_lt1 : ((((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) - ε₀ / 2) /
        (ε₀ / 2)) < 1 :=
      (le_max_right _ _).trans_lt (hterm_le.trans_lt hsum_lt1)
    have hhalf_pos : (0 : ℝ) < ε₀ / 2 := by linarith
    rw [div_lt_iff₀ hhalf_pos] at hdiv_lt1
    linarith

private lemma towerToTrajHomeomorph_fst_eq_bot_cfqr
    (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) :
    ∀ (s : ℕ) (tr : ScaleTower4D G Nc s),
      (towerToTrajHomeomorph G Nc s tr).1 = towerBotConfig s tr
  | 0, _ => rfl
  | s + 1, p => towerToTrajHomeomorph_fst_eq_bot_cfqr G Nc s p.1

/-- **`CFQR3` (`pyramidRungTelescope_annulusCondCentred_uvWindow_mgf`).**
    Welds `CTSP4`'s zero-Holder nested-link-set exponential-moment telescope across `J`
    pyramid rungs directly into `BCT5` (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid`),
    discharging both the uniform `Real.exp 1 * (2 * Real.exp S_tot + 1)` annulus MGF bound
    on `softGoodExteriorEvent` and the `(R : ℝ) * (a * B + 1) * ymExpect4D (1 - χ)`
    complement tail bound. -/
theorem pyramidRungTelescope_annulusCondCentred_uvWindow_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R' M' R J : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B S_tot : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (d : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (s_step : ℕ → ℝ)
    (hd_cont : ∀ j < J, Continuous (d j))
    (hd_off : ∀ j < J, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
      d j (V, ω₁) = d j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q J q → ω₁ q = ω₂ q) →
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁)))) =
      χ (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂)))))
    (htel_eq : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      pyrCondExpect G s aSeq β₀ M (r + 1) R' 0 (fun U ↦ ψ 0 (castCfg h U)) p.1 p.2 -
        fieldMean s β₀ (cube4 M') ψ =
      ∑ j ∈ Finset.range J, d j p)
    (hstep_pos : ∀ j < J, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (a * d j (V, ω'))) V ω ≤ Real.exp (s_step j))
    (hstep_neg : ∀ j < J, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (-a * d j (V, ω'))) V ω ≤ Real.exp (s_step j))
    (hS_sum : (∑ j ∈ Finset.range J, s_step j) ≤ S_tot) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * Real.exp S_tot + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  let G_ext : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
    fun p ↦ χ (castCfg h (towerTopConfig (r + 1)
      ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm p)))
  have hcast_c : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have htop_c : Continuous (towerTopConfig (G := G) (Nc := cube4 M) (r + 1)) :=
    continuous_snd
  have hG_cont : Continuous G_ext :=
    hχ.comp (hcast_c.comp (htop_c.comp
      (towerToTrajHomeomorph G (cube4 M) (r + 1)).symm.continuous))
  have hG_nn : ∀ p, 0 ≤ G_ext p := fun p ↦ hχ0 _
  have hG_le1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) ≤ 1 := by
    have hrew_G : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
        fun tr ↦ Set.univ.indicator (χ ∘ castCfg h) (towerTopConfig (r + 1) tr) := by
      funext tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr, Set.indicator_univ]
      rfl
    rw [hrew_G, iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M)
      (r + 1) MeasurableSet.univ (hχ.comp hcast_c)]
    unfold ymExpect4D wilsonPartition4D
    have hW_c : Continuous (wilsonBoltzmann4D s β₀ (N := scaleBox4D (r + 1) (cube4 M))) :=
      continuous_wilsonBoltzmann4D G hs β₀
    have hW_nn : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        0 ≤ wilsonBoltzmann4D s β₀ U := fun _ ↦ (Real.exp_pos _).le
    have hF_c : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        Set.univ.indicator (χ ∘ castCfg h) U) := by
      simpa only [Set.indicator_univ] using hχ.comp hcast_c
    refine div_le_one_of_le₀
      (integral_mono
        ((hW_c.mul hF_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun U ↦ by
          rw [Set.indicator_univ, Function.comp_apply]
          exact (mul_le_mul_of_nonneg_left (hχ1 _) (hW_nn U)).trans_eq (mul_one _)))
      (integral_nonneg hW_nn)
  have hpyr_sign : ∀ sgn : ℝ,
      (∀ j < J, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G),
        trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
          (fun ω' ↦ Real.exp (sgn * d j (V, ω'))) V ω ≤ Real.exp (s_step j)) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_tot := by
    intro sgn hstep_sgn
    have htel := iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le
      G hs aSeq β₀ (cube4 M) (r + 1) Q hQ J sgn d s_step
      hd_cont hd_off hstep_sgn hG_cont hG_nn hχ_off_top
    have hfn_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          χ (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
              (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
                fieldMean s β₀ (cube4 M') ψ))) =
        fun tr ↦
          let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
          G_ext p * Real.exp (sgn * ∑ j ∈ Finset.range J, d j p) := by
      funext tr
      have hbot : (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).1 =
          towerBotConfig (r + 1) tr :=
        towerToTrajHomeomorph_fst_eq_bot_cfqr G (cube4 M) (r + 1) tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr,
        ← hbot, htel_eq (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
    rw [hfn_eq]
    calc iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1) _
        ≤ Real.exp (∑ j ∈ Finset.range J, s_step j) *
            iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
              (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) := htel
      _ ≤ Real.exp (∑ j ∈ Finset.range J, s_step j) * 1 :=
          mul_le_mul_of_nonneg_left hG_le1 (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range J, s_step j) := mul_one _
      _ ≤ Real.exp S_tot := Real.exp_le_exp.mpr hS_sum
  exact ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid G hs aSeq β₀ h hR hρ hψ ha hB
    hχ hχ0 hχ1 hχ_ext (hpyr_sign a hstep_pos) (hpyr_sign (-a) hstep_neg)

/-- **`CFQR3` (`quarticScale_mul_sixteenthPow_bounded_vs_fourthPow_unbounded`).**
    Quantitative contrast between `(1 / 16)^(r + 1)` quadratic coarse-field contraction and
    `(1 / 4)^(r + 1)` linear foil scaling at `R^4` weight:
    (1) for every `R ≤ 2 ^ (r + 1) * (R' + 1)`, `(R : ℝ)^4 * (1 / 16)^(r + 1) ≤ (R' + 1)^4`
        uniformly in `r`;
    (2) for `1 ≤ R'` and `R(r) = 2 ^ (r + 1) * (R' + 1) - 1`,
        `(4 : ℝ) ^ (r + 1) ≤ (R(r) : ℝ)^4 * (1 / 4)^(r + 1)`, which diverges as `r → ∞`. -/
theorem quarticScale_mul_sixteenthPow_bounded_vs_fourthPow_unbounded
    {R' : ℕ} (hR' : 1 ≤ R') :
    (∀ {r R : ℕ}, R ≤ 2 ^ (r + 1) * (R' + 1) →
      (R : ℝ) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) ≤ ((R' : ℝ) + 1) ^ 4) ∧
    (∀ r : ℕ,
      (4 : ℝ) ^ (r + 1) ≤
        ((2 ^ (r + 1) * (R' + 1) - 1 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ (r + 1)) := by
  refine ⟨fun {r R} hle ↦ ?_, fun r ↦ ?_⟩
  · have hle_r : (R : ℝ) ≤ (2 : ℝ) ^ (r + 1) * ((R' : ℝ) + 1) := by exact_mod_cast hle
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hle_r 4
    have h16 : ((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) = 1 := by
      rw [← pow_mul, mul_comm (r + 1) 4, pow_mul, ← mul_pow]
      norm_num
    calc (R : ℝ) ^ 4 * (1 / 16 : ℝ) ^ (r + 1)
        ≤ ((2 : ℝ) ^ (r + 1) * ((R' : ℝ) + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 16 : ℝ) ^ (r + 1)) * ((R' : ℝ) + 1) ^ 4 := by
          rw [mul_pow]; ring
      _ = ((R' : ℝ) + 1) ^ 4 := by rw [h16, one_mul]
  · have h2pos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by decide)
    have hge : 2 ^ (r + 1) ≤ 2 ^ (r + 1) * (R' + 1) - 1 := by
      have hm : 2 ^ (r + 1) * 2 ≤ 2 ^ (r + 1) * (R' + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hge_r : (2 : ℝ) ^ (r + 1) ≤ ((2 ^ (r + 1) * (R' + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hge
    have hpow := pow_le_pow_left₀ (by positivity) hge_r 4
    have h4 : ((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 4 : ℝ) ^ (r + 1) = (4 : ℝ) ^ (r + 1) := by
      rw [← pow_mul, mul_comm (r + 1) 4, pow_mul, ← mul_pow]
      norm_num
    calc (4 : ℝ) ^ (r + 1)
        = ((2 : ℝ) ^ (r + 1)) ^ 4 * (1 / 4 : ℝ) ^ (r + 1) := h4.symm
      _ ≤ ((2 ^ (r + 1) * (R' + 1) - 1 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)

end

end Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
