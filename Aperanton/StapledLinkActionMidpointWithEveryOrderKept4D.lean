/-
  Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D
  The midpoint inequality of the stapled link action on an active coarse link with the strict
  term kept at every one of the 24 transport orders. The lemma on file keeps the strict term
  `−(1/2) |wire_η|²` at the order `σ = 1` alone (the constant `a / 384`); here the other 23
  orders give `(1 − ε)` of it, and what they cost is `(1 / ε)` times the squares of the
  intra-block links of the two cells: the constant is `(a / 384) (24 − 23 ε)`, which is
  `(a / 16) (1 − (23 / 24) ε)`.
-/
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Batteries.Tactic.OpenPrivate

/-!
# The midpoint inequality of the stapled link action with every order kept

## What it binds

The stapled link action `stapledLinkAct` of a coarse link (the sum over the 8 wires `η` and
the 24 orders `σ` of the real trace of the stapled path against the coarse link, with the
factor `a / 192`), on the regional chart of
`Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D`: the background `V_bg`
with unit tree links, the three fine fields `V_bg exp (Mf ± Hf)`, `V_bg exp Mf`, the wire curl
`wire1Curl_lbrc` of the difference field `Hf`, the two-cell norm `twoCellLinkRms_lbrc`. The
private names of that module are opened here.

## What the module proves

* `SLK0` (`intraBlockLinkSq`, `intraBlockLinkSq_nonneg`, `frobNorm_intraLink_sq_le`,
  `frobNorm_intraLink_le_sqrt`). THE SQUARES OF THE INTRA-BLOCK LINKS OF A CELL: the sum over
  the 16 sites `ξ` of a block and the directions `μ` with `ξ μ = false` of
  `frobNorm (Hf (blockSite4D x ξ, μ)) ^ 2`; every such link is at most its root.
* `SLK1` (`frobNorm_add_sq_ge`). For `0 < ε ≤ 1`:
  `(1 − ε) |A|² − (1 / ε) |B|² ≤ |A + B|²` in the Frobenius norm.
* `SLK2` (`frobNorm_conj_pair`). The Frobenius norm of a two-link wire does not change when
  the transports of both links are multiplied on the left by one unitary matrix.
* `SLK3` (`normMidTuple_K_le`). The linear part of a midpoint tuple is at most its bound.
* `SLK4` (`stapledLinkAct_active_midpoint_allOrders`). THE MIDPOINT INEQUALITY WITH EVERY
  ORDER KEPT: under the hypotheses of the lemma on file and for `0 < ε ≤ 1`, minus the action
  at the middle field is at most the mean of minus the actions at the two outer fields, minus
  `(a / 384) (24 − 23 ε) Σ_η |wire_η|²`, plus `(a / 384) (1 / ε) 5888` times the squares of the
  intra-block links of the two cells of the coarse link, plus the remainder of the lemma on
  file.

## How it meets the other roots

The lemma on file (`stapledLinkAct_active_midpoint_lbrc`, used by
`regStapledChartNegLogDensity_collar_midpoint_strong_convex`) is the case in which 23 of the
24 orders are bounded by `0`. At an order `σ ≠ 1` the linear part of the stapled path is
`K_F + wire + K_R`, the two transports' parts being sums of at most four intra-block links
each; its strict term is on file in the proof and was dropped. With
`|K_F + w + K_R|² ≥ (1 − ε) |w|² − (1 / ε) |K_F + K_R|²` it is kept. The squares of the
intra-block links of a cell are at most `224` times the plaquette curls of the block
(`intraNonTree_sum_sq_le_covPlaq_lbrc`, on file, for a field that vanishes on the tree), so
the cost is a multiple of `a / ε` of the curls, which Wilson's action dominates at
`a = a_ker β`. Root 999 reads the lower side of part (d1) of the rung tool on a mode from the
modulus of the fibre along the mode; the kernel's share of that modulus is its sharpness `a`,
which is the constant `a / 16` of this statement at `ε → 0` and one 24th of it in the lemma
on file. The count read from root 961 stays seven.

## Its strength

One inequality, at one coarse link, with the constants of the lemma on file in its remainder.
The module does not sum it over the coarse links and does not state the midpoint inequality
of the chart density with it.

## The domain of the theorems

Every closed subgroup `H` of the unitary group, every box, every region `Λ`, every coarse
link, every `0 ≤ a`, every `0 < ε ≤ 1`, the fields and the radii of the lemma on file.
-/

set_option autoImplicit false

namespace Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D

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

open private NormMidTuple_lbrc condStepSite_blockSite4D_false_lbrc
  frobNorm_unitary_conj_lbrc frobNorm_unitary_inv_sub_one_lbrc
  fwdTransPath_one_of_tree_one_lbrc ite_false_lbrc ite_true_lbrc
  link_normMidTuple_fwd_inv_lbrc mem_blockLinkFinset_lbrc normMidTuple_mul_lbrc
  normMidTuple_one_lbrc normMidTuple_weaken_lbrc re_trace_inv_mul_eq_mul_inv_lbrc
  re_trace_of_normMidTuple_mul_near_one_lbrc shiftSite4D_blockSite4D_false_lbrc
  stapledPathHolonomy_congr_twoCells_lbrc twoCellLinkRms_lbrc wire1Curl_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-! ## Section 0 (`SLK0`). The squares of the intra-block links of a cell -/

/-- **`SLK0` (`intraBlockLinkSq`).** THE SQUARES OF THE INTRA-BLOCK LINKS OF A CELL: the sum
    over the sites `ξ` of the block of the coarse site `x` and the directions `μ` with
    `ξ μ = false` (the links that stay inside the block) of the squared Frobenius norm of the
    field on the link. -/
def intraBlockLinkSq {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc) : ℝ :=
  ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
    if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0

/-- **`SLK0` (`intraBlockLinkSq_nonneg`).** The squares of the intra-block links are not
    negative. -/
theorem intraBlockLinkSq_nonneg {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc) :
    0 ≤ intraBlockLinkSq Hf x :=
  Finset.sum_nonneg fun ξ _ ↦ Finset.sum_nonneg fun μ _ ↦ by
    split_ifs
    exacts [sq_nonneg _, le_rfl]

/-- **`SLK0` (`frobNorm_intraLink_sq_le`).** The squared norm of the field on one intra-block
    link is at most the squares of the intra-block links of its cell. -/
theorem frobNorm_intraLink_sq_le {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc)
    (ξ : Fin 4 → Bool) (ν : Fin 4) (hξ : ξ ν = false) :
    frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, ν)) ^ 2 ≤ intraBlockLinkSq Hf x := by
  have h1 : (if ξ ν = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, ν)) ^ 2 else 0) ≤
      ∑ μ : Fin 4,
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0 :=
    Finset.single_le_sum
      (f := fun μ : Fin 4 ↦
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0)
      (fun μ _ ↦ by
        split_ifs
        exacts [sq_nonneg _, le_rfl]) (Finset.mem_univ ν)
  have h2 : (∑ μ : Fin 4,
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
      intraBlockLinkSq Hf x :=
    Finset.single_le_sum
      (f := fun ξ' : Fin 4 → Bool ↦ ∑ μ : Fin 4,
        if ξ' μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ', μ)) ^ 2 else 0)
      (fun ξ' _ ↦ Finset.sum_nonneg fun μ _ ↦ by
        split_ifs
        exacts [sq_nonneg _, le_rfl]) (Finset.mem_univ ξ)
  rw [ite_true_lbrc _ hξ] at h1
  exact h1.trans h2

/-- **`SLK0` (`frobNorm_intraLink_le_sqrt`).** The norm of the field on one intra-block link
    is at most the root of the squares of the intra-block links of its cell. -/
theorem frobNorm_intraLink_le_sqrt {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (x : Site4D Nc)
    (ξ : Fin 4 → Bool) (ν : Fin 4) (hξ : ξ ν = false) :
    frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, ν)) ≤ Real.sqrt (intraBlockLinkSq Hf x) :=
  Real.le_sqrt_of_sq_le (frobNorm_intraLink_sq_le Hf x ξ ν hξ)

/-! ## Section 1 (`SLK1`, `SLK2`, `SLK3`). Three facts of the Frobenius norm -/

/-- **`SLK1` (`frobNorm_add_sq_ge`).** For `0 < ε ≤ 1`:
    `(1 − ε) |A|² − (1 / ε) |B|² ≤ |A + B|²`. -/
theorem frobNorm_add_sq_ge {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (1 - ε) * frobNorm A ^ 2 - (1 / ε) * frobNorm B ^ 2 ≤ frobNorm (A + B) ^ 2 := by
  have hu : frobNorm A ≤ frobNorm (A + B) + frobNorm B := by
    have h := frobNorm_sub_le (A + B) B
    rwa [add_sub_cancel_right] at h
  have hA := frobNorm_nonneg A
  have hB := frobNorm_nonneg B
  have hS := frobNorm_nonneg (A + B)
  have hsq : frobNorm A ^ 2 ≤ (frobNorm (A + B) + frobNorm B) ^ 2 :=
    pow_le_pow_left₀ hA hu 2
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hε.le (sub_nonneg.mpr hε1))
  have hkey : ε * ((1 - ε) * frobNorm A ^ 2) ≤ ε * frobNorm (A + B) ^ 2 + frobNorm B ^ 2 := by
    nlinarith only [hmul, sq_nonneg (ε * frobNorm (A + B) - (1 - ε) * frobNorm B),
      mul_nonneg hε.le (sq_nonneg (frobNorm B))]
  have hdiv : (1 - ε) * frobNorm A ^ 2 - frobNorm (A + B) ^ 2 ≤ frobNorm B ^ 2 / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hkey]
  have heq : (1 / ε) * frobNorm B ^ 2 = frobNorm B ^ 2 / ε := by ring
  rw [heq]
  linarith only [hdiv]

/-- **`SLK2` (`frobNorm_conj_pair`).** The Frobenius norm of a two-link wire does not change
    when the transports of both links are multiplied on the left by one unitary matrix. -/
theorem frobNorm_conj_pair {d : ℕ} (Q A V : unitaryGroup (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm ((Q * A).1 * X * (((Q * A)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((Q * A) * V).1 * Y * ((((Q * A) * V)⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      frobNorm (A.1 * X * ((A⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (A * V).1 * Y * (((A * V)⁻¹ : unitaryGroup (Fin d) ℂ).1)) := by
  have e1 : ((Q * A)⁻¹ : unitaryGroup (Fin d) ℂ) = A⁻¹ * Q⁻¹ := _root_.mul_inv_rev Q A
  have e2 : (((Q * A) * V)⁻¹ : unitaryGroup (Fin d) ℂ) = (A * V)⁻¹ * Q⁻¹ := by
    rw [mul_assoc, _root_.mul_inv_rev]
  have h : (Q * A).1 * X * (((Q * A)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((Q * A) * V).1 * Y * ((((Q * A) * V)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
      Q.1 * (A.1 * X * ((A⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (A * V).1 * Y * (((A * V)⁻¹ : unitaryGroup (Fin d) ℂ).1)) *
        ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
    rw [e1, e2, mul_assoc Q A V]
    change Q.1 * A.1 * X * (((A⁻¹ : unitaryGroup (Fin d) ℂ).1) *
          ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
        Q.1 * (A * V).1 * Y * ((((A * V)⁻¹ : unitaryGroup (Fin d) ℂ).1) *
          ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1)) = _
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [h, frobNorm_unitary_conj_lbrc]

/-- **`SLK3` (`normMidTuple_K_le`).** The linear part of a midpoint tuple is at most the
    bound of the tuple. -/
theorem normMidTuple_K_le {d : ℕ} {r c0 c1 c2 cz B : ℝ}
    {Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ}
    (h : NormMidTuple_lbrc r c0 c1 c2 cz B Ep Em E0 K) : frobNorm K ≤ B := by
  unfold NormMidTuple_lbrc at h
  exact h.2.1

/-! ## Section 2 (`SLK4`). The midpoint inequality with every order kept -/

set_option maxHeartbeats 800000 in
-- The proof on file with every order kept exceeds the default 200,000 heartbeats in the library
-- build: the branch of a general order runs once more through the tuple calculus.
/-- **`SLK4` (`stapledLinkAct_active_midpoint_allOrders`).** THE MIDPOINT INEQUALITY OF THE
    STAPLED LINK ACTION WITH EVERY ORDER KEPT: under the hypotheses of the lemma on file
    (`stapledLinkAct_active_midpoint_lbrc`) and for `0 < ε ≤ 1`, minus the action of a coarse
    link at the middle field is at most the mean of minus its actions at the two outer fields,
    minus `(a / 384) (24 − 23 ε) Σ_η |wire_η|²`, plus `(a / 384) (1 / ε) 5888` times the squares
    of the intra-block links of the two cells of the coarse link, plus the remainder of the
    lemma on file. -/
theorem stapledLinkAct_active_midpoint_allOrders {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H) (VH : Link4D Nc → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {a r_sf_m r_align : ℝ} (ha_nn : 0 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m) (hralign : 0 ≤ r_align)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (halign_active : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ℓ : Link4D Nc) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-stapledLinkAct pl a U0 ℓ (VH ℓ)) ≤
      ((-stapledLinkAct pl a Up ℓ (VH ℓ)) +
        (-stapledLinkAct pl a Um ℓ (VH ℓ))) / 2 -
      (a / 384) * ((24 - 23 * ε) *
        (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
      (a / 384) * ((1 / ε) * (5888 * (intraBlockLinkSq Hf ℓ.1 +
        intraBlockLinkSq Hf (shiftSite4D ℓ.1 ℓ.2)))) +
      100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
  · have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
      have hm := hMH_norm e
      have hnn := frobNorm_nonneg (Mf e)
      linarith only [hm, hnn]
    obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
      link_normMidTuple_fwd_inv_lbrc H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
        hMH_norm hHf_skew hUp_val hUm_val hU0_val
    set H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    set SF : ℝ := intraBlockLinkSq Hf ℓ.1
    set SR : ℝ := intraBlockLinkSq Hf (shiftSite4D ℓ.1 ℓ.2)
    have hSF_nn : 0 ≤ SF := intraBlockLinkSq_nonneg Hf ℓ.1
    have hSR_nn : 0 ≤ SR := intraBlockLinkSq_nonneg Hf (shiftSite4D ℓ.1 ℓ.2)
    set JF : ℝ := Real.sqrt SF
    set JR : ℝ := Real.sqrt SR
    have hJF_sq : JF ^ 2 = SF := Real.sq_sqrt hSF_nn
    have hJR_sq : JR ^ 2 = SR := Real.sq_sqrt hSR_nn
    have hJF_nn : 0 ≤ JF := Real.sqrt_nonneg _
    have hJR_nn : 0 ≤ JR := Real.sqrt_nonneg _
    have hJF : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool), (b = true → ξ ν = false) →
        (if b = true then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) else 0) ≤ JF :=
      fun ξ ν b hb ↦ by
        cases b
        · simpa using hJF_nn
        · have hle : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ JF :=
            frobNorm_intraLink_le_sqrt Hf ℓ.1 ξ ν (hb rfl)
          simpa using hle
    have hJR : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool), (b = true → ξ ν = false) →
        (if b = true then
          frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) else 0) ≤ JR :=
      fun ξ ν b hb ↦ by
        cases b
        · simpa using hJR_nn
        · have hle : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ JR :=
            frobNorm_intraLink_le_sqrt Hf (shiftSite4D ℓ.1 ℓ.2) ξ ν (hb rfl)
          simpa using hle
    have hcond_fwd_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * ((condStepHol Up y_s ν b).1.1) = Ep * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol Um y_s ν b).1.1) = Em * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol U0 y_s ν b).1.1) = E0 * (P * condStepHol V_u y_s ν b).1 ∧
          NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s ∧
          frobNorm K_s ≤ (if b = true then frobNorm (Hf (y_s, ν)) else 0) :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn)),
            by simp [frobNorm_zero]⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_fwd P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt,
            by simpa using normMidTuple_K_le hnt⟩
    have hcond_inv_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
            Ep * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
            Em * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
            E0 * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s ∧
          frobNorm K_s ≤ (if b = true then frobNorm (Hf (y_s, ν)) else 0) :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn)),
            by simp [frobNorm_zero]⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt,
            by simpa using normMidTuple_K_le hnt⟩
    have hH_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
      dsimp only [H_ℓ, twoCellLinkRms_lbrc]
      apply Real.le_sqrt_of_sq_le
      exact le_add_of_le_of_nonneg
        (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_lbrc hNf ℓ.1 ξ ν))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hH_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
      fun ξ ν ↦ by
        dsimp only [H_ℓ, twoCellLinkRms_lbrc]
        apply Real.le_sqrt_of_sq_le
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (mem_blockLinkFinset_lbrc hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
    have h10H_le_r : 10 * H_ℓ ≤ r := by
      have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
        let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
          fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
        have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
          have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
            rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
          · rfl
        have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
      have hsum_w : ∀ w : Site4D Nc,
          (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 :=
        fun w ↦ by
        calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
            ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
              Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
          _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 64 * r_sf_m ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
      have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow]
        dsimp only [H_ℓ, twoCellLinkRms_lbrc]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        dsimp only [r]
        nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
      exact (abs_le_of_sq_le_sq' hsq hr_nn).2
    have hpt_ησ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ) ≤
        (if σ = 1 then -(1 / 2 : ℝ) * (ε * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
            -(1 / 2 : ℝ) * ((1 / ε) * (32 * (SF + SR))) else 0) +
          (-(1 / 2 : ℝ) * ((1 - ε) * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
            (1 / 2 : ℝ) * ((1 / ε) * (32 * (SF + SR))) +
            100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := fun η hη σ ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      have htr_eq : ∀ Uv : Link4D Nf → H,
          pl ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ) =
            (Matrix.trace ((stapledPathHolonomy Uv ℓ η σ).1.1 *
              (((VH ℓ)⁻¹ : H).1.1))).re :=
        fun Uv ↦ re_trace_inv_mul_eq_mul_inv_lbrc (stapledPathHolonomy Uv ℓ η σ).1 (VH ℓ).1
      rw [htr_eq Up, htr_eq Um, htr_eq U0]
      set P_bg : unitaryGroup (Fin d) ℂ :=
        (stapledPathHolonomy V_bg ℓ η σ).1 * ((VH ℓ)⁻¹).1
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_align := by
        set W_u : unitaryGroup (Fin d) ℂ := (VH ℓ).1
        have hgrp : W_u⁻¹ * P_bg⁻¹ * (W_u⁻¹)⁻¹ =
            ((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1 := by
          dsimp only [P_bg, W_u]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        have hconj_id : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1 := by
          have hw1 : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
            congrArg Subtype.val (mul_inv_cancel (W_u⁻¹))
          have hwm : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
              (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) := by
            rw [← hgrp]; rfl
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hwm, hw1]
        rw [← frobNorm_unitary_inv_sub_one_lbrc P_bg,
          ← frobNorm_unitary_conj_lbrc (W_u⁻¹)
            (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1),
          hconj_id]
        exact halign_active ℓ hℓ_act η hη σ
      by_cases hσ1 : σ = 1
      · subst hσ1
        rw [ite_true_lbrc _ rfl]
        have hpath_up : stapledPathHolonomy Up ℓ η 1 =
            longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hUp_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hUp_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_um : stapledPathHolonomy Um ℓ η 1 =
            longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hUm_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hUm_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_u0 : stapledPathHolonomy U0 ℓ η 1 =
            longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hU0_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hU0_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_bg : stapledPathHolonomy V_bg ℓ η 1 =
            longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hV_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hV_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        rw [hpath_up, hpath_um, hpath_u0]
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e_in
        set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have h12w := normMidTuple_weaken_lbrc hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) h12
        have htr := re_trace_of_normMidTuple_mul_near_one_lbrc P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm h12w
        have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * (P1 * V_u e_ex).1 →
            (longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 *
                (((VH ℓ)⁻¹ : H).1.1) = (E1 * E2) * P_bg.1 :=
          fun Uv E1 E2 g1 g2 ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at g1
            rw [Matrix.one_mul] at g1
            change ((Uv e_in).1.1 * (Uv e_ex).1.1) * (((VH ℓ)⁻¹ : H).1.1) = _
            rw [g1, Matrix.mul_assoc E1 P1.1, g2]
            dsimp only [P_bg]; rw [hpath_bg]
            dsimp only [P1, V_u, longTwoStep, e_in, e_ex]
            rw [one_mul]; simp only [Matrix.mul_assoc]; rfl
        rw [← hmul_eq Up _ _ hp1 hp2, ← hmul_eq Um _ _ hm1 hm2,
          ← hmul_eq U0 _ _ h01 h02] at htr
        exact htr.trans_eq (by dsimp only [wire1Curl_lbrc, P1, e_in, e_ex]; ring)
      · rw [ite_false_lbrc _ hσ1, zero_add]
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
        let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
        let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
        have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
          have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ1, ζ0, hne]
        have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
          have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ2, ζ1, ζ0, hne21, hne20]
        have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
          have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
          have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
        have hf4_fwd : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (fwdTransPath Up (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Ep * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath Um (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Em * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath U0 (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                E0 * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              NormMidTuple_lbrc r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf ∧
              frobNorm Kf ≤ 4 * JF := fun P ↦ by
          set y0 := dblSite4D (Nf := Nf) ℓ.1
          set y1 := condStepSite y0 (σ 0) (η (σ 0))
          set y2 := condStepSite y1 (σ 1) (η (σ 1))
          set y3 := condStepSite y2 (σ 2) (η (σ 2))
          have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
          have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
            dsimp only [y1]; rw [hy0]
            exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ (fun _ ↦ rfl)
          have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
            dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h1_ν
          have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
            dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1, hk1⟩ :=
            hcond_fwd_ℓ P y0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hy0]; exact hH_z ζ0 _)
          set P1 := P * condStepHol V_u y0 (σ 0) (η (σ 0))
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2, hk2⟩ :=
            hcond_fwd_ℓ P1 y1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hy1]; exact hH_z ζ1 _)
          set P2 := P1 * condStepHol V_u y1 (σ 1) (η (σ 1))
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3, hk3⟩ :=
            hcond_fwd_ℓ P2 y2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hy2]; exact hH_z ζ2 _)
          set P3 := P2 * condStepHol V_u y2 (σ 2) (η (σ 2))
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4, hk4⟩ :=
            hcond_fwd_ℓ P3 y3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hy3]; exact hH_z ζ3 _)
          have hk1' : frobNorm K1 ≤ JF :=
            hk1.trans (by rw [hy0]; exact hJF ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl))
          have hk2' : frobNorm K2 ≤ JF :=
            hk2.trans (by rw [hy1]; exact hJF ζ1 (σ 1) (η (σ 1)) h1_ν)
          have hk3' : frobNorm K3 ≤ JF :=
            hk3.trans (by rw [hy2]; exact hJF ζ2 (σ 2) (η (σ 2)) h2_ν)
          have hk4' : frobNorm K4 ≤ JF :=
            hk4.trans (by rw [hy3]; exact hJF ζ3 (σ 3) (η (σ 3)) h3_ν)
          have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 = E1 * P1.1 →
              P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1 = E2 * P2.1 →
              P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1 = E3 * P3.1 →
              P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 =
                E4 * (P3 * condStepHol V_u y3 (σ 3) (η (σ 3))).1 →
              P.1 * (fwdTransPath Uv y0 η σ).1.1 =
                ((E1 * E2) * (E3 * E4)) * (P * (fwdTransPath V_bg y0 η σ).1).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hbg_u : (fwdTransPath V_bg y0 η σ).1 =
                  condStepHol V_u y0 (σ 0) (η (σ 0)) *
                    condStepHol V_u y1 (σ 1) (η (σ 1)) *
                    condStepHol V_u y2 (σ 2) (η (σ 2)) *
                    condStepHol V_u y3 (σ 3) (η (σ 3)) := by
                unfold fwdTransPath
                have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                    (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                  cases b <;> rfl
                change (condStepHol V_bg y0 (σ 0) (η (σ 0))).1 *
                  (condStepHol V_bg y1 (σ 1) (η (σ 1))).1 *
                  (condStepHol V_bg y2 (σ 2) (η (σ 2))).1 *
                  (condStepHol V_bg y3 (σ 3) (η (σ 3))).1 = _
                rw [hc, hc, hc, hc]
              rw [hbg_u]
              change P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) = _
              calc P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                      (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1)
                  = ((E1 * (P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1)) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) * (P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1)) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = ((E1 * E2) * E3) * (P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234,
            (frobNorm_add_le _ _).trans (by
              linarith only [frobNorm_add_le K1 K2, frobNorm_add_le K3 K4,
                hk1', hk2', hk3', hk4'])⟩
        have hf4_inv : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (((fwdTransPath Up (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Ep * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath Um (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Em * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath U0 (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                E0 * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              NormMidTuple_lbrc r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf ∧
              frobNorm Kf ≤ 4 * JR := fun P ↦ by
          set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
          set z1 := condStepSite z0 (σ 0) (η (σ 0))
          set z2 := condStepSite z1 (σ 1) (η (σ 1))
          set z3 := condStepSite z2 (σ 2) (η (σ 2))
          have hz0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
            (blockSite4D_zeroParity _).symm
          have hz1 : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
            dsimp only [z1]; rw [hz0]
            exact condStepSite_blockSite4D_false_lbrc _ _ (fun _ ↦ rfl)
          have hz2 : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
            dsimp only [z2]; rw [hz1]; exact condStepSite_blockSite4D_false_lbrc _ _ h1_ν
          have hz3 : z3 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ3 := by
            dsimp only [z3]; rw [hz2]; exact condStepSite_blockSite4D_false_lbrc _ _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1, hk1⟩ :=
            hcond_inv_ℓ P z3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hz3]; exact hH_z1 ζ3 _)
          set P1 := P * (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2, hk2⟩ :=
            hcond_inv_ℓ P1 z2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hz2]; exact hH_z1 ζ2 _)
          set P2 := P1 * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3, hk3⟩ :=
            hcond_inv_ℓ P2 z1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hz1]; exact hH_z1 ζ1 _)
          set P3 := P2 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4, hk4⟩ :=
            hcond_inv_ℓ P3 z0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hz0]; exact hH_z1 ζ0 _)
          have hk1' : frobNorm K1 ≤ JR :=
            hk1.trans (by rw [hz3]; exact hJR ζ3 (σ 3) (η (σ 3)) h3_ν)
          have hk2' : frobNorm K2 ≤ JR :=
            hk2.trans (by rw [hz2]; exact hJR ζ2 (σ 2) (η (σ 2)) h2_ν)
          have hk3' : frobNorm K3 ≤ JR :=
            hk3.trans (by rw [hz1]; exact hJR ζ1 (σ 1) (η (σ 1)) h1_ν)
          have hk4' : frobNorm K4 ≤ JR :=
            hk4.trans (by rw [hz0]; exact hJR ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl))
          have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) = E1 * P1.1 →
              P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E2 * P2.1 →
              P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E3 * P3.1 →
              P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
                E4 * (P3 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
              P.1 * (((fwdTransPath Uv z0 η σ)⁻¹ : H).1.1) =
                ((E1 * E2) * (E3 * E4)) * (P * ((fwdTransPath V_bg z0 η σ).1)⁻¹).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hinv_uv : (fwdTransPath Uv z0 η σ)⁻¹ =
                  ((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹) *
                  ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by
                unfold fwdTransPath; dsimp only [z0, z1, z2, z3]; group
              have hinv_u : ((fwdTransPath V_bg z0 η σ).1)⁻¹ =
                  (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                    (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := by
                have hbg_u : (fwdTransPath V_bg z0 η σ).1 =
                    condStepHol V_u z0 (σ 0) (η (σ 0)) *
                      condStepHol V_u z1 (σ 1) (η (σ 1)) *
                      condStepHol V_u z2 (σ 2) (η (σ 2)) *
                      condStepHol V_u z3 (σ 3) (η (σ 3)) := by
                  unfold fwdTransPath
                  have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                      (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                    cases b <;> rfl
                  change (condStepHol V_bg z0 (σ 0) (η (σ 0))).1 *
                    (condStepHol V_bg z1 (σ 1) (η (σ 1))).1 *
                    (condStepHol V_bg z2 (σ 2) (η (σ 2))).1 *
                    (condStepHol V_bg z3 (σ 3) (η (σ 3))).1 = _
                  rw [hc, hc, hc, hc]
                rw [hbg_u]; group
              rw [hinv_uv, hinv_u]
              change P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
              calc P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                      (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
                  = (E1 * (P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1))) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) *
                      (P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1))) *
                      (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = (((E1 * E2) * E3) *
                      (P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234,
            (frobNorm_add_le _ _).trans (by
              linarith only [frobNorm_add_le K1 K2, frobNorm_add_le K3 K4,
                hk1', hk2', hk3', hk4'])⟩
        obtain ⟨EpF, EmF, E0F, KF, hpF, hmF, h0F, hntF, hKF⟩ := hf4_fwd 1
        set PF := (1 : unitaryGroup (Fin d) ℂ) *
          (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd PF e_in
        set P1 := PF * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        set PL := P1 * V_u e_ex
        obtain ⟨EpR, EmR, E0R, KR, hpR, hmR, h0R, hntR, hKR⟩ := hf4_inv PL
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have hL2 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have hLw := normMidTuple_weaken_lbrc hr_nn (c0' := 18) (c1' := 48) (c2' := 285) (cz' := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hL2
        have hFL := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          (mul_nonneg (by norm_num) hH_nn) (add_nonneg hH_nn hH_nn)
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hntF hLw
        have hFLw := normMidTuple_weaken_lbrc hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hFL
        have hRw := normMidTuple_weaken_lbrc hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hntR
        have hFLR := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          (by linarith only [hH_nn]) (mul_nonneg (by norm_num) hH_nn)
          (by linarith only [h10H_le_r])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hFLw hRw
        have hFLRw := normMidTuple_weaken_lbrc hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) hFLR
        have htr := re_trace_of_normMidTuple_mul_near_one_lbrc P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm hFLRw
        have hmul_tot : ∀ (Uv : Link4D Nf → H)
            (EF E1 E2 ER : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 *
              (fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 = EF * PF.1 →
            PF.1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * PL.1 →
            PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              ER * (PL * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 →
            (stapledPathHolonomy Uv ℓ η σ).1.1 * (((VH ℓ)⁻¹ : H).1.1) =
              ((EF * (E1 * E2)) * ER) * P_bg.1 :=
          fun Uv EF E1 E2 ER gF g1 g2 gR ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at gF
            rw [Matrix.one_mul] at gF
            change (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
              ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
              (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) = _
            calc (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
                    ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1)
                = ((EF * ((PF.1 * (Uv e_in).1.1) * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [gF]; simp only [Matrix.mul_assoc]
              _ = ((EF * (E1 * E2)) *
                    (PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1))) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [g1, Matrix.mul_assoc E1 P1.1, g2]; simp only [Matrix.mul_assoc]
              _ = _ := by
                    rw [gR]
                    dsimp only [P_bg, PL, P1, PF, V_u, e_in, e_ex]
                    unfold stapledPathHolonomy longTwoStep
                    simp only [one_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
                      Submonoid.coe_mul, Matrix.mul_assoc]
        rw [← hmul_tot Up _ _ _ _ hpF hp1 hp2 hpR,
          ← hmul_tot Um _ _ _ _ hmF hm1 hm2 hmR,
          ← hmul_tot U0 _ _ _ _ h0F h01 h02 h0R] at htr
        have hrew_tr : (1088 * (d : ℝ) * r + 2 * (4 + 2) * r_align) * (10 * H_ℓ) ^ 2 =
            100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
        rw [hrew_tr] at htr
        have hWσ : frobNorm (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1))) =
            frobNorm (wire1Curl_lbrc V_u Hf ℓ η) :=
          (frobNorm_conj_pair PF (V_u e_in) (V_u e_ex) (Hf e_in) (Hf e_ex)).trans
            (congrArg frobNorm (by
              dsimp only [wire1Curl_lbrc, e_in, e_ex]
              rw [one_mul]))
        have hre : (KF + (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1)))) + KR =
            (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1))) + (KF + KR) := by abel
        have hCK : (1 - ε) * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2 -
            (1 / ε) * frobNorm (KF + KR) ^ 2 ≤
            frobNorm ((KF + (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1)))) + KR) ^ 2 := by
          rw [hre, ← hWσ]
          exact frobNorm_add_sq_ge _ _ hε hε1
        have hKK : frobNorm (KF + KR) ^ 2 ≤ 32 * (SF + SR) := by
          have h1 := frobNorm_add_le KF KR
          have h2 : frobNorm (KF + KR) ≤ 4 * JF + 4 * JR := by linarith only [h1, hKF, hKR]
          have h3 := pow_le_pow_left₀ (frobNorm_nonneg (KF + KR)) h2 2
          nlinarith only [h3, hJF_sq, hJR_sq, sq_nonneg (JF - JR)]
        have hKK' := mul_le_mul_of_nonneg_left hKK (one_div_pos.mpr hε).le
        linarith only [htr, hCK, hKK']
    have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hsum_192 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) ≤
        -(1 / 2 : ℝ) * ((24 - 23 * ε) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
          (1 / 2 : ℝ) * ((1 / ε) * (5888 * (SF + SR))) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
                pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
                pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)))
          ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((if σ = 1 then
                  -(1 / 2 : ℝ) * (ε * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
                    -(1 / 2 : ℝ) * ((1 / ε) * (32 * (SF + SR)))
                else 0) +
                (-(1 / 2 : ℝ) * ((1 - ε) * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
                  (1 / 2 : ℝ) * ((1 / ε) * (32 * (SF + SR))) +
                  100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2)) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpt_ησ η hη σ
        _ = -(1 / 2 : ℝ) * ((24 - 23 * ε) *
              (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
              (1 / 2 : ℝ) * ((1 / ε) * (5888 * (SF + SR))) +
              192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_p, hcard_f,
              nsmul_eq_mul]
            ring
    have hm_a :=
      mul_le_mul_of_nonneg_left hsum_192 (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
    simp only [stapledLinkAct_def]
    have hlhs_alg : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) =
        ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ)) +
          (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ))) / 2 -
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    have hrhs_alg : (a / 192) *
        (-(1 / 2 : ℝ) * ((24 - 23 * ε) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
          (1 / 2 : ℝ) * ((1 / ε) * (5888 * (SF + SR))) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2)) =
        -(a / 384) * ((24 - 23 * ε) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
          (a / 384) * ((1 / ε) * (5888 * (SF + SR))) +
          100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
    rw [hlhs_alg, hrhs_alg] at hm_a
    dsimp only [H_ℓ] at hm_a
    linarith only [hm_a]
  · have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
      hℓ_act (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
    have hz_out : ℓ.1 ∉ Λ := fun h ↦ hnot (Or.inl h)
    have hz1_out : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦ hnot (Or.inr h)
    have hcell_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)
    have hcell_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)
    have hact_up : stapledLinkAct pl a Up ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).1) hη σ]
    have hact_um : stapledLinkAct pl a Um ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.1) hη σ]
    have hact_u0 : stapledLinkAct pl a U0 ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.2.1) hη σ]
    have hwire0 : ∀ η ∈ faceOffsets4D ℓ.2,
        wire1Curl_lbrc V_u Hf ℓ η = 0 := fun η hη ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      unfold wire1Curl_lbrc; dsimp only
      rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ, (hcell_z η ℓ.2).2.2.2,
        (hcell_z (Function.update η ℓ.2 true) ℓ.2).2.2.2]
      simp
    have hsum_w0 :
        (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) = 0 :=
      Finset.sum_eq_zero fun η hη ↦ by rw [hwire0 η hη, frobNorm_zero, zero_pow two_ne_zero]
    have hrem_nn : 0 ≤ 100 * a * (1088 * (d : ℝ) * r + 12 * r_align) *
        (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      positivity
    have hintra_nn : 0 ≤ (a / 384) * ((1 / ε) * (5888 * (intraBlockLinkSq Hf ℓ.1 +
        intraBlockLinkSq Hf (shiftSite4D ℓ.1 ℓ.2)))) :=
      mul_nonneg (div_nonneg ha_nn (by norm_num))
        (mul_nonneg (one_div_pos.mpr hε).le
          (mul_nonneg (by norm_num)
            (add_nonneg (intraBlockLinkSq_nonneg Hf ℓ.1)
              (intraBlockLinkSq_nonneg Hf (shiftSite4D ℓ.1 ℓ.2)))))
    rw [hact_up, hact_um, hact_u0, hsum_w0]
    linarith

end

end Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D
