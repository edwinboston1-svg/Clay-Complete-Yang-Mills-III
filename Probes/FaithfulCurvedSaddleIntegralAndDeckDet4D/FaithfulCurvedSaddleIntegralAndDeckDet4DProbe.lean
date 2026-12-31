/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Positive Probe for `Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D`

Exercises `K1`–`K4` (`FCSI1`–`FCSI4`) under `LINTSET=1` with zero `decide +kernel` and zero
linter-disabling `set_option`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DProbe

open MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BalabanMultiscaleDescent4D

local instance instNeZeroTwoMulFCSIProbe (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxHalfFCSIProbe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L_c μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroBoxFullFCSIProbe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroDyadicGridFCSIProbe (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid N₀ k μ) := instNeZeroDyadicGridFCSIProbe N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid N₀ k μ))⟩

/-- `K1`: Resolvent `log det` identity and sharp `sharpNonTreeCTRate aBlockUV` doubled-cover
    Gaussian determinant cancellation (`FCSI1`). -/
theorem k1_resolvent_and_sharp_doubled_cover_log_det
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsHermitian)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    Real.log H.det - (Fintype.card I : ℝ) * Real.log c_hi =
      (∫ t in (0 : ℝ)..1,
        Matrix.trace ((t • H + (1 - t) • (c_hi • (1 : Matrix I I ℝ)))⁻¹ * (H - c_hi • 1))) ∧
    |(d_G : ℝ) *
        (2 * Real.log (multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) aBlockUV + m • 1)) -
          Real.log (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) aBlockUV + m • 1)))| ≤
      (d_G : ℝ) *
        (3200000 * (β * sharpNonTreeUpperConst aBlockUV + m) /
          (β * sharpNonTreeCoercivityConst aBlockUV + m)) *
        (L_c : ℝ) ^ 4 * Real.exp (-sharpNonTreeCTRate aBlockUV * ((L_c - 1 : ℕ) : ℝ)) := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  exact ⟨(hermitian_log_det_sub_eq_resolvent_integral H hH hc_lo hle hco hub).2.2,
    (sharp_doubled_cover_nonTreeHess_log_det_diff_le hLc d_G ha hβ hm).2.2⟩

/-- `K2`: Shrinking-`r_w` exterior floor, `49 |Nc|` saddle pullback, doubled-cover `haarChartConst`
    cancellation, and reciprocal `stapledLinkKer` `probHaar` representation on `SUNGroup 3`
    (`FCSI2`). -/
theorem k2_exterior_floor_saddle_pullback_and_wire_reciprocal
    {L_c : ℕ} [NeZero L_c] (h3 : 2 ≤ 3)
    (W_sad : NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)) → SUNGroup 3)
    {Φ : (NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)) → SUNGroup 3) → ℝ}
    (hΦ : Continuous Φ)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (faithfulRange (sunFaithfulGaugeCarrier 3 h3))
      (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 h3)))
    (U : Link4D (boxFull4D (2 * L_c)) → SUNGroup 3)
    (ℓ : Link4D (boxFull4D L_c)) (v₀ : SUNGroup 3) :
    let F := sunFaithfulGaugeCarrier 3 h3
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    (∃ r_ext : ℝ, 0 < r_ext ∧ r_ext ≤ haarChartRadius H hCl ∧
      ∀ {r_w : ℝ}, 0 < r_w → r_w ≤ r_ext →
        ∀ g : SUNGroup 3, faithfulOnto F g ∉ expBall H hCl r_w →
          (1 / 8 : ℝ) * r_w ^ 2 ≤ (3 : ℝ) - F.wilsonPlaq g) ∧
    (∫ W in { W | ∀ w, faithfulOnto F ((W_sad w)⁻¹ * W w) ∈ expBall H hCl r },
        Φ W ∂(nonTreeHaar4D (SUNGroup 3) (boxFull4D L_c) (boxFull4D (2 * L_c)))) =
      (haarChartConst H hCl) ^
          (Fintype.card (NonTreeLink4D (boxFull4D L_c) (boxFull4D (2 * L_c)))) *
        (∫ ξ in { ξ : (Site4D (boxFull4D L_c) × CellNonTreeIdx) →
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) | ∀ i, ‖ξ i‖ < r },
          Φ (fun w ↦ W_sad w *
            (faithfulHomeomorph F).symm
              (expEucl H hCl (ξ ((nonTreeCellEquiv (boxFull4D_double_eq L_c)).symm w)))) *
            (∏ i, jacEucl H hCl (ξ i)) ∂volume) ∧
    ((haarChartConst H hCl) ^
        (Fintype.card (NonTreeLink4D (boxHalf4D L_c) (dyadicGrid (boxHalf4D L_c) 1)))) ^ 2 =
      (haarChartConst H hCl) ^
        (Fintype.card (NonTreeLink4D (boxFull4D L_c) (dyadicGrid (boxFull4D L_c) 1))) ∧
    (stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV U ℓ v₀)⁻¹ =
      ∫ w : SUNGroup 3,
        (stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV U ℓ (v₀ * w) /
          stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV U ℓ v₀) ∂(probHaar (SUNGroup 3)) := by
  intro F H hCl
  exact ⟨by simpa using faithful_exterior_expBall_quadratic_floor F,
    faithfulNonTreeSaddlePullback F (boxFull4D_double_eq L_c) W_sad hΦ hr0 hr,
    (faithfulHaarChartConst_doubled_sq_eq F L_c).2,
    (stapledLinkKer_reciprocal_probHaar_eq (SUNGroup 3) F.continuous_wilsonPlaq aBlockUV U ℓ v₀).2⟩

/-- `K3`: Multi-component Gaussian Schur pushforward and two-sided curved compact-group
    `nonTreeHaar4D` saddle integral sandwich on `SUNGroup 3` (`FCSI3`). -/
theorem k3_multicomp_schur_and_curved_saddle_sandwich
    {L_c : ℕ} [NeZero L_c] (h3 : 2 ≤ 3)
    {β : ℝ} (hβ : 0 < β)
    (B : Link4D (boxFull4D L_c) → (sunFaithfulGaugeCarrier 3 h3).lieAlg) :
    let F := sunFaithfulGaugeCarrier 3 h3
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let d_G := lieDimSubgroup H hCl
    (∫ ξ : (Site4D (boxFull4D L_c) × CellNonTreeIdx) → EuclideanSpace ℝ (Fin d_G),
        Real.exp (-(β / 2) * (matrixQuadForm (schurCoarseMat (boxFull4D L_c) aBlockUV) B +
          matrixQuadForm (nonTreeHessMat (boxFull4D L_c) aBlockUV)
            (fun i ↦ chartToFaithfulLie F (ξ i))))) =
      (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) aBlockUV)) ^ d_G *
        Real.exp (-(β / 2) * matrixQuadForm (schurCoarseMat (boxFull4D L_c) aBlockUV) B) ∧
    (∃ r_saddle : ℝ, 0 < r_saddle ∧ r_saddle ≤ min (1 / 80 : ℝ) (haarChartRadius H hCl)) := by
  intro F H hCl d_G
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  have hg := (faithful_multicomp_schur_gaussian_pushforward F ha hβ B).2.1
  obtain ⟨r_sad, hr_pos, hr_le, _⟩ :=
    faithful_curved_saddle_integral_two_sided_sandwich F (boxFull4D_double_eq L_c) ha hβ
  exact ⟨hg, ⟨r_sad, hr_pos, hr_le⟩⟩

/-- `K4`: General-`B_Φ` range-`417` (`sharpReblockPatchRadius`) coupled `L¹` exit proximity and
    cut-to-mid-slab covariance weld (`FCSI4`). -/
theorem k4_generalRangeCoupledExit_cold_at_r417
    (h3 : 2 ≤ 3)
    (B_Φ β_lo β_hi C_rect C_cov : ℝ) {M₀ : ℕ} [NeZero M₀]
    (hM₀ : 6 * sharpReblockPatchRadius ≤ M₀) (hC_nn : 0 ≤ C_cov)
    (hcov_small : 384 * (sharpReblockPatchRadius : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160)
    (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3 (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ M₀)
    (htube : InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ β_lo β_hi C_rect T)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc x)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤
          C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ sharpReblockPatchRadius,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ sharpReblockPatchRadius,
        |gibbsCov (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc
            (embedSite0 M₀ x))
          (dressedSiteTerm (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤
          C_cov) :
    |GradedBridgeReduction4D.theoryDefect (SUNGroup 3) T.sideTheory M₀ -
        dressedSwapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq
          T.β_eff T.c_rect M₀ (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤
      1 / 160 ∧
    GradedBridgeReduction4D.theoryDefect (SUNGroup 3) T.sideTheory M₀ ≤ 1 / 80 :=
  ⟨generalRangeCoupledExit_defect_close_to_dressed (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ β_lo β_hi C_rect M₀ T htube,
    generalRangeCoupledExit_cold_of_dressedCutMid_cov (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
      sharpReblockPatchRadius B_Φ β_lo β_hi C_rect C_cov hM₀ hC_nn hcov_small T htube
      hcov_half hcov_full⟩

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DProbe
