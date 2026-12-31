/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
import Aperanton.CurvedSchurSaddlePushforward4D
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.OneLoopBackgroundDetShift4D

/-!
# Local Ball Combes–Thomas Saddle Bound, Curved Saddle–Fluctuation Composite-Operator UV Tadpole
Cancellation, and `r`-Step Coarse Gauge Invariance of `pyrCondExpect`
(`Aperanton.UVCurvedSaddleCompositeOpRG4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 19,
rows `UCSO1`–`UCSO4` (staked strictly prior to placing this file in `LEAN/`, commit `db0299c14a`).

`W = 0` on classical Combes–Thomas resolvent localization, Baker–Campbell–Hausdorff curvature
expansions, composite-operator tadpole subtraction, and bilateral Haar gauge invariance. Zero
`sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`UCSO1` (`sharpSchurSaddleTailConst`, `lieSchurSaddle_localBall_frobNorm_le`):**
  Upgrades `FCBM3a` (`lieSchurSaddle_frobNorm_and_square_completion`) from global `Link4D Nc`
  supremum bounds to **local ball Combes–Thomas bounds**: whenever `B : Link4D Nc → F.lieAlg`
  satisfies `frobNorm (B ℓ).1 ≤ r_glob` globally and `frobNorm (B ℓ).1 ≤ r_loc` on the local ball
  `siteInfDist z₀ ℓ.1 ≤ R_loc + 1`, every cell `i : Site4D Nc × CellNonTreeIdx` inside
  `siteInfDist z₀ i.1 ≤ R_in` (`R_in ≤ R_loc`) satisfies
  `frobNorm (lieSchurSaddle F Nc a B i).1 ≤ sharpSchurSaddleSupConst a * r_loc +
    sharpSchurSaddleTailConst a * Real.exp (-(sharpNonTreeCTRate a / 2) * (R_loc - R_in)) * r_glob`,
  with zero `|Site4D Nc|`, `d`, or `dim G` factors.
* **`UCSO2` (`saddleCubeQuad`, `saddleFluctCross`, `fluctCubeQuad`,
  `plaqCubeCellField_multiplicative_saddle_decomp`,
  `saddleFluctCross_neg_and_even_integral_zero`):**
  Expands `1 - plaqCubeCellField F.wilsonPlaq y U` under multiplicative non-tree fluctuation
  coordinates `U e = exp(X_sad(B) e) * exp(Y(φ) e)` using only **local** `≤ 2`-cell bounds
  `frobNorm (lieSchurSaddle F Nc a B i).1 ≤ M_s` and `frobNorm (φ i).1 ≤ r_fluct`
  (`M_s + r_fluct ≤ 1 / 80`):
  1. Decomposes `1 - plaqCubeCellField F.wilsonPlaq y U` up to `(80 / d) * (M_s + r_fluct)^3` into
     the pure coarse dimension-4 curvature `saddleCubeQuad` (`0 ≤ … ≤ (8 / d) * M_s^2`), the
     bilinear cross term `saddleFluctCross`, and `fluctCubeQuad`;
  2. Proves that `fluctCubeQuad` is **strictly independent of `(a, B)`**, so the `O(1 / β_m)` 1-loop
     UV tadpole cancels identically between any two coarse backgrounds `B₁, B₂` sharing `φ`;
  3. Proves `saddleFluctCross F hNf a B (-φ) y = -saddleFluctCross F hNf a B φ y` and exact
     vanishing of `∫ v, W v * f v = 0` against any even Euclidean fluctuation weight `W(-v) = W(v)`.
* **`UCSO3` (`coarseLiftGauge`, `trajGaugeTransform4D`, `pyrCondExpect_coarseLiftGauge_inv`,
  `iterTrajExpect_pyrCondExpect_absPow_gauge_inv`):**
  Lifts any coarse gauge transformation `g : Site4D Nc → G` across all `r` dyadic levels via
  `coarseLiftGauge k g := fun x ↦ g (coarseProjSite k x)` (`coarseGaugeOf (coarseLiftGauge (k+1) g)
  = coarseLiftGauge k g`), proving exact gauge invariance of `iterTrajBoltzmann`,
  `pyrCondPartition`, `pyrCondExpect`, and
  `iterTrajExpect ... V (fun ω ↦ |pyrCondExpect ... V ω| ^ k)` for every fine-gauge-invariant
  observable `F` (including `plaqCubeCellField` and `faithfulRescaledCubeField`).
* **`UCSO4` (`unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const`):**
  Two-sided analytic control proving that the unsubtracted 1-loop bare plaquette tadpole rescaled by
  `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m` (`~ 16^m / (m + 1)`) diverges to `+∞` as
  `m → ∞`, whereas after `fluctCubeQuad` subtraction the fixed-octave `s` coarse curvature term
  `Z_m * (c_curv * (a_m / a_s)^4)` equals `c_R⁻¹ * c_curv * (a_s)⁻¹ ^ 4` identically for all `m`.

## What this file does not prove

* `UCSO1` and `UCSO2` prove local Combes–Thomas saddle bounds and pointwise + `φ`-even curved BCH
  composite-operator decompositions; they do not by themselves integrate the `r`-step multiscale
  curved Haar–Jacobian trajectory weight without small-field conditioning.
* `UCSO3` proves exact `r`-step coarse gauge invariance of `pyrCondExpect` and its conditional
  `k`-th moments; it does not by itself discharge the unconditional `hpyr_mom` moment bound along
  `faithfulTwoLoopBetaSchedule`.
* `(UNB)`, unconditional `hoffB`, unconditional `hrot`, unconditional `hv_floor`, unconditional
  `hUrsell4_lb`, and the four-dimensional continuum Yang-Mills mass gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.CurvedSchurSaddlePushforward4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.RescaledOffDiagShellBound4D

noncomputable section

local instance instNeZeroTwoMulUCSO (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-!
## Section 1 (`UCSO1`): Local Ball Combes–Thomas Bound on `lieSchurSaddle`
-/

section LocalBallSchurSaddle

/-- `Nc`-independent exterior Combes–Thomas tail constant for `lieSchurSaddle` at half-rate
    `sharpNonTreeCTRate a / 2`. -/
def sharpSchurSaddleTailConst (a : ℝ) : ℝ :=
  (7840 * a / sharpNonTreeCoercivityConst a) *
    (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 8)))) ^ 4

private lemma torusCoordDist_eq_cyclicCoordDist {n : ℕ} [NeZero n] (u v : ZMod n) :
    torusCoordDist n u v = cyclicCoordDist n u.val v.val := by
  by_cases h0 : u = v
  · subst h0
    rw [torusCoordDist_self]
    unfold cyclicCoordDist
    rw [Nat.dist_self]
    exact (min_eq_left (Nat.zero_le _)).symm
  · have hlt_Case : ∀ x y : ZMod n, x ≠ y → x.val ≤ y.val →
        torusCoordDist n x y = cyclicCoordDist n x.val y.val := by
      intro x y hxy hle
      have hx_lt : x.val < n := ZMod.val_lt x
      have hy_lt : y.val < n := ZMod.val_lt y
      have hne_val : x.val ≠ y.val := fun hv ↦ hxy (by
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hv])
      have hlt : x.val < y.val := lt_of_le_of_ne hle hne_val
      set d : ℕ := y.val - x.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < n := by omega
      have hnd_lt : n - d < n := by omega
      have hyx : y - x = (d : ZMod n) := by
        dsimp [d]
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hxy_sub : x - y = ((n - d : ℕ) : ZMod n) := by
        have hsum : ((n - d : ℕ) : ZMod n) + (d : ZMod n) = 0 := by
          rw [← Nat.cast_add, show n - d + d = n by omega, ZMod.natCast_self]
        calc x - y = -(y - x) := by abel
          _ = -(d : ZMod n) + (((n - d : ℕ) : ZMod n) + (d : ZMod n)) := by
              rw [hyx, hsum, add_zero]
          _ = ((n - d : ℕ) : ZMod n) := by abel
      unfold torusCoordDist cyclicCoordDist
      rw [hxy_sub, hyx, ZMod.val_natCast_of_lt hnd_lt, ZMod.val_natCast_of_lt hd_lt,
        Nat.dist_eq_sub_of_le hle, min_comm]
    rcases le_total u.val v.val with hle | hle
    · exact hlt_Case u v h0 hle
    · rw [torusCoordDist_symm, hlt_Case v u (Ne.symm h0) hle]
      unfold cyclicCoordDist
      rw [Nat.dist_comm]

private lemma siteInfDist_eq_torusPairDist4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y : Site4D Nc) :
    siteInfDist x y = torusPairDist4D x y := by
  unfold siteInfDist torusPairDist4D torusTimeDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_eq_cyclicCoordDist (x μ) (y μ)

private lemma stapledAvgMat_col_sum_le_80_ucso {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (j : Site4D Nc × CellNonTreeIdx) :
    (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j|) ≤ 80 := by
  let backSite : Fin 4 → Site4D Nc := fun μ ↦ Function.update j.1 μ (j.1 μ - 1)
  let S_col : Finset (Link4D Nc) :=
    (Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ)) ∪
      (Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ))
  have hzero_out : ∀ ℓ : Link4D Nc, ℓ ∉ S_col → |stapledAvgMat Nc ℓ j| = 0 := by
    intro ℓ hnot
    have h1 : j.1 ≠ ℓ.1 := by
      intro heq; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ.2, Finset.mem_univ _,
        Prod.ext heq rfl⟩)
    have h2 : j.1 ≠ shiftSite4D ℓ.1 ℓ.2 := by
      intro heq; apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ.2, Finset.mem_univ _, ?_⟩)
      refine Prod.ext ?_ rfl
      funext ρ
      by_cases hρ : ρ = ℓ.2
      · subst hρ; dsimp [backSite]; rw [Function.update_self, heq]; simp [shiftSite4D]
      · dsimp [backSite]; rw [Function.update_of_ne hρ, heq]; simp [shiftSite4D, hρ]
    rw [(stapledAvgMat_row_sum_and_support ℓ).2 j h1 h2, abs_zero]
  have hentry_le : ∀ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| ≤ 10 := fun ℓ ↦
    (Finset.single_le_sum (f := fun i ↦ |stapledAvgMat Nc ℓ i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (stapledAvgMat_row_sum_and_support ℓ).1
  have hcard_le : S_col.card ≤ 8 := by
    have hu := Finset.card_union_le
      ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ)))
      ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ)))
    have hc1 : ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ))).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    have hc2 : ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ))).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    exact hu.trans (Nat.add_le_add hc1 hc2)
  rw [← Finset.sum_subset (Finset.subset_univ S_col) fun ℓ _ hnot ↦ hzero_out ℓ hnot]
  calc (∑ ℓ ∈ S_col, |stapledAvgMat Nc ℓ j|)
      ≤ ∑ _ℓ ∈ S_col, (10 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hentry_le ℓ
    _ = (S_col.card : ℝ) * 10 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * 10 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by norm_num)
    _ = 80 := by norm_num

private lemma coe_lieAlg_sum_ucso {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ι : Type*} (s : Finset ι) (f : ι → F.lieAlg) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 :=
  map_sum F.lieAlg.subtype f s

/-- **UCSO1 (`lieSchurSaddle_localBall_frobNorm_le`):**
    Local Combes–Thomas ball localization of `lieSchurSaddle F Nc a B`:
    whenever `B : Link4D Nc → F.lieAlg` satisfies `frobNorm (B ℓ).1 ≤ r_glob` globally and
    `frobNorm (B ℓ).1 ≤ r_loc` on the local ball `siteInfDist z₀ ℓ.1 ≤ R_loc + 1` (`0 < a`,
    `0 ≤ r_loc`, `0 ≤ r_glob`), every cell `i : Site4D Nc × CellNonTreeIdx` with
    `siteInfDist z₀ i.1 ≤ R_in` (`R_in ≤ R_loc`) satisfies:
    `frobNorm (lieSchurSaddle F Nc a B i).1 ≤
      sharpSchurSaddleSupConst a * r_loc +
        sharpSchurSaddleTailConst a *
          Real.exp (-(sharpNonTreeCTRate a / 2) * ((R_loc - R_in : ℕ) : ℝ)) * r_glob`. -/
theorem lieSchurSaddle_localBall_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a r_loc r_glob : ℝ} (ha : 0 < a) (hr_loc : 0 ≤ r_loc) (hr_glob : 0 ≤ r_glob)
    (z₀ : Site4D Nc) {R_in R_loc : ℕ} (hR : R_in ≤ R_loc)
    {B : Link4D Nc → F.lieAlg}
    (hB_glob : ∀ ℓ : Link4D Nc, frobNorm (B ℓ).1 ≤ r_glob)
    (hB_loc : ∀ ℓ : Link4D Nc, siteInfDist z₀ ℓ.1 ≤ R_loc + 1 → frobNorm (B ℓ).1 ≤ r_loc)
    {i : Site4D Nc × CellNonTreeIdx} (hi_in : siteInfDist z₀ i.1 ≤ R_in) :
    frobNorm (lieSchurSaddle F Nc a B i).1 ≤
      sharpSchurSaddleSupConst a * r_loc +
        sharpSchurSaddleTailConst a *
          Real.exp (-(sharpNonTreeCTRate a / 2) * ((R_loc - R_in : ℕ) : ℝ)) * r_glob := by
  classical
  let B_in : Link4D Nc → F.lieAlg :=
    fun ℓ ↦ if siteInfDist z₀ ℓ.1 ≤ R_loc + 1 then B ℓ else 0
  let B_out : Link4D Nc → F.lieAlg :=
    fun ℓ ↦ if siteInfDist z₀ ℓ.1 ≤ R_loc + 1 then 0 else B ℓ
  have hBin_bd : ∀ ℓ : Link4D Nc, frobNorm (B_in ℓ).1 ≤ r_loc := fun ℓ ↦ by
    dsimp [B_in]
    split_ifs with h
    · exact hB_loc ℓ h
    · simp [frobNorm_zero, hr_loc]
  have hBout_bd : ∀ ℓ : Link4D Nc, frobNorm (B_out ℓ).1 ≤ r_glob := fun ℓ ↦ by
    dsimp [B_out]
    split_ifs with h
    · simp [frobNorm_zero, hr_glob]
    · exact hB_glob ℓ
  have hB_split : ∀ ℓ : Link4D Nc, B ℓ = B_in ℓ + B_out ℓ := fun ℓ ↦ by
    dsimp [B_in, B_out]
    split_ifs <;> simp
  have hsad_split : (lieSchurSaddle F Nc a B i).1 =
      (lieSchurSaddle F Nc a B_in i).1 + (lieSchurSaddle F Nc a B_out i).1 := by
    unfold lieSchurSaddle
    rw [coe_lieAlg_sum_ucso, coe_lieAlg_sum_ucso, coe_lieAlg_sum_ucso, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((nonTreeHessMat Nc a)⁻¹ i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B ℓ).1 =
      ((nonTreeHessMat Nc a)⁻¹ i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B_in ℓ).1 +
        ((nonTreeHessMat Nc a)⁻¹ i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B_out ℓ).1
    rw [← smul_add, coe_lieAlg_sum_ucso, coe_lieAlg_sum_ucso, coe_lieAlg_sum_ucso,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hB_split ℓ, smul_add]
    rfl
  have h_in_le : frobNorm (lieSchurSaddle F Nc a B_in i).1 ≤
      sharpSchurSaddleSupConst a * r_loc :=
    (lieSchurSaddle_frobNorm_and_square_completion F (Nf := fun μ ↦ 2 * Nc μ)
      (fun _ ↦ rfl) ha hr_loc hBin_bd).1 i
  -- Bound the exterior saddle contribution `(lieSchurSaddle F Nc a B_out i).1`:
  let src_out : (Site4D Nc × CellNonTreeIdx) → Matrix (Fin d) (Fin d) ℂ :=
    fun j ↦ ∑ ℓ : Link4D Nc, (stapledAvgMat Nc ℓ j) • (B_out ℓ).1
  have hsrc_zero_in : ∀ j : Site4D Nc × CellNonTreeIdx,
      siteInfDist z₀ j.1 ≤ R_loc → src_out j = 0 := by
    intro j hj_le
    dsimp [src_out]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases hℓ : siteInfDist z₀ ℓ.1 ≤ R_loc + 1
    · have hb0 : B_out ℓ = 0 := by dsimp [B_out]; simp [hℓ]
      rw [hb0]; simp
    · have hj_ne1 : j.1 ≠ ℓ.1 := fun heq ↦ hℓ (by rw [← heq]; omega)
      have hj_ne2 : j.1 ≠ shiftSite4D ℓ.1 ℓ.2 := by
        intro heq
        have htr := siteInfDist_triangle z₀ j.1 ℓ.1
        have h1 : siteInfDist j.1 ℓ.1 ≤ 1 := by
          rw [heq, siteInfDist_symm]
          exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
        omega
      rw [(stapledAvgMat_row_sum_and_support ℓ).2 j hj_ne1 hj_ne2, zero_smul]
  have hsrc_bd : ∀ j : Site4D Nc × CellNonTreeIdx,
      frobNorm (src_out j) ≤ 80 * r_glob := by
    intro j
    dsimp [src_out]
    calc frobNorm (∑ ℓ : Link4D Nc, (stapledAvgMat Nc ℓ j) • (B_out ℓ).1)
        ≤ ∑ ℓ : Link4D Nc, frobNorm ((stapledAvgMat Nc ℓ j) • (B_out ℓ).1) :=
          frobNorm_sum_le _ _
      _ = ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * frobNorm (B_out ℓ).1 :=
          Finset.sum_congr rfl fun ℓ _ ↦ frobNorm_smul _ _
      _ ≤ ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * r_glob :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hBout_bd ℓ) (abs_nonneg _)
      _ = (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j|) * r_glob := (Finset.sum_mul _ _ _).symm
      _ ≤ 80 * r_glob := mul_le_mul_of_nonneg_right (stapledAvgMat_col_sum_le_80_ucso j) hr_glob
  have hout_expr : (lieSchurSaddle F Nc a B_out i).1 =
      ∑ j : Site4D Nc × CellNonTreeIdx, ((nonTreeHessMat Nc a)⁻¹ i j * a) • src_out j := by
    unfold lieSchurSaddle
    rw [coe_lieAlg_sum_ucso]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((nonTreeHessMat Nc a)⁻¹ i j * a) • (∑ ℓ, stapledAvgMat Nc ℓ j • B_out ℓ).1 = _
    rw [coe_lieAlg_sum_ucso]
    rfl
  set γ : ℝ := sharpNonTreeCTRate a
  have hγ_pos : 0 < γ := sharpNonTreeCTRate_pos ha
  have hc_pos : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  set E_gap : ℝ := Real.exp (-(γ / 2) * ((R_loc - R_in : ℕ) : ℝ))
  have hterm_out : ∀ j : Site4D Nc × CellNonTreeIdx,
      frobNorm (((nonTreeHessMat Nc a)⁻¹ i j * a) • src_out j) ≤
        a * (2 / sharpNonTreeCoercivityConst a) * E_gap *
          Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) * (80 * r_glob) := by
    intro j
    by_cases hj : siteInfDist z₀ j.1 ≤ R_loc
    · rw [hsrc_zero_in j hj, smul_zero, frobNorm_zero]
      positivity
    · have hgt : R_loc < siteInfDist z₀ j.1 := not_le.mp hj
      have htr := siteInfDist_triangle z₀ i.1 j.1
      have hd_ge : R_loc - R_in ≤ torusPairDist4D i.1 j.1 := by
        rw [← siteInfDist_eq_torusPairDist4D]
        omega
      have hd_real : ((R_loc - R_in : ℕ) : ℝ) ≤ (torusPairDist4D i.1 j.1 : ℝ) := by
        exact_mod_cast hd_ge
      have hinv := ((nonTreeHessMat_inv_sharp_decay (Nc := Nc)).2 ha).2 i j
      have hcd : cellInfDist Nc i j = (torusPairDist4D i.1 j.1 : ℝ) := by
        unfold cellInfDist torusPairDist4D cyclicCoordDist torusTimeDist; rfl
      rw [hcd] at hinv
      have hexp_split : Real.exp (-γ * (torusPairDist4D i.1 j.1 : ℝ)) ≤
          E_gap * Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) := by
        have h1 : -γ * (torusPairDist4D i.1 j.1 : ℝ) =
            -(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ) +
              -(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ) := by ring
        rw [h1, Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        nlinarith [hγ_pos]
      rw [frobNorm_smul, abs_mul, abs_of_pos ha]
      have hinv2 : |(nonTreeHessMat Nc a)⁻¹ i j| * a ≤
          a * (2 / sharpNonTreeCoercivityConst a) * E_gap *
            Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) := by
        calc |(nonTreeHessMat Nc a)⁻¹ i j| * a
            ≤ ((2 / sharpNonTreeCoercivityConst a) *
                Real.exp (-γ * (torusPairDist4D i.1 j.1 : ℝ))) * a :=
              mul_le_mul_of_nonneg_right hinv ha.le
          _ ≤ ((2 / sharpNonTreeCoercivityConst a) *
                (E_gap * Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)))) * a :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_split (by positivity)) ha.le
          _ = a * (2 / sharpNonTreeCoercivityConst a) * E_gap *
                Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) := by ring
      exact mul_le_mul hinv2 (hsrc_bd j) (frobNorm_nonneg _) (by positivity)
  have hsum_exp : (∑ j : Site4D Nc × CellNonTreeIdx,
        Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ))) ≤
      49 * (2 / (1 - Real.exp (-(γ / 8)))) ^ 4 := by
    rw [Fintype.sum_prod_type]
    have hc49 : Fintype.card CellNonTreeIdx = 49 := card_cellNonTreeIdx.1
    simp only [Finset.sum_const, Finset.card_univ, hc49, nsmul_eq_mul, ← Finset.mul_sum]
    have hs := sum_site4D_exp_torusPairDist4D_le i.1 (half_pos hγ_pos)
    have h8 : (γ / 2) / 4 = γ / 8 := by ring
    rw [h8] at hs
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have h_out_le : frobNorm (lieSchurSaddle F Nc a B_out i).1 ≤
      sharpSchurSaddleTailConst a * E_gap * r_glob := by
    rw [hout_expr]
    calc frobNorm (∑ j : Site4D Nc × CellNonTreeIdx,
            ((nonTreeHessMat Nc a)⁻¹ i j * a) • src_out j)
        ≤ ∑ j : Site4D Nc × CellNonTreeIdx,
            frobNorm (((nonTreeHessMat Nc a)⁻¹ i j * a) • src_out j) := frobNorm_sum_le _ _
      _ ≤ ∑ j : Site4D Nc × CellNonTreeIdx,
            (a * (2 / sharpNonTreeCoercivityConst a) * E_gap *
              Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) * (80 * r_glob)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_out j
      _ = (a * (2 / sharpNonTreeCoercivityConst a) * E_gap * (80 * r_glob)) *
            ∑ j : Site4D Nc × CellNonTreeIdx,
              Real.exp (-(γ / 2) * (torusPairDist4D i.1 j.1 : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (a * (2 / sharpNonTreeCoercivityConst a) * E_gap * (80 * r_glob)) *
            (49 * (2 / (1 - Real.exp (-(γ / 8)))) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_exp (by positivity)
      _ = sharpSchurSaddleTailConst a * E_gap * r_glob := by
          unfold sharpSchurSaddleTailConst
          dsimp [γ]
          ring
  rw [hsad_split]
  exact (frobNorm_add_le _ _).trans (add_le_add h_in_le h_out_le)

end LocalBallSchurSaddle


/-!
## Section 2 (`UCSO2`): Curved Saddle–Fluctuation Composite-Operator Decomposition and UV Tadpole
Cancellation
-/

section SaddleFluctuationCompositeOp

/-- Coarse dimension-4 saddle curvature quadratic functional at fine site `y : Site4D Nf`. -/
def saddleCubeQuad {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (B : Link4D Nc → F.lieAlg) (y : Site4D Nf) : ℝ :=
  let X_sad := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B)
  (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
    frobNorm (linCurv4D (fun e ↦ (X_sad e).1) (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2

/-- Bilinear saddle–fluctuation cross term at fine site `y : Site4D Nf` (strictly odd in `φ`). -/
def saddleFluctCross {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (B : Link4D Nc → F.lieAlg) (φ : Site4D Nc × CellNonTreeIdx → F.lieAlg)
    (y : Site4D Nf) : ℝ :=
  let X_sad := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B)
  let Y := treeZeroLieEmbed F hNf φ
  (1 / (24 * (d : ℝ))) * ∑ f : CubeFace4D,
    frobInner (linCurv4D (fun e ↦ (X_sad e).1) (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2)
      (linCurv4D (fun e ↦ (Y e).1) (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2)

/-- Pure non-tree fluctuation quadratic term at fine site `y : Site4D Nf` (**strictly independent**
    of `(a, B)` — the exact 1-loop UV tadpole subtracted by background differences / centring!). -/
def fluctCubeQuad {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → F.lieAlg) (y : Site4D Nf) : ℝ :=
  let Y := treeZeroLieEmbed F hNf φ
  (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
    frobNorm (linCurv4D (fun e ↦ (Y e).1) (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2

private lemma frobNorm_add_sq_eq_frobInner {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + C) ^ 2 = frobNorm A ^ 2 + 2 * frobInner A C + frobNorm C ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum, frobInner_apply_sum,
    frobInner_apply_sum, frobInner_apply_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  ring

private lemma single_exp_lin_ucso {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8) (hA : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 ∧
      frobNorm (NormedSpace.exp A - 1) ≤ 2 * M₀ := by
  have hle1 : frobNorm A ≤ 1 := hA.trans (by linarith)
  have hexp4 : Real.exp (frobNorm A) ≤ 4 :=
    (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
  have hrem := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) A
  rw [expTaylorPoly_two] at hrem
  have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  rw [hf2] at hrem
  have hsub : NormedSpace.exp A - (1 + A) = NormedSpace.exp A - 1 - A := by abel
  rw [hsub] at hrem
  have hp2 : frobNorm A ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
  have herr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * M₀ ^ 2 := by
    calc frobNorm (NormedSpace.exp A - 1 - A)
        ≤ (1 / 2 : ℝ) * frobNorm A ^ 2 * Real.exp (frobNorm A) := hrem
      _ ≤ (1 / 2 : ℝ) * M₀ ^ 2 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hexp4
            (Real.exp_pos _).le (by positivity)
      _ = 2 * M₀ ^ 2 := by ring
  refine ⟨herr, ?_⟩
  have h1 : NormedSpace.exp A - 1 = A + (NormedSpace.exp A - 1 - A) := by abel
  rw [h1]
  have htri := frobNorm_add_le A (NormedSpace.exp A - 1 - A)
  nlinarith

private lemma unitary_mul_lin_ucso {d : ℕ}
    (u₁ u₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ)
    {E₁ E₂ R₁ R₂ D₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (he₁ : frobNorm (u₁.1 - 1 - A₁) ≤ E₁)
    (he₂ : frobNorm (u₂.1 - 1 - A₂) ≤ E₂)
    (hr₁ : frobNorm (u₁.1 - 1) ≤ R₁)
    (hd₂ : frobNorm (u₂.1 - 1) ≤ D₂)
    (ha₂ : frobNorm A₂ ≤ R₂) :
    frobNorm ((u₁ * u₂).1 - 1 - (A₁ + A₂)) ≤ E₁ + E₂ + R₁ * R₂ ∧
      frobNorm ((u₁ * u₂).1 - 1) ≤ R₁ + D₂ := by
  have hid1 : (u₁ * u₂).1 - 1 - (A₁ + A₂) =
      (u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂) + (u₁.1 - 1) * A₂ := by
    change u₁.1 * u₂.1 - 1 - (A₁ + A₂) = _; noncomm_ring
  have hid2 : (u₁ * u₂).1 - 1 = (u₁.1 - 1) + u₁.1 * (u₂.1 - 1) := by
    change u₁.1 * u₂.1 - 1 = _; noncomm_ring
  have hu_iso1 : frobNorm (u₁.1 * (u₂.1 - 1 - A₂)) = frobNorm (u₂.1 - 1 - A₂) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1 - A₂)
  have hu_iso2 : frobNorm (u₁.1 * (u₂.1 - 1)) = frobNorm (u₂.1 - 1) :=
    frobNorm_unitary_mul_left u₁ (u₂.1 - 1)
  have hmul_le : frobNorm ((u₁.1 - 1) * A₂) ≤ R₁ * R₂ :=
    (frobNorm_mul_le _ _).trans (mul_le_mul hr₁ ha₂ (frobNorm_nonneg _) hR₁)
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have ht1 := frobNorm_add_le
      ((u₁.1 - 1 - A₁) + u₁.1 * (u₂.1 - 1 - A₂)) ((u₁.1 - 1) * A₂)
    have ht2 := frobNorm_add_le (u₁.1 - 1 - A₁) (u₁.1 * (u₂.1 - 1 - A₂))
    rw [hu_iso1] at ht2
    linarith
  · rw [hid2]
    have ht := frobNorm_add_le (u₁.1 - 1) (u₁.1 * (u₂.1 - 1))
    rw [hu_iso2] at ht
    linarith

private lemma half_frobNorm_sq_sub_le_ucso {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2| ≤
      frobNorm B * frobNorm (A - B) + (1 / 2 : ℝ) * frobNorm (A - B) ^ 2 := by
  have h1 : |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
    have ha : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
      simpa [sub_add_cancel] using frobNorm_add_le (A - B) B
    have hb : frobNorm B ≤ frobNorm (A - B) + frobNorm A := by
      have h := frobNorm_add_le (B - A) A
      simpa [sub_add_cancel, frobNorm_sub_rev] using h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : frobNorm A ≤ frobNorm B + frobNorm (A - B) := by
    have h := frobNorm_add_le B (A - B)
    simpa [add_sub_cancel] using h
  have hrew : (1 / 2 : ℝ) * frobNorm A ^ 2 - (1 / 2 : ℝ) * frobNorm B ^ 2 =
      (1 / 2 : ℝ) * ((frobNorm A - frobNorm B) * (frobNorm A + frobNorm B)) := by ring
  rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  have hm := mul_le_mul h1
    (by linarith : frobNorm A + frobNorm B ≤ 2 * frobNorm B + frobNorm (A - B))
    (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
    (frobNorm_nonneg (A - B))
  have hexp : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) =
      2 * (frobNorm B * frobNorm (A - B)) + frobNorm (A - B) ^ 2 := by ring
  rw [hexp] at hm
  linarith

private lemma siteInfDist_cubeShiftSite_le_four {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (y : Site4D Nf) (ε : Fin 4 → Bool) :
    siteInfDist y (cubeShiftSite y ε) ≤ 4 := by
  have hnear : SiteNear4D Nf 1 y (cubeShiftSite y ε) := by
    refine ⟨fun μ ↦ if ε μ then 1 else 0, fun μ ↦ ?_, fun μ ↦ ?_⟩
    · by_cases h : ε μ = true <;> simp [h]
    · by_cases h : ε μ = true <;> simp [cubeShiftSite, h]
  exact (siteNear4D_imp_siteInfDist_le hnear).trans (by decide)

private lemma treeZeroLieEmbed_local_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Φ : Site4D Nc × CellNonTreeIdx → F.lieAlg)
    {y : Site4D (fun μ ↦ 2 * Nc μ)} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hΦ : ∀ i : Site4D Nc × CellNonTreeIdx,
      siteInfDist (halfSite4D y) i.1 ≤ 5 → frobNorm (Φ i).1 ≤ M₀)
    {e : Link4D (fun μ ↦ 2 * Nc μ)} (he : siteInfDist y e.1 ≤ 5) :
    frobNorm (treeZeroLieEmbed F (Nf := fun μ ↦ 2 * Nc μ) (fun _ ↦ rfl) Φ e).1 ≤ M₀ := by
  by_cases hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ)
  · unfold treeZeroLieEmbed
    rw [extendTreeZero_mem_tree _ hmem]
    simp [frobNorm_zero, hM₀]
  · unfold treeZeroLieEmbed extendTreeZero
    rw [dite_eq_left hmem]
    set e_nt : NonTreeLink4D Nc (fun μ ↦ 2 * Nc μ) := ⟨e, hmem⟩
    set idx := (nonTreeCellEquiv (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ) (fun _ ↦ rfl)).symm e_nt
    have he_eq : nonTreeCellEquiv (fun _ ↦ rfl) idx = e_nt :=
      Equiv.apply_symm_apply (nonTreeCellEquiv (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ)
        (fun _ ↦ rfl)) e_nt
    have he_fst : e.1 = blockSite4D (Nf := fun μ ↦ 2 * Nc μ) idx.1 idx.2.1.1 := by
      have hval := congrArg (fun q : NonTreeLink4D Nc (fun μ ↦ 2 * Nc μ) ↦ q.1.1) he_eq
      exact hval.symm
    have hhalf_eq : idx.1 = halfSite4D e.1 := by
      rw [he_fst, halfSite4D_blockSite4D]
    refine hΦ idx ?_
    rw [hhalf_eq]
    exact (siteInfDist_halfSite4D_le y e.1).trans he

private lemma faithful_plaq_defect_eq_half_twoStep_diff_sq_ucso
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pq)) =
      (1 / 2 : ℝ) *
        frobNorm
          ((F.rep.ρ (U (x, pq.1.1)) * F.rep.ρ (U (shiftSite4D x pq.1.1, pq.1.2))) -
            (F.rep.ρ (U (x, pq.1.2)) * F.rep.ρ (U (shiftSite4D x pq.1.2, pq.1.1)))) ^ 2 := by
  let u1 : Matrix.unitaryGroup (Fin d) ℂ := repToUnitaryHom F.rep (U (x, pq.1.1))
  let u2 : Matrix.unitaryGroup (Fin d) ℂ :=
    repToUnitaryHom F.rep (U (shiftSite4D x pq.1.1, pq.1.2))
  let u3 : Matrix.unitaryGroup (Fin d) ℂ :=
    repToUnitaryHom F.rep (U (shiftSite4D x pq.1.2, pq.1.1))
  let u4 : Matrix.unitaryGroup (Fin d) ℂ := repToUnitaryHom F.rep (U (x, pq.1.2))
  have hhol : repToUnitaryHom F.rep (plaquetteHolonomy4D U (x, pq)) =
      u1 * u2 * u3⁻¹ * u4⁻¹ := by
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv, u1, u2, u3, u4]
  have hud : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pq)) =
      unitaryDefect (u1 * u2 * u3⁻¹ * u4⁻¹) := by
    change (d : ℝ) - (Matrix.trace ((repToUnitaryHom F.rep
      (plaquetteHolonomy4D U (x, pq))).1)).re = _
    rw [hhol]
    rfl
  rw [hud, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
  have hunit := (frobNorm_unitary_mul_right
    (((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) - 1)
    (u4 * u3)).symm
  have hmul : (u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3) = u1 * u2 := by group
  have hval := congrArg (Subtype.val : Matrix.unitaryGroup (Fin d) ℂ →
    Matrix (Fin d) (Fin d) ℂ) hmul
  have hmat :
      ((((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) - 1) *
        ((u4 * u3 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) =
        u1.1 * u2.1 - u4.1 * u3.1 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    change ((u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3)).1 - (u4 * u3).1 = u1.1 * u2.1 - u4.1 * u3.1
    rw [hval]
    rfl
  rw [hunit, hmat]
  rfl

/-- **UCSO2a (`plaqCubeCellField_multiplicative_saddle_decomp`):**
    Local curved BCH saddle–fluctuation decomposition of `1 - plaqCubeCellField F.wilsonPlaq y U`
    on `Nf = 2 · Nc` (`2 ≤ d`) requiring bounds ONLY on coarse cells within `siteInfDist ≤ 5` of
    `halfSite4D y`:
    1. `|(1 - plaqCubeCellField F.wilsonPlaq y U) - (saddleCubeQuad + saddleFluctCross +
         fluctCubeQuad)| ≤ (80 / d) * (M_s + r_fluct)^3`;
    2. `0 ≤ saddleCubeQuad F (fun _ ↦ rfl) a B y ≤ (8 / d) * M_s^2`;
    3. Exact background-difference UV tadpole cancellation: for any two coarse backgrounds `B₁, B₂`
       sharing the same fluctuation `φ`, `fluctCubeQuad` cancels identically! -/
theorem plaqCubeCellField_multiplicative_saddle_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (hd : 2 ≤ d) (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (y : Site4D (fun μ ↦ 2 * Nc μ))
    {M_s r_fluct : ℝ} (hMs : 0 ≤ M_s) (hrf : 0 ≤ r_fluct)
    (hM_tot : M_s + r_fluct ≤ 1 / 80)
    {B : Link4D Nc → F.lieAlg}
    (hB_sad : ∀ i : Site4D Nc × CellNonTreeIdx,
      siteInfDist (halfSite4D y) i.1 ≤ 5 → frobNorm (lieSchurSaddle F Nc a B i).1 ≤ M_s)
    {φ : Site4D Nc × CellNonTreeIdx → F.lieAlg}
    (hφ_loc : ∀ i : Site4D Nc × CellNonTreeIdx,
      siteInfDist (halfSite4D y) i.1 ≤ 5 → frobNorm (φ i).1 ≤ r_fluct) :
    let hNf : ∀ μ : Fin 4, 2 * Nc μ = 2 * Nc μ := fun _ ↦ rfl
    let X_sad := treeZeroLieEmbed F hNf (lieSchurSaddle F Nc a B)
    let Y := treeZeroLieEmbed F hNf φ
    let U : Link4D (fun μ ↦ 2 * Nc μ) → G := fun e ↦
      expElemFaithful F (X_sad e).1 (X_sad e).2 * expElemFaithful F (Y e).1 (Y e).2
    |(1 - plaqCubeCellField F.wilsonPlaq y U) -
        (saddleCubeQuad F hNf a B y + saddleFluctCross F hNf a B φ y +
          fluctCubeQuad F hNf φ y)| ≤
      (80 / (d : ℝ)) * (M_s + r_fluct) ^ 3 ∧
    0 ≤ saddleCubeQuad F hNf a B y ∧
    saddleCubeQuad F hNf a B y ≤ (8 / (d : ℝ)) * M_s ^ 2 ∧
    (∀ (B₂ : Link4D Nc → F.lieAlg),
      (saddleCubeQuad F hNf a B y + saddleFluctCross F hNf a B φ y + fluctCubeQuad F hNf φ y) -
        (saddleCubeQuad F hNf a B₂ y + saddleFluctCross F hNf a B₂ φ y +
          fluctCubeQuad F hNf φ y) =
      (saddleCubeQuad F hNf a B y - saddleCubeQuad F hNf a B₂ y) +
        (saddleFluctCross F hNf a B φ y - saddleFluctCross F hNf a B₂ φ y)) := by
  intro hNf X_sad Y U
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := by
    change (Matrix.trace (F.rep.ρ 1)).re = (d : ℝ)
    rw [F.rep.ρ_one, Matrix.trace_one]
    simp
  have h1_sub : 1 - plaqCubeCellField F.wilsonPlaq y U =
      (1 / (24 * (d : ℝ))) * ∑ f : CubeFace4D,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2))) := by
    unfold plaqCubeCellField
    rw [hs1]
    have hsum_d : (∑ _f : CubeFace4D, (d : ℝ)) = 24 * (d : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      push_cast
      rfl
    have h24_ne : (24 : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hd_ne
    rw [Finset.sum_sub_distrib, hsum_d]
    field_simp [h24_ne]
  have hquad_sum :
      saddleCubeQuad F hNf a B y + saddleFluctCross F hNf a B φ y + fluctCubeQuad F hNf φ y =
      (1 / (24 * (d : ℝ))) * ∑ f : CubeFace4D,
        (1 / 2 : ℝ) * frobNorm
          (linCurv4D (fun e ↦ (X_sad e).1 + (Y e).1)
            (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 := by
    unfold saddleCubeQuad saddleFluctCross fluctCubeQuad
    have hlin_add : ∀ (x : Site4D (fun μ ↦ 2 * Nc μ)) (μ ν : Fin 4),
        linCurv4D (fun e ↦ (X_sad e).1 + (Y e).1) x μ ν =
          linCurv4D (fun e ↦ (X_sad e).1) x μ ν + linCurv4D (fun e ↦ (Y e).1) x μ ν := by
      intro x μ ν
      unfold linCurv4D
      ext r s
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    simp_rw [hlin_add, frobNorm_add_sq_eq_frobInner]
    dsimp only [X_sad, Y]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    ring
  -- Local link bounds on every link of every face of `[y, y + 1]^4`:
  have hface_link_dist : ∀ (f : CubeFace4D) (e : Link4D (fun μ ↦ 2 * Nc μ)),
      (e.1 = cubeShiftSite y f.1.1 ∨
        e.1 = shiftSite4D (cubeShiftSite y f.1.1) f.1.2.1.1 ∨
        e.1 = shiftSite4D (cubeShiftSite y f.1.1) f.1.2.1.2) →
      siteInfDist y e.1 ≤ 5 := by
    intro f e he
    have hc4 := siteInfDist_cubeShiftSite_le_four y f.1.1
    rcases he with h0 | h1 | h2
    · rw [h0]; omega
    · rw [h1]
      have htr := siteInfDist_triangle y (cubeShiftSite y f.1.1)
        (shiftSite4D (cubeShiftSite y f.1.1) f.1.2.1.1)
      have hs := siteInfDist_shiftSite4D_le_one (cubeShiftSite y f.1.1) f.1.2.1.1
      omega
    · rw [h2]
      have htr := siteInfDist_triangle y (cubeShiftSite y f.1.1)
        (shiftSite4D (cubeShiftSite y f.1.1) f.1.2.1.2)
      have hs := siteInfDist_shiftSite4D_le_one (cubeShiftSite y f.1.1) f.1.2.1.2
      omega
  set M_tot : ℝ := M_s + r_fluct
  have hMtot_nn : 0 ≤ M_tot := add_nonneg hMs hrf
  have hface_bch : ∀ f : CubeFace4D,
      |((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2))) -
          (1 / 2 : ℝ) * frobNorm
            (linCurv4D (fun e ↦ (X_sad e).1 + (Y e).1)
              (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2| ≤
        80 * M_tot ^ 3 := by
    intro f
    set x := cubeShiftSite y f.1.1
    set μ := f.1.2.1.1
    set ν := f.1.2.1.2
    rw [faithful_plaq_defect_eq_half_twoStep_diff_sq_ucso]
    have hlink_lin : ∀ {e : Link4D (fun μ ↦ 2 * Nc μ)} (he : siteInfDist y e.1 ≤ 5),
        frobNorm (F.rep.ρ (U e) - 1 - ((X_sad e).1 + (Y e).1)) ≤ 2 * M_tot ^ 2 ∧
        frobNorm (F.rep.ρ (U e) - 1) ≤ 2 * M_tot ∧
        frobNorm ((X_sad e).1 + (Y e).1) ≤ M_tot := by
      intro e he
      have hx_bd : frobNorm (X_sad e).1 ≤ M_s :=
        treeZeroLieEmbed_local_frobNorm_le F (lieSchurSaddle F Nc a B) hMs hB_sad he
      have hy_bd : frobNorm (Y e).1 ≤ r_fluct :=
        treeZeroLieEmbed_local_frobNorm_le F φ hrf hφ_loc he
      obtain ⟨he1, hr1⟩ := single_exp_lin_ucso hMs (by linarith) hx_bd
      obtain ⟨he2, hr2⟩ := single_exp_lin_ucso hrf (by linarith) hy_bd
      let u1 := repToUnitaryHom F.rep (expElemFaithful F (X_sad e).1 (X_sad e).2)
      let u2 := repToUnitaryHom F.rep (expElemFaithful F (Y e).1 (Y e).2)
      have hu1 : u1.1 = NormedSpace.exp (X_sad e).1 := rep_expElemFaithful F _ _
      have hu2 : u2.1 = NormedSpace.exp (Y e).1 := rep_expElemFaithful F _ _
      rw [← hu1] at he1 hr1
      rw [← hu2] at he2 hr2
      obtain ⟨hem, hrm⟩ := unitary_mul_lin_ucso u1 u2 (X_sad e).1 (Y e).1
        (by positivity) he1 he2 hr1 hr2 hy_bd
      have hU_eq : F.rep.ρ (U e) = (u1 * u2).1 := by
        change F.rep.ρ (expElemFaithful F (X_sad e).1 (X_sad e).2 *
          expElemFaithful F (Y e).1 (Y e).2) = _
        rw [F.rep.ρ_mul]; rfl
      rw [hU_eq]
      refine ⟨hem.trans ?_, hrm.trans ?_, (frobNorm_add_le _ _).trans (add_le_add hx_bd hy_bd)⟩
      · dsimp [M_tot]; nlinarith
      · dsimp [M_tot]; linarith
    have hd1 : siteInfDist y (x, μ).1 ≤ 5 := hface_link_dist f (x, μ) (Or.inl rfl)
    have hd2 : siteInfDist y (shiftSite4D x μ, ν).1 ≤ 5 :=
      hface_link_dist f (shiftSite4D x μ, ν) (Or.inr (Or.inl rfl))
    have hd3 : siteInfDist y (shiftSite4D x ν, μ).1 ≤ 5 :=
      hface_link_dist f (shiftSite4D x ν, μ) (Or.inr (Or.inr rfl))
    have hd4 : siteInfDist y (x, ν).1 ≤ 5 := hface_link_dist f (x, ν) (Or.inl rfl)
    obtain ⟨he12, _⟩ := unitary_mul_lin_ucso
      (repToUnitaryHom F.rep (U (x, μ)))
      (repToUnitaryHom F.rep (U (shiftSite4D x μ, ν)))
      ((X_sad (x, μ)).1 + (Y (x, μ)).1)
      ((X_sad (shiftSite4D x μ, ν)).1 + (Y (shiftSite4D x μ, ν)).1)
      (by positivity) (hlink_lin hd1).1 (hlink_lin hd2).1
      (hlink_lin hd1).2.1 (hlink_lin hd2).2.1 (hlink_lin hd2).2.2
    obtain ⟨he43, _⟩ := unitary_mul_lin_ucso
      (repToUnitaryHom F.rep (U (x, ν)))
      (repToUnitaryHom F.rep (U (shiftSite4D x ν, μ)))
      ((X_sad (x, ν)).1 + (Y (x, ν)).1)
      ((X_sad (shiftSite4D x ν, μ)).1 + (Y (shiftSite4D x ν, μ)).1)
      (by positivity) (hlink_lin hd4).1 (hlink_lin hd3).1
      (hlink_lin hd4).2.1 (hlink_lin hd3).2.1 (hlink_lin hd3).2.2
    set D := (F.rep.ρ (U (x, μ)) * F.rep.ρ (U (shiftSite4D x μ, ν))) -
      (F.rep.ρ (U (x, ν)) * F.rep.ρ (U (shiftSite4D x ν, μ)))
    set L_p := linCurv4D (fun e ↦ (X_sad e).1 + (Y e).1) x μ ν
    set Err := D - L_p
    have hErr_eq : Err =
        ((repToUnitaryHom F.rep (U (x, μ)) * repToUnitaryHom F.rep (U (shiftSite4D x μ, ν))).1 -
          1 - (((X_sad (x, μ)).1 + (Y (x, μ)).1) +
            ((X_sad (shiftSite4D x μ, ν)).1 + (Y (shiftSite4D x μ, ν)).1))) -
        ((repToUnitaryHom F.rep (U (x, ν)) * repToUnitaryHom F.rep (U (shiftSite4D x ν, μ))).1 -
          1 - (((X_sad (x, ν)).1 + (Y (x, ν)).1) +
            ((X_sad (shiftSite4D x ν, μ)).1 + (Y (shiftSite4D x ν, μ)).1))) := by
      dsimp [Err, D, L_p]; unfold linCurv4D repToUnitaryHom
      ext r s
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, Matrix.add_apply]
      ring
    have hErr_le : frobNorm Err ≤ 12 * M_tot ^ 2 := by
      rw [hErr_eq]
      refine (frobNorm_sub_le _ _).trans ?_
      nlinarith only [he12, he43]
    have hLp_le : frobNorm L_p ≤ 4 * M_tot := by
      dsimp [L_p]; unfold linCurv4D
      set z1 := (X_sad (x, μ)).1 + (Y (x, μ)).1
      set z2 := (X_sad (shiftSite4D x μ, ν)).1 + (Y (shiftSite4D x μ, ν)).1
      set z3 := (X_sad (shiftSite4D x ν, μ)).1 + (Y (shiftSite4D x ν, μ)).1
      set z4 := (X_sad (x, ν)).1 + (Y (x, ν)).1
      have t1 := frobNorm_sub_le (z1 + z2 - z3) z4
      have t2 := frobNorm_sub_le (z1 + z2) z3
      have t3 := frobNorm_add_le z1 z2
      linarith only [t1, t2, t3, (hlink_lin hd1).2.2, (hlink_lin hd2).2.2,
        (hlink_lin hd3).2.2, (hlink_lin hd4).2.2]
    have hdiff : |(1 / 2 : ℝ) * frobNorm D ^ 2 - (1 / 2 : ℝ) * frobNorm L_p ^ 2| ≤
        frobNorm L_p * frobNorm Err + (1 / 2 : ℝ) * frobNorm Err ^ 2 :=
      half_frobNorm_sq_sub_le_ucso D L_p
    have hsq_err : frobNorm Err ^ 2 ≤ 144 * M_tot ^ 4 := by
      calc frobNorm Err ^ 2 ≤ (12 * M_tot ^ 2) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) hErr_le 2
        _ = 144 * M_tot ^ 4 := by ring
    have hm43 : M_tot ^ 4 ≤ (1 / 80 : ℝ) * M_tot ^ 3 := by
      calc M_tot ^ 4 = M_tot * M_tot ^ 3 := by ring
        _ ≤ (1 / 80 : ℝ) * M_tot ^ 3 :=
          mul_le_mul_of_nonneg_right hM_tot (pow_nonneg hMtot_nn 3)
    have hprod_lp : frobNorm L_p * frobNorm Err ≤ 48 * M_tot ^ 3 := by
      calc frobNorm L_p * frobNorm Err ≤ (4 * M_tot) * (12 * M_tot ^ 2) :=
            mul_le_mul hLp_le hErr_le (frobNorm_nonneg _) (by positivity)
        _ = 48 * M_tot ^ 3 := by ring
    have hm3_nn : 0 ≤ M_tot ^ 3 := pow_nonneg hMtot_nn 3
    linarith only [hdiff, hprod_lp, hsq_err, hm43, hm3_nn]
  -- Assemble main bound + `saddleCubeQuad` sandwich + tadpole cancellation:
  have hmain_bch :
      |(1 - plaqCubeCellField F.wilsonPlaq y U) -
          (saddleCubeQuad F hNf a B y + saddleFluctCross F hNf a B φ y +
            fluctCubeQuad F hNf φ y)| ≤
        (80 / (d : ℝ)) * M_tot ^ 3 := by
    rw [h1_sub, hquad_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (24 * (d : ℝ)))]
    calc (1 / (24 * (d : ℝ))) *
          |∑ f : CubeFace4D,
            (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2))) -
              (1 / 2 : ℝ) * frobNorm
                (linCurv4D (fun e ↦ (X_sad e).1 + (Y e).1)
                  (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2)|
        ≤ (1 / (24 * (d : ℝ))) * ∑ _f : CubeFace4D, (80 * M_tot ^ 3) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hface_bch f))
            (by positivity)
      _ = (80 / (d : ℝ)) * M_tot ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
          push_cast
          field_simp [hd_ne]
  have hsad_nn : 0 ≤ saddleCubeQuad F hNf a B y := by
    unfold saddleCubeQuad
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsad_ub : saddleCubeQuad F hNf a B y ≤ (8 / (d : ℝ)) * M_s ^ 2 := by
    unfold saddleCubeQuad
    have hface_sad : ∀ f : CubeFace4D,
        frobNorm (linCurv4D (fun e ↦ (X_sad e).1)
          (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 ≤ 16 * M_s ^ 2 := by
      intro f
      set x := cubeShiftSite y f.1.1
      set μ := f.1.2.1.1
      set ν := f.1.2.1.2
      have b1 := treeZeroLieEmbed_local_frobNorm_le F (lieSchurSaddle F Nc a B) hMs hB_sad
        (hface_link_dist f (x, μ) (Or.inl rfl))
      have b2 := treeZeroLieEmbed_local_frobNorm_le F (lieSchurSaddle F Nc a B) hMs hB_sad
        (hface_link_dist f (shiftSite4D x μ, ν) (Or.inr (Or.inl rfl)))
      have b3 := treeZeroLieEmbed_local_frobNorm_le F (lieSchurSaddle F Nc a B) hMs hB_sad
        (hface_link_dist f (shiftSite4D x ν, μ) (Or.inr (Or.inr rfl)))
      have b4 := treeZeroLieEmbed_local_frobNorm_le F (lieSchurSaddle F Nc a B) hMs hB_sad
        (hface_link_dist f (x, ν) (Or.inl rfl))
      have hfn4 : frobNorm (linCurv4D (fun e ↦ (X_sad e).1) x μ ν) ≤ 4 * M_s := by
        unfold linCurv4D
        have t1 := frobNorm_sub_le
          ((X_sad (x, μ)).1 + (X_sad (shiftSite4D x μ, ν)).1 - (X_sad (shiftSite4D x ν, μ)).1)
          (X_sad (x, ν)).1
        have t2 := frobNorm_sub_le
          ((X_sad (x, μ)).1 + (X_sad (shiftSite4D x μ, ν)).1) (X_sad (shiftSite4D x ν, μ)).1
        have t3 := frobNorm_add_le (X_sad (x, μ)).1 (X_sad (shiftSite4D x μ, ν)).1
        linarith
      calc frobNorm (linCurv4D (fun e ↦ (X_sad e).1) x μ ν) ^ 2
          ≤ (4 * M_s) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hfn4 2
        _ = 16 * M_s ^ 2 := by ring
    calc (1 / (48 * (d : ℝ))) * ∑ f : CubeFace4D,
          frobNorm (linCurv4D (fun e ↦ (X_sad e).1)
            (cubeShiftSite y f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2
        ≤ (1 / (48 * (d : ℝ))) * ∑ _f : CubeFace4D, (16 * M_s ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hface_sad f) (by positivity)
      _ = (8 / (d : ℝ)) * M_s ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
          field_simp [hd_ne]
          ring
  exact ⟨hmain_bch, hsad_nn, hsad_ub, fun B₂ ↦ by ring⟩

/-- **UCSO2b (`saddleFluctCross_neg_and_even_integral_zero`):**
    Exact oddness `saddleFluctCross F hNf a B (-φ) y = -saddleFluctCross F hNf a B φ y` and
    exact vanishing `∫ v, W v * f v = 0` on `I → ℝ` whenever `W (-v) = W v` and `f (-v) = -f v`. -/
theorem saddleFluctCross_neg_and_even_integral_zero
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (B : Link4D Nc → F.lieAlg) (φ : Site4D Nc × CellNonTreeIdx → F.lieAlg)
    (y : Site4D Nf) :
    saddleFluctCross F hNf a B (-φ) y = -saddleFluctCross F hNf a B φ y ∧
    (∀ {I : Type*} [Fintype I] (W f : (I → ℝ) → ℝ),
      (∀ v : I → ℝ, W (-v) = W v) →
      (∀ v : I → ℝ, f (-v) = -f v) →
      ∫ v : I → ℝ, W v * f v = 0) := by
  refine ⟨?_, fun {I} _ W f hW hf ↦ ?_⟩
  · unfold saddleFluctCross
    dsimp only
    have hY_neg : ∀ e : Link4D Nf,
        (treeZeroLieEmbed F hNf (-φ) e).1 = -(treeZeroLieEmbed F hNf φ e).1 := fun e ↦ by
      unfold treeZeroLieEmbed extendTreeZero
      split_ifs <;> simp
    have hcurv_neg : ∀ (x : Site4D Nf) (μ ν : Fin 4),
        linCurv4D (fun e ↦ (treeZeroLieEmbed F hNf (-φ) e).1) x μ ν =
          -linCurv4D (fun e ↦ (treeZeroLieEmbed F hNf φ e).1) x μ ν := by
      intro x μ ν
      unfold linCurv4D
      simp only [hY_neg]
      abel
    have hfi_neg : ∀ A C : Matrix (Fin d) (Fin d) ℂ, frobInner A (-C) = -frobInner A C := by
      intro A C
      rw [frobInner_apply_sum, frobInner_apply_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Matrix.neg_apply, Complex.neg_re, Complex.neg_im]
      ring
    simp_rw [hcurv_neg, hfi_neg, Finset.sum_neg_distrib, mul_neg]
  · classical
    have horth1 : (-1 : Matrix I I ℝ)ᵀ * (-1 : Matrix I I ℝ) = 1 := by
      rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, mul_one]
    have horth2 : (-1 : Matrix I I ℝ) * (-1 : Matrix I I ℝ)ᵀ = 1 := by
      rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, mul_one]
    have hrot := integral_comp_orthogonal_mulVec horth1 horth2 (fun v : I → ℝ ↦ W v * f v)
    have hfn : (fun u : I → ℝ ↦ W ((-1 : Matrix I I ℝ).mulVec u) *
        f ((-1 : Matrix I I ℝ).mulVec u)) = fun u ↦ -(W u * f u) := by
      funext u
      have hmv : (-1 : Matrix I I ℝ).mulVec u = -u := by
        rw [Matrix.neg_mulVec, Matrix.one_mulVec]
      rw [hmv, hW u, hf u, mul_neg]
    rw [hfn, integral_neg] at hrot
    linarith

end SaddleFluctuationCompositeOp


/-!
## Section 3 (`UCSO3`): `r`-Step Coarse Gauge Invariance of `pyrCondExpect` and `iterTrajExpect`
-/

section PyramidCoarseGaugeInvariance

/-- Piecewise-constant lift of a coarse gauge transformation `g : Site4D Nc → G` to dyadic level `k`
    (`Site4D (scaleBox4D k Nc) → G`) via `coarseProjSite k`. -/
def coarseLiftGauge {G : Type*} (k : ℕ) {Nc : Fin 4 → ℕ}
    (g : Site4D Nc → G) : Site4D (scaleBox4D k Nc) → G :=
  fun x ↦ g (coarseProjSite k x)

/-- Simultaneous `r`-level trajectory gauge transformation induced by `g : Site4D Nc → G`. -/
def trajGaugeTransform4D {G : Type*} [Group G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (g : Site4D Nc → G) (ω : TrajLink4D Nc r → G) : TrajLink4D Nc r → G :=
  fun ⟨j, e⟩ ↦
    gaugeTransform4D (coarseLiftGauge (j.1 + 1) g) (fun e' ↦ ω ⟨j, e'⟩) e

private lemma coarseGaugeOf_coarseLiftGauge_succ {G : Type*} {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (k : ℕ) (g : Site4D Nc → G) :
    coarseGaugeOf (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
      (coarseLiftGauge (k + 1) g) = coarseLiftGauge k g := by
  funext y
  have : ∀ μ, NeZero (scaleBox4D k Nc μ) := inferInstance
  change g (coarseProjSite k (halfSite4D (dblSite4D (Nf := fun μ ↦ 2 * scaleBox4D k Nc μ) y))) =
    g (coarseProjSite k y)
  rw [halfSite4D_dblSite4D]

private lemma trajLevelConfig_gaugeTransform {G : Type*} [Group G] {Nc : Fin 4 → ℕ} {r : ℕ}
    (g : Site4D Nc → G) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      trajLevelConfig (gaugeTransform4D g V) (trajGaugeTransform4D g ω) k hk =
        gaugeTransform4D (coarseLiftGauge k g) (trajLevelConfig V ω k hk)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma iterTrajBoltzmann_coarseLiftGauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (g : Site4D Nc → G) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    iterTrajBoltzmann G s aSeq β₀ Nc r (gaugeTransform4D g V) (trajGaugeTransform4D g ω) =
      iterTrajBoltzmann G s aSeq β₀ Nc r V ω := by
  unfold iterTrajBoltzmann trajTopConfig
  rw [trajLevelConfig_gaugeTransform g V ω r le_rfl,
    wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ (coarseLiftGauge r g)]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [trajLevelConfig_gaugeTransform g V ω (j.1 + 1) j.isLt,
    trajLevelConfig_gaugeTransform g V ω j.1 j.isLt.le,
    ← coarseGaugeOf_coarseLiftGauge_succ j.1 g]
  exact stapledBlockKer_gauge_covariant G (Nf := scaleBox4D (j.1 + 1) Nc)
    (Nc := scaleBox4D j.1 Nc) (fun _ ↦ rfl) hs hs_conj (aSeq j.1)
    (coarseLiftGauge (j.1 + 1) g) _ _

private lemma measurePreserving_pi_bilateral_ucso
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type*} [Fintype ι] (aL aR : ι → G) :
    MeasurePreserving
      (fun (u : ι → G) (i : ι) ↦ aL i * u i * aR i)
      (Measure.pi (fun _ : ι ↦ probHaar G))
      (Measure.pi (fun _ : ι ↦ probHaar G)) := by
  let φ : (ι → G) → (ι → G) := fun u i ↦ aL i * u i * aR i
  have hcont : Continuous φ :=
    continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).mul continuous_const
  have hmeas : Measurable φ := hcont.measurable
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
  have hpre : φ ⁻¹' (Set.univ.pi S) =
      Set.univ.pi (fun i : ι ↦ (fun g : G ↦ aL i * g * aR i) ⁻¹' (S i)) := by
    ext u; simp [φ]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (measurePreserving_bilateral_mul G (aL i) (aR i)).measure_preimage
    (hS i).nullMeasurableSet

/-- **UCSO3a (`pyrCondExpect_coarseLiftGauge_inv`):**
    Exact `r`-step coarse gauge invariance of `pyrCondPartition` and `pyrCondExpect`:
    for every `g : Site4D (cube4 M) → G` and every top-level fine-gauge-invariant observable `F`
    (`∀ g_top U, F (gaugeTransform4D g_top U) = F U`), both `pyrCondPartition` and `pyrCondExpect`
    at `(gaugeTransform4D g V, trajGaugeTransform4D g ω)` equal their values at `(V, ω)`
    identically! -/
theorem pyrCondExpect_coarseLiftGauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_cont : Continuous F)
    (hF_ginv : ∀ (g_top : Site4D (scaleBox4D r (cube4 M)) → G)
      (U : Link4D (scaleBox4D r (cube4 M)) → G), F (gaugeTransform4D g_top U) = F U)
    (g : Site4D (cube4 M) → G)
    (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) r → G) :
    pyrCondPartition G s aSeq β₀ M r R z (gaugeTransform4D g V) (trajGaugeTransform4D g ω) =
      pyrCondPartition G s aSeq β₀ M r R z V ω ∧
    pyrCondExpect G s aSeq β₀ M r R z F (gaugeTransform4D g V) (trajGaugeTransform4D g ω) =
      pyrCondExpect G s aSeq β₀ M r R z F V ω := by
  let aL : Subtype (pyrLinkPred M r R z) → G :=
    fun q ↦ coarseLiftGauge (q.1.1.1 + 1) g q.1.2.1
  let aR : Subtype (pyrLinkPred M r R z) → G :=
    fun q ↦ (coarseLiftGauge (q.1.1.1 + 1) g (shiftSite4D q.1.2.1 q.1.2.2))⁻¹
  let φ_in : (Subtype (pyrLinkPred M r R z) → G) → (Subtype (pyrLinkPred M r R z) → G) :=
    fun u q ↦ aL q * u q * aR q
  have hmp : MeasurePreserving φ_in (pyrLinkHaar G M r R z) (pyrLinkHaar G M r R z) := by
    unfold pyrLinkHaar
    exact measurePreserving_pi_bilateral_ucso G aL aR
  have hpatch_eq : ∀ u_in : Subtype (pyrLinkPred M r R z) → G,
      patchPyrTraj M r R z (φ_in u_in) (trajGaugeTransform4D g ω) =
        trajGaugeTransform4D g (patchPyrTraj M r R z u_in ω) := by
    intro u_in
    funext ⟨j, e⟩
    unfold patchPyrTraj trajGaugeTransform4D gaugeTransform4D
    by_cases hp : pyrLinkPred M r R z ⟨j, e⟩
    · simp only [hp, ↓reduceDIte, φ_in, aL, aR]
    · simp only [hp, ↓reduceDIte]
  have hcont_B : Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V)
        (patchPyrTraj M r R z u_in (trajGaugeTransform4D g ω))) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r (gaugeTransform4D g V)).comp
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦
          trajGaugeTransform4D g ω).prodMk continuous_id))
  have hcont_F : Continuous (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      F (trajTopConfig (gaugeTransform4D g V)
        (patchPyrTraj M r R z u_in (trajGaugeTransform4D g ω)))) :=
    (hF_cont.comp (continuous_trajTopConfig G (gaugeTransform4D g V))).comp
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_const : Continuous fun _ : Subtype (pyrLinkPred M r R z) → G ↦
          trajGaugeTransform4D g ω).prodMk continuous_id))
  have hpart_eq :
      pyrCondPartition G s aSeq β₀ M r R z (gaugeTransform4D g V) (trajGaugeTransform4D g ω) =
        pyrCondPartition G s aSeq β₀ M r R z V ω := by
    unfold pyrCondPartition
    have hsm : AEStronglyMeasurable (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
        iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V)
          (patchPyrTraj M r R z u_in (trajGaugeTransform4D g ω)))
        (Measure.map φ_in (pyrLinkHaar G M r R z)) := by
      rw [hmp.map_eq]
      exact hcont_B.aestronglyMeasurable
    have hmap := integral_map hmp.measurable.aemeasurable hsm
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    dsimp only
    rw [hpatch_eq u_in, iterTrajBoltzmann_coarseLiftGauge_inv G hs hs_conj aSeq β₀ (cube4 M) r g V]
  refine ⟨hpart_eq, ?_⟩
  unfold pyrCondExpect
  rw [hpart_eq]
  congr 1
  have hsm2 : AEStronglyMeasurable (fun u_in : Subtype (pyrLinkPred M r R z) → G ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V)
        (patchPyrTraj M r R z u_in (trajGaugeTransform4D g ω)) *
      F (trajTopConfig (gaugeTransform4D g V)
        (patchPyrTraj M r R z u_in (trajGaugeTransform4D g ω))))
      (Measure.map φ_in (pyrLinkHaar G M r R z)) := by
    rw [hmp.map_eq]
    exact (hcont_B.mul hcont_F).aestronglyMeasurable
  have hmap2 := integral_map hmp.measurable.aemeasurable hsm2
  rw [hmp.map_eq] at hmap2
  rw [hmap2]
  refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
  dsimp only
  rw [hpatch_eq u_in,
    iterTrajBoltzmann_coarseLiftGauge_inv G hs hs_conj aSeq β₀ (cube4 M) r g V]
  congr 1
  unfold trajTopConfig
  rw [trajLevelConfig_gaugeTransform g V (patchPyrTraj M r R z u_in ω) r le_rfl, hF_ginv]

/-- **UCSO3b (`iterTrajExpect_pyrCondExpect_absPow_gauge_inv`):**
    Exact coarse-gauge invariance of both `iterTrajPartition` and the conditional `k`-th pyramid
    moment `iterTrajExpect ... V (fun ω ↦ |pyrCondExpect ... V ω| ^ k)`:
    evaluating at `gaugeTransform4D g V` (for example `boxAxialGauge4D V z_anchor`) gives the
    **exact same real number** as evaluating at `V`! -/
theorem iterTrajExpect_pyrCondExpect_absPow_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M r R k : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_cont : Continuous F)
    (hF_ginv : ∀ (g_top : Site4D (scaleBox4D r (cube4 M)) → G)
      (U : Link4D (scaleBox4D r (cube4 M)) → G), F (gaugeTransform4D g_top U) = F U)
    (g : Site4D (cube4 M) → G) (V : Link4D (cube4 M) → G) :
    iterTrajPartition G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V) =
      iterTrajPartition G s aSeq β₀ (cube4 M) r V ∧
    iterTrajExpect G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V)
        (fun ω ↦ |pyrCondExpect G s aSeq β₀ M r R z F (gaugeTransform4D g V) ω| ^ k) =
      iterTrajExpect G s aSeq β₀ (cube4 M) r V
        (fun ω ↦ |pyrCondExpect G s aSeq β₀ M r R z F V ω| ^ k) := by
  let aL : TrajLink4D (cube4 M) r → G :=
    fun p ↦ coarseLiftGauge (p.1.1 + 1) g p.2.1
  let aR : TrajLink4D (cube4 M) r → G :=
    fun p ↦ (coarseLiftGauge (p.1.1 + 1) g (shiftSite4D p.2.1 p.2.2))⁻¹
  have htraj_eq : trajGaugeTransform4D (Nc := cube4 M) (r := r) g =
      fun (ω : TrajLink4D (cube4 M) r → G) (p : TrajLink4D (cube4 M) r) ↦ aL p * ω p * aR p := by
    funext ω ⟨j, e⟩
    rfl
  have hmp : MeasurePreserving (trajGaugeTransform4D (Nc := cube4 M) (r := r) g)
      (trajHaar4D G (cube4 M) r) (trajHaar4D G (cube4 M) r) := by
    rw [htraj_eq]
    unfold trajHaar4D
    exact measurePreserving_pi_bilateral_ucso G aL aR
  have hpart_eq :
      iterTrajPartition G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V) =
        iterTrajPartition G s aSeq β₀ (cube4 M) r V := by
    unfold iterTrajPartition
    have hsm : AEStronglyMeasurable
        (iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V))
        (Measure.map (trajGaugeTransform4D g) (trajHaar4D G (cube4 M) r)) := by
      rw [hmp.map_eq]
      exact (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r
        (gaugeTransform4D g V)).aestronglyMeasurable
    have hmap := integral_map hmp.measurable.aemeasurable hsm
    rw [hmp.map_eq] at hmap
    rw [hmap]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      iterTrajBoltzmann_coarseLiftGauge_inv G hs hs_conj aSeq β₀ (cube4 M) r g V ω)
  refine ⟨hpart_eq, ?_⟩
  unfold iterTrajExpect
  rw [hpart_eq]
  congr 1
  have hcont_pyr := (continuous_pyrCondExpect G hs aSeq β₀ M r R z hF_cont
    (gaugeTransform4D g V)).2
  have hcont_num : Continuous (fun ω : TrajLink4D (cube4 M) r → G ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V) ω *
        |pyrCondExpect G s aSeq β₀ M r R z F (gaugeTransform4D g V) ω| ^ k) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ (cube4 M) r (gaugeTransform4D g V)).mul
      ((continuous_abs.comp hcont_pyr).pow k)
  have hsm2 : AEStronglyMeasurable (fun ω : TrajLink4D (cube4 M) r → G ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r (gaugeTransform4D g V) ω *
        |pyrCondExpect G s aSeq β₀ M r R z F (gaugeTransform4D g V) ω| ^ k)
      (Measure.map (trajGaugeTransform4D g) (trajHaar4D G (cube4 M) r)) := by
    rw [hmp.map_eq]
    exact hcont_num.aestronglyMeasurable
  have hmap2 := integral_map hmp.measurable.aemeasurable hsm2
  rw [hmp.map_eq] at hmap2
  dsimp only
  rw [hmap2]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [iterTrajBoltzmann_coarseLiftGauge_inv G hs hs_conj aSeq β₀ (cube4 M) r g V ω,
    (pyrCondExpect_coarseLiftGauge_inv G hs hs_conj aSeq β₀ M r R z hF_cont hF_ginv g V ω).2]

end PyramidCoarseGaugeInvariance


/-!
## Section 4 (`UCSO4`): Two-Sided UV Tadpole Divergence vs Subtracted Coarse Curvature Invariance
-/

section UVTadpoleVsCoarseCurvatureFoil

/-- **UCSO4 (`unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const`):**
    Two-sided analytic control on `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m`:
    1. For every `c_R > 0`, `ℓ_conf > 0`, `M₁ > 0`, and `c_tad > 0`, the unsubtracted 1-loop bare
       plaquette tadpole `Z_m * (c_tad / (m + 1))` diverges to `+∞` as `m → ∞`
       (`Tendsto ... atTop atTop`);
    2. After `fluctCubeQuad` tadpole cancellation (`UCSO2a`), the fixed-octave `s` coarse
       dimension-4 curvature contribution `Z_m * (c_curv * (a_m / a_s)^4)` equals the
       **`m`-independent** real constant `c_R⁻¹ * c_curv * (a_s)⁻¹ ^ 4` for every `m : ℕ`! -/
theorem unsubtracted_uv_tadpole_diverges_vs_coarse_curv_const
    {c_R ℓ_conf c_tad : ℝ} (hcR : 0 < c_R) (hℓ : 0 < ℓ_conf) (hctad : 0 < c_tad)
    {M₁ : ℕ} (hM₁ : 0 < M₁) (c_curv : ℝ) (s : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m * (c_tad / ((m : ℝ) + 1)))
      atTop atTop ∧
    (∀ m : ℕ,
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m *
          (c_curv * (twoLoopSpacing ℓ_conf M₁ m / twoLoopSpacing ℓ_conf M₁ s) ^ 4) =
        c_R⁻¹ * c_curv * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) := by
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁).1
  refine ⟨?_, fun m ↦ ?_⟩
  · -- Prove `(16 : ℝ) ^ m ≥ (m + 1) ^ 2` by induction on `m`:
    have hpow_ge : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 ≤ ((16 : ℝ)) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hstep : ((n : ℝ) + 1 + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * 16 := by nlinarith
        push_cast
        exact hstep.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
    set C_base : ℝ := c_R⁻¹ * c_tad * ((M₁ : ℝ) / ℓ_conf) ^ 4
    have hCb_pos : 0 < C_base := by dsimp [C_base]; positivity
    have hlower : ∀ m : ℕ,
        C_base * ((m : ℝ) + 1) ≤
          canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m * (c_tad / ((m : ℝ) + 1)) := by
      intro m
      unfold canonicalCubeScale twoLoopSpacing dyadicConfBase
      push_cast
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
      have hrew : c_R⁻¹ * ((ℓ_conf / ((2 : ℝ) ^ m * (M₁ : ℝ)))⁻¹) ^ 4 *
            (c_tad / ((m : ℝ) + 1)) =
          C_base * (((16 : ℝ) ^ m) / ((m : ℝ) + 1)) := by
        dsimp [C_base]
        have h16 : (((2 : ℝ) ^ m) ^ 4) = (16 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm m 4, pow_mul]
          norm_num
        rw [inv_div, div_pow, mul_pow, h16]
        field_simp [hℓ_ne, hm1_pos.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hCb_pos.le
      rw [le_div_iff₀ hm1_pos, ← sq]
      exact hpow_ge m
    have htop_lin : Tendsto (fun m : ℕ ↦ C_base * ((m : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hCb_pos
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_atTop_mono hlower htop_lin
  · unfold canonicalCubeScale
    have ha_m_ne : twoLoopSpacing ℓ_conf M₁ m ≠ 0 := (ha_pos m).ne'
    have ha_s_ne : twoLoopSpacing ℓ_conf M₁ s ≠ 0 := (ha_pos s).ne'
    rw [div_pow]
    field_simp [ha_m_ne, ha_s_ne, hcR.ne']

end UVTadpoleVsCoarseCurvatureFoil

end

end Aperanton.UVCurvedSaddleCompositeOpRG4D
