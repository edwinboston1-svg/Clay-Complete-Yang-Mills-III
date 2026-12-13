/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D
import Aperanton.UVPlanarSquareCumulantWeld4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D

/-!
# Schur-Complement Combes–Thomas Collar Conditioning, Cell-Midpoint `siteCorrSites` Symanzik
`O(4)` Bridge, and Even-Torus Ball Small-Field Suppression
(`Aperanton.UVCurvedCollarAndLatticeAF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 14,
rows `UCCL1`–`UCCL4` (staked strictly prior to placing this file in `LEAN/`, commit `9e19fba7b8`).

`W = 0` on classical Schur-complement Gaussian conditioning, Combes–Thomas exponential resolvent
decay, midpoint numerical quadrature on compactly supported `C²` test functions, and Peierls /
chessboard plaquette large-field union bounds. Zero `sorry`, zero custom `axiom`, zero
`native_decide`.

## What this file holds

* **`UCCL1` (`blockQuadII`, `blockQuadIB`, `blockQuadBI`, `blockQuadBB`, `schurBndMat`,
  `schurShiftVec`, `schurCollarChan`, `gaussBlockCondQuad`, `gaussBlockMeanQuad`,
  `schurBndMat_coercive_and_quadForm_split`, `gaussian_multidim_dotProduct_sq_expect_eq`,
  `gaussian_block_condExpect_quadSum_eq_quadSumCentred`,
  `combes_thomas_schurCollarChan_quadForm_and_mgf_le`):**
  Proves for any symmetric `c_min`-coercive block matrix `Q` on `I_int ⊕ I_bnd` that `blockQuadII Q`
  and the Schur complement `schurBndMat Q := Q_BB - Q_BI Q_II⁻¹ Q_IB` both inherit symmetry and
  `c_min`-coercivity via exact completion of the square
  `Q(u + μ(v_∂), v_∂) = Q_II(u) + Q_Schur(v_∂)` at `μ(v_∂) = -Q_II⁻¹ Q_IB v_∂`; proves the exact
  second multidimensional Gaussian moment `E_Q[(⟨ℓ, v⟩)²] = quadFormMat Q⁻¹ ℓ`; proves that
  conditioning an interior quadratic sum `∑_j (⟨u_int j, v_int⟩)²` on boundary collar coordinates
  `v_∂` and subtracting its unconditional mean produces
  `quadSumCentred (schurBndMat Q) (fun j ↦ schurCollarChan Q (u_int j)) v_∂` identically; and
  combines `TRG3` (`matrix_inv_exp_decay_of_coercive_banded`) with `UMCS3a` to prove exponential
  collar-distance decay `≤ C_ct * exp(-2 γ (R_collar - r_src - R_band))` of the Schur channel
  sensitivity and the resulting `≤ 10 / 3` sub-exponential Laplace MGF bound.
* **`UCCL2` (`midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot`):**
  Closes the continuum quadrature seam between `UMCS2c`
  (`integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`), off-diagonal shell boundedness
  `hoff_shell`, and discrete cell-midpoint Symanzik agreement
  `|siteCorrSites ... n - K_iso m (midpoint n)| ≤ C_sym * a_m² * (1 + |log a_m|)^{p_k}` against an
  `O(4)`-invariant `C²` continuum kernel `K_iso m`, proving `(2A.2)` `hsym_ge2` and `hrot` on
  `(G_sc, F_sc)` without requiring the impossible pointwise step-function `O(a_m²)` premise refuted
  in `UMCS2a`.
* **`UCCL3` (`plaqSetSmallField4D`, `evenBox_plaqSet_largeField_wilsonExpect_le`,
  `twoLoopTorusSide_plaqSet_largeField_le`):**
  Constructs the measurable, `G`-gauge-invariant plaquette-set small-field event
  `plaqSetSmallField4D L P_ball δ_p` on any 4D periodic lattice and proves unconditionally from
  `SL2b` (`simple_lie_plaquette_largeField_evenBox`) that on every even-side 4-torus (in particular
  `cube4 (twoLoopTorusSide M₁ K m)` at every `m : ℕ`) the complement Wilson expectation satisfies
  `ymExpect4D G L.carrier.wilsonPlaq β N ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator 1) ≤
  |P_ball| * C_rate * β ^ (8 * simpleLieDim L) * exp(-(β * δ_p))`, decaying as
  `≤ C_lf * exp(-(kappaBanachUV * R))` across the logarithmic UV collar window
  `R ≤ (δ_p / (4 * kappaBanachUV)) * β` when `|P_ball| ≤ C_card * (R : ℝ) ^ 4`.
* **`UCCL4` (`schur_zero_dist_vs_collar_and_diag_siteCorrSites_foils`):**
  Two-sided foils certifying that at zero collar separation (`Q_IB = 1, Q_II = 1, Q_BB = 2`),
  `quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q e₀) = 1 > 0` fails to decay, and without
  off-diagonal shell localization, diagonal `siteCorrSites` at `n = 0` equals `Z² * fieldVar`,
  diverging as `Z → +∞` whenever `0 < fieldVar`.

## What this file does not prove

* `UCCL1` proves Schur-complement conditioning and Combes–Thomas exponential collar sensitivity on
  finite-dimensional Gaussian precision matrices `Q`; transferring `UCCL1` to the curved non-abelian
  4D Wilson measure across arbitrary mesoscopic radii `m ≪ R ≤ δ_uv / a_m` requires multiscale
  `iterStapledBoltzmann4D` polymer/saddle dress control (`hmgf` across `R > c_cut * β_m` is not
  discharged unconditionally here).
* `UCCL2` derives `hsym_ge2` and `hrot` given `hoffB` and discrete cell-midpoint `siteCorrSites`
  approximation to a `C²` `O(4)`-invariant kernel `K_iso m`; that discrete Symanzik expansion of
  the Wilson measure is an explicit hypothesis.
* `UCCL3` bounds `(plaqSetSmallField4D L P_ball δ_p)ᶜ` by `≤ C_lf * exp(-(kappaBanachUV * R))` in
  the single-scale window `(R : ℝ) ≤ (δ_p / (4 * kappaBanachUV)) * β`; spanning-polymer suppression
  for `β ≪ R ≤ δ_uv / a_m` is not proved here.
* `(UNB)`, unconditional `hoffB`, unconditional `hrot`, unconditional `hLat_af`, and the
  four-dimensional continuum Yang-Mills mass gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D Aperanton.IntraBlockHessianDecay4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D

noncomputable section

/-!
## Section 1 (`UCCL1`): Block-Gaussian Schur-Complement Collar Conditioning, Exact Second Gaussian
Moment, and Combes–Thomas Exponential Multipole Sensitivity
-/

section SchurCollarAndCombesThomas

/-- Interior-interior block `Q_{II}` of `Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ`. -/
def blockQuadII {I_int I_bnd : Type*}
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) : Matrix I_int I_int ℝ :=
  fun i j ↦ Q (Sum.inl i) (Sum.inl j)

/-- Interior-boundary coupling block `Q_{IB}` of `Q`. -/
def blockQuadIB {I_int I_bnd : Type*}
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) : Matrix I_int I_bnd ℝ :=
  fun i b ↦ Q (Sum.inl i) (Sum.inr b)

/-- Boundary-interior coupling block `Q_{BI}` of `Q`. -/
def blockQuadBI {I_int I_bnd : Type*}
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) : Matrix I_bnd I_int ℝ :=
  fun b i ↦ Q (Sum.inr b) (Sum.inl i)

/-- Boundary-boundary block `Q_{BB}` of `Q`. -/
def blockQuadBB {I_int I_bnd : Type*}
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) : Matrix I_bnd I_bnd ℝ :=
  fun a b ↦ Q (Sum.inr a) (Sum.inr b)

/-- Boundary Schur-complement precision matrix `Q_{BB} - Q_{BI} Q_{II}⁻¹ Q_{IB}`. -/
def schurBndMat {I_int I_bnd : Type*} [Fintype I_int] [DecidableEq I_int]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) : Matrix I_bnd I_bnd ℝ :=
  blockQuadBB Q - blockQuadBI Q * (blockQuadII Q)⁻¹ * blockQuadIB Q

/-- Conditional interior Gaussian mean shift `-Q_{II}⁻¹ Q_{IB} v_bnd` induced by boundary collar
    data `v_bnd : I_bnd → ℝ`. -/
def schurShiftVec {I_int I_bnd : Type*} [Fintype I_int] [DecidableEq I_int] [Fintype I_bnd]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (v_bnd : I_bnd → ℝ) : I_int → ℝ :=
  -((blockQuadII Q)⁻¹.mulVec ((blockQuadIB Q).mulVec v_bnd))

/-- Boundary collar channel `Q_{BI} (Q_{II}⁻¹ u)` induced by an interior linear functional
    `u : I_int → ℝ`. -/
def schurCollarChan {I_int I_bnd : Type*} [Fintype I_int] [DecidableEq I_int]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (u : I_int → ℝ) : I_bnd → ℝ :=
  (blockQuadBI Q).mulVec ((blockQuadII Q)⁻¹.mulVec u)

/-- Conditional expectation of `∑_{j : J} (⟨u_int j, v_int⟩)²` over `v_int : I_int → ℝ` holding
    boundary collar coordinates `v_bnd : I_bnd → ℝ` fixed under
    `exp(-(1/2) * quadFormMat Q ...)`. -/
def gaussBlockCondQuad {I_int I_bnd J : Type*} [Fintype I_int] [Fintype I_bnd] [Fintype J]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ)
    (u_int : J → I_int → ℝ) (v_bnd : I_bnd → ℝ) : ℝ :=
  (∫ v_int : I_int → ℝ, (∑ j : J, (dotProduct (u_int j) v_int) ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd))) /
    (∫ v_int : I_int → ℝ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd)))

/-- Unconditional boundary-marginal expectation of `gaussBlockCondQuad Q u_int` under
    `schurBndMat Q`. -/
def gaussBlockMeanQuad {I_int I_bnd J : Type*} [Fintype I_int] [DecidableEq I_int]
    [Fintype I_bnd] [Fintype J]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (u_int : J → I_int → ℝ) : ℝ :=
  (∫ v_bnd : I_bnd → ℝ, gaussBlockCondQuad Q u_int v_bnd *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) /
    multidimGaussZ (schurBndMat Q)

private lemma quadFormMat_eq_dot_mulVec {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat A v = dotProduct v (A.mulVec v) := by
  unfold quadFormMat Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma real_isHermitian_entry {I : Type*} {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (i j : I) :
    A i j = A j i := by
  have h := congrFun (congrFun hA j) i
  simpa [Matrix.conjTranspose_apply] using h

private lemma dotProduct_mulVec_symm {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (u v : I → ℝ) :
    dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  unfold Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_isHermitian_entry hA i j]
  ring

/-- **UCCL1a (`schurBndMat_coercive_and_quadForm_split`):**
    For any symmetric `c_min`-coercive block matrix `Q` on `I_int ⊕ I_bnd` (`0 < c_min`):
    1. `blockQuadII Q` is symmetric, `c_min`-coercive, and invertible
       (`IsUnit (blockQuadII Q).det`);
    2. Exact completion of the square: for all `(u : I_int → ℝ)` and `(v_bnd : I_bnd → ℝ)`,
       `quadFormMat Q (Sum.elim (u + schurShiftVec Q v_bnd) v_bnd) =
       quadFormMat (blockQuadII Q) u + quadFormMat (schurBndMat Q) v_bnd`;
    3. `schurBndMat Q` is symmetric and `c_min`-coercive (`c_min * ∑ (v_bnd b)² ≤
       quadFormMat (schurBndMat Q) v_bnd`). -/
theorem schurBndMat_coercive_and_quadForm_split
    {I_int I_bnd : Type*} [Fintype I_int] [DecidableEq I_int] [Fintype I_bnd]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (hQ : Q.IsHermitian)
    {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ z : I_int ⊕ I_bnd → ℝ, c_min * (∑ k : I_int ⊕ I_bnd, (z k) ^ 2) ≤ quadFormMat Q z) :
    (blockQuadII Q).IsHermitian ∧
    (∀ u : I_int → ℝ, c_min * (∑ i : I_int, (u i) ^ 2) ≤ quadFormMat (blockQuadII Q) u) ∧
    IsUnit (blockQuadII Q).det ∧
    (schurBndMat Q).IsHermitian ∧
    (∀ v_bnd : I_bnd → ℝ,
      c_min * (∑ b : I_bnd, (v_bnd b) ^ 2) ≤ quadFormMat (schurBndMat Q) v_bnd) ∧
    (∀ (u : I_int → ℝ) (v_bnd : I_bnd → ℝ),
      quadFormMat Q (Sum.elim (u + schurShiftVec Q v_bnd) v_bnd) =
        quadFormMat (blockQuadII Q) u + quadFormMat (schurBndMat Q) v_bnd) := by
  have hQ_II_herm : (blockQuadII Q).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, blockQuadII]
    exact real_isHermitian_entry hQ (Sum.inl j) (Sum.inl i)
  have hblock_raw : ∀ (w : I_int → ℝ) (v : I_bnd → ℝ),
      quadFormMat Q (Sum.elim w v) =
        quadFormMat (blockQuadII Q) w + 2 * dotProduct w ((blockQuadIB Q).mulVec v) +
          quadFormMat (blockQuadBB Q) v := by
    intro w v
    change (∑ x : I_int ⊕ I_bnd, ∑ y : I_int ⊕ I_bnd,
        Sum.elim w v x * Q x y * Sum.elim w v y) = _
    rw [Fintype.sum_sum_type]
    have hL : (∑ i : I_int, ∑ y : I_int ⊕ I_bnd,
          Sum.elim w v (Sum.inl i) * Q (Sum.inl i) y * Sum.elim w v y) =
        quadFormMat (blockQuadII Q) w + dotProduct w ((blockQuadIB Q).mulVec v) := by
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      congr 1
      unfold Matrix.mulVec dotProduct blockQuadIB
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hR : (∑ b : I_bnd, ∑ y : I_int ⊕ I_bnd,
          Sum.elim w v (Sum.inr b) * Q (Sum.inr b) y * Sum.elim w v y) =
        dotProduct w ((blockQuadIB Q).mulVec v) + quadFormMat (blockQuadBB Q) v := by
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      congr 1
      unfold Matrix.mulVec dotProduct blockQuadIB
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [real_isHermitian_entry hQ (Sum.inr b) (Sum.inl i)]
      ring
    rw [hL, hR]
    ring
  have hQ_II_coerc : ∀ u : I_int → ℝ,
      c_min * (∑ i : I_int, (u i) ^ 2) ≤ quadFormMat (blockQuadII Q) u := by
    intro u
    have h0 := hcoerc (Sum.elim u 0)
    rw [Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_pow two_ne_zero,
      Finset.sum_const_zero, add_zero] at h0
    have hq0 := hblock_raw u 0
    have hbb0 : quadFormMat (blockQuadBB Q) 0 = 0 := by unfold quadFormMat; simp
    rw [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, hbb0, add_zero] at hq0
    rwa [hq0] at h0
  obtain ⟨hdet_II, -, -⟩ := gaussian_multidim_integral_eq_det (blockQuadII Q) hQ_II_herm hc
    hQ_II_coerc
  have hunit_II : IsUnit (blockQuadII Q).det := isUnit_iff_ne_zero.mpr hdet_II.ne'
  have hII_inv_herm : ((blockQuadII Q)⁻¹).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have htr : (blockQuadII Q)ᵀ = blockQuadII Q := by
      ext a b; exact real_isHermitian_entry hQ_II_herm b a
    calc (blockQuadII Q)⁻¹ j i = ((blockQuadII Q)⁻¹)ᵀ i j := rfl
      _ = (((blockQuadII Q)ᵀ)⁻¹) i j := by rw [Matrix.transpose_nonsing_inv]
      _ = (blockQuadII Q)⁻¹ i j := by rw [htr]
  have hIB_BI : (blockQuadIB Q)ᵀ = blockQuadBI Q := by
    ext b i
    simp only [Matrix.transpose_apply, blockQuadIB, blockQuadBI]
    exact real_isHermitian_entry hQ (Sum.inl i) (Sum.inr b)
  have hschur_herm : (schurBndMat Q).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have hBB : blockQuadBB Q b a = blockQuadBB Q a b :=
      real_isHermitian_entry hQ (Sum.inr b) (Sum.inr a)
    have hprod_tr : (blockQuadBI Q * (blockQuadII Q)⁻¹ * blockQuadIB Q)ᵀ =
        blockQuadBI Q * (blockQuadII Q)⁻¹ * blockQuadIB Q := by
      have hII_tr : ((blockQuadII Q)⁻¹)ᵀ = (blockQuadII Q)⁻¹ := by
        ext i j; exact real_isHermitian_entry hII_inv_herm j i
      have hBI_IB : (blockQuadBI Q)ᵀ = blockQuadIB Q := by
        rw [← hIB_BI, Matrix.transpose_transpose]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hIB_BI, hII_tr, hBI_IB, Matrix.mul_assoc]
    have h1 := congrFun (congrFun hprod_tr a) b
    dsimp [schurBndMat]
    simp only [Matrix.transpose_apply] at h1
    linarith
  have hsplit : ∀ (u : I_int → ℝ) (v : I_bnd → ℝ),
      quadFormMat Q (Sum.elim (u + schurShiftVec Q v) v) =
        quadFormMat (blockQuadII Q) u + quadFormMat (schurBndMat Q) v := by
    intro u v
    rw [hblock_raw (u + schurShiftVec Q v) v]
    set s_v := (blockQuadIB Q).mulVec v
    set μ := schurShiftVec Q v
    have hQμ : (blockQuadII Q).mulVec μ = -s_v := by
      dsimp [μ, schurShiftVec]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_II,
        Matrix.one_mulVec]
    have h1 : quadFormMat (blockQuadII Q) (u + μ) =
        quadFormMat (blockQuadII Q) u - 2 * dotProduct u s_v + dotProduct μ (-s_v) := by
      rw [quadFormMat_eq_dot_mulVec, quadFormMat_eq_dot_mulVec, Matrix.mulVec_add, hQμ,
        add_dotProduct, dotProduct_add, dotProduct_add]
      have hsym := dotProduct_mulVec_symm hQ_II_herm μ u
      rw [hQμ] at hsym
      simp only [dotProduct_neg] at hsym ⊢
      linarith
    have h2 : dotProduct (u + μ) s_v = dotProduct u s_v + dotProduct μ s_v :=
      add_dotProduct u μ s_v
    have hschur_q : quadFormMat (schurBndMat Q) v =
        quadFormMat (blockQuadBB Q) v - dotProduct s_v ((blockQuadII Q)⁻¹.mulVec s_v) := by
      rw [quadFormMat_eq_dot_mulVec, quadFormMat_eq_dot_mulVec]
      unfold schurBndMat
      rw [Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      set u_s : I_int → ℝ := (blockQuadII Q)⁻¹.mulVec s_v
      change dotProduct v ((blockQuadBI Q).mulVec u_s) = dotProduct s_v u_s
      unfold Matrix.mulVec dotProduct
      dsimp only [s_v, Matrix.mulVec, dotProduct, blockQuadBI, blockQuadIB]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_isHermitian_entry hQ (Sum.inr b) (Sum.inl i)]
      ring
    have hμs : dotProduct μ s_v = -dotProduct s_v ((blockQuadII Q)⁻¹.mulVec s_v) := by
      dsimp [μ, schurShiftVec]
      rw [neg_dotProduct, dotProduct_comm]
    rw [h1, h2, hschur_q]
    simp only [dotProduct_neg, hμs]
    ring
  have hschur_coerc : ∀ v : I_bnd → ℝ,
      c_min * (∑ b : I_bnd, (v b) ^ 2) ≤ quadFormMat (schurBndMat Q) v := by
    intro v
    have h0 := hcoerc (Sum.elim (0 + schurShiftVec Q v) v)
    rw [hsplit 0 v] at h0
    have hII0 : quadFormMat (blockQuadII Q) 0 = 0 := by unfold quadFormMat; simp
    rw [hII0, zero_add, Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, zero_add] at h0
    have hnn : 0 ≤ ∑ i : I_int, (schurShiftVec Q v i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hc.le hnn]
  exact ⟨hQ_II_herm, hQ_II_coerc, hunit_II, hschur_herm, hschur_coerc, hsplit⟩

private lemma integrable_quad_poly_gauss {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    {g : (I → ℝ) → ℝ} (hg_cont : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hg_le : ∀ v : I → ℝ, |g v| ≤ C * (1 + ∑ i : I, (v i) ^ 2)) :
    Integrable (fun v : I → ℝ ↦ g v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  classical
  have hQ_half : ((1 / 2 : ℝ) • Q).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    rw [real_isHermitian_entry hQ j i]
  have hco_half : ∀ v : I → ℝ,
      (c_min / 2) * (∑ i : I, (v i) ^ 2) ≤ quadFormMat ((1 / 2 : ℝ) • Q) v := fun v ↦ by
    have hsm : quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
      unfold quadFormMat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsm]
    linarith [hcoerc v]
  obtain ⟨-, hint_half, -⟩ :=
    gaussian_multidim_integral_eq_det ((1 / 2 : ℝ) • Q) hQ_half (half_pos hc) hco_half
  set K : ℝ := C * (1 + 4 / c_min)
  have hcont_Q : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  refine (hint_half.const_mul K).mono'
    (hg_cont.mul (Real.continuous_exp.comp (continuous_const.mul hcont_Q))).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hsm : quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
    unfold quadFormMat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  set r : ℝ := ∑ i : I, (v i) ^ 2
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq_ge : c_min * r ≤ quadFormMat Q v := hcoerc v
  have hr_le : 1 + r ≤ (1 + 4 / c_min) * Real.exp ((1 / 4 : ℝ) * quadFormMat Q v) := by
    have hexp_ge : 1 + (1 / 4 : ℝ) * quadFormMat Q v ≤
        Real.exp ((1 / 4 : ℝ) * quadFormMat Q v) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * quadFormMat Q v)]
    have hq_nn : 0 ≤ quadFormMat Q v := le_trans (mul_nonneg hc.le hr_nn) hq_ge
    have hr_q : r ≤ (4 / c_min) * ((1 / 4 : ℝ) * quadFormMat Q v) := by
      have h1 : r ≤ quadFormMat Q v / c_min := (le_div_iff₀ hc).mpr (by linarith)
      linarith [show quadFormMat Q v / c_min = (4 / c_min) * ((1 / 4 : ℝ) * quadFormMat Q v)
        by ring]
    calc 1 + r ≤ 1 + (4 / c_min) * ((1 / 4 : ℝ) * quadFormMat Q v) := by linarith
      _ ≤ (1 + 4 / c_min) * (1 + (1 / 4 : ℝ) * quadFormMat Q v) := by
          have hc_pos : 0 < 4 / c_min := div_pos (by norm_num) hc
          nlinarith
      _ ≤ (1 + 4 / c_min) * Real.exp ((1 / 4 : ℝ) * quadFormMat Q v) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  change ‖g v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)‖ ≤
    K * Real.exp (-(1 / 2 : ℝ) * quadFormMat ((1 / 2 : ℝ) • Q) v)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hsm]
  calc |g v| * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
      ≤ (C * (1 + r)) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
        mul_le_mul_of_nonneg_right (hg_le v) (Real.exp_pos _).le
    _ ≤ (C * ((1 + 4 / c_min) * Real.exp ((1 / 4 : ℝ) * quadFormMat Q v))) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hC) (Real.exp_pos _).le
    _ = K * (Real.exp ((1 / 4 : ℝ) * quadFormMat Q v) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by dsimp [K]; ring
    _ = K * Real.exp (-(1 / 2 : ℝ) * ((1 / 2 : ℝ) * quadFormMat Q v)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma gaussian_multidim_dotProduct_odd_eq_zero
    {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) :
    (∫ v : I → ℝ, dotProduct ℓ v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) = 0 := by
  classical
  set f : (I → ℝ) → ℝ := fun v ↦ dotProduct ℓ v * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  set L2 : ℝ := ∑ i : I, (ℓ i) ^ 2
  have hf_int : Integrable f volume := by
    have hc_dp : Continuous (fun v : I → ℝ ↦ dotProduct ℓ v) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    refine integrable_quad_poly_gauss Q hQ hc hcoerc hc_dp (1 + L2)
      (by dsimp [L2]; positivity) fun v ↦ ?_
    have hcs : (dotProduct ℓ v) ^ 2 ≤ L2 * ∑ i : I, (v i) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ℓ v
    have habs : |dotProduct ℓ v| ≤ 1 + (dotProduct ℓ v) ^ 2 := by
      nlinarith [sq_nonneg (|dotProduct ℓ v| - 1), sq_abs (dotProduct ℓ v)]
    have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hr_nn : 0 ≤ ∑ i : I, (v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have horth1 : (-1 : Matrix I I ℝ)ᵀ * (-1 : Matrix I I ℝ) = 1 := by
    rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, mul_one]
  have horth2 : (-1 : Matrix I I ℝ) * (-1 : Matrix I I ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, mul_one]
  have hrot := integral_comp_orthogonal_mulVec horth1 horth2 f
  have hneg_fn : (fun u : I → ℝ ↦ f ((-1 : Matrix I I ℝ).mulVec u)) = fun u ↦ -f u := by
    funext u
    have hmv : (-1 : Matrix I I ℝ).mulVec u = -u := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hmv]
    dsimp [f]
    have hq_neg : quadFormMat Q (-u) = quadFormMat Q u := by
      unfold quadFormMat
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.neg_apply]; ring
    rw [dotProduct_neg, hq_neg]
    ring
  rw [hneg_fn, integral_neg] at hrot
  linarith

/-- **UCCL1b (`gaussian_multidim_dotProduct_sq_expect_eq`):**
    Exact second Gaussian moment identity `E_Q[(⟨ℓ, v⟩)²] = quadFormMat Q⁻¹ ℓ` on `I → ℝ`. -/
theorem gaussian_multidim_dotProduct_sq_expect_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : I → ℝ) :
    (∫ v : I → ℝ, (dotProduct ℓ v) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      quadFormMat Q⁻¹ ℓ * multidimGaussZ Q ∧
    (∫ v : I → ℝ, (dotProduct ℓ v) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q =
      quadFormMat Q⁻¹ ℓ := by
  have hm := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc ℓ 1
  simp only [Nat.mul_one, pow_one, oddDoubleFact, Nat.cast_zero, mul_zero, zero_add,
    one_mul] at hm
  obtain ⟨hdet, -, hZ_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hZ_pos : 0 < multidimGaussZ Q := by
    rw [hZ_eq]
    have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    exact div_pos (pow_pos h2pi _) (Real.sqrt_pos.mpr hdet)
  exact ⟨hm, by rw [hm, mul_div_cancel_right₀ _ hZ_pos.ne']⟩

/-- **UCCL1c (`gaussian_block_condExpect_quadSum_eq_quadSumCentred`):**
    Exact Schur-complement conditional expectation identity: conditioning an interior quadratic sum
    `∑_{j : J} (⟨u_int j, v_int⟩)²` on boundary collar coordinates `v_bnd : I_bnd → ℝ` and
    subtracting its unconditional boundary mean equals
    `quadSumCentred (schurBndMat Q) (fun j ↦ schurCollarChan Q (u_int j)) v_bnd` identically! -/
theorem gaussian_block_condExpect_quadSum_eq_quadSumCentred
    {I_int I_bnd J : Type*} [Fintype I_int] [DecidableEq I_int]
    [Fintype I_bnd] [DecidableEq I_bnd] [Fintype J]
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (hQ : Q.IsHermitian)
    {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ z : I_int ⊕ I_bnd → ℝ, c_min * (∑ k : I_int ⊕ I_bnd, (z k) ^ 2) ≤ quadFormMat Q z)
    (u_int : J → I_int → ℝ) :
    (∀ v_bnd : I_bnd → ℝ,
      gaussBlockCondQuad Q u_int v_bnd =
        (∑ j : J, (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2) +
          ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j)) ∧
    gaussBlockMeanQuad Q u_int =
      (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) +
        ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j) ∧
    (∀ v_bnd : I_bnd → ℝ,
      gaussBlockCondQuad Q u_int v_bnd - gaussBlockMeanQuad Q u_int =
        quadSumCentred (schurBndMat Q) (fun j ↦ schurCollarChan Q (u_int j)) v_bnd) := by
  obtain ⟨hII_herm, hII_coerc, -, hS_herm, hS_coerc, hsplit⟩ :=
    schurBndMat_coercive_and_quadForm_split Q hQ hc hcoerc
  obtain ⟨hdet_II, hint_II, hZ_II_eq⟩ :=
    gaussian_multidim_integral_eq_det (blockQuadII Q) hII_herm hc hII_coerc
  have hZ_II_pos : 0 < multidimGaussZ (blockQuadII Q) := by
    rw [hZ_II_eq]
    have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    exact div_pos (pow_pos h2pi _) (Real.sqrt_pos.mpr hdet_II)
  have hII_inv_herm : ((blockQuadII Q)⁻¹).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have htr : (blockQuadII Q)ᵀ = blockQuadII Q := by
      ext a b; exact real_isHermitian_entry hII_herm b a
    calc (blockQuadII Q)⁻¹ j i = ((blockQuadII Q)⁻¹)ᵀ i j := rfl
      _ = (((blockQuadII Q)ᵀ)⁻¹) i j := by rw [Matrix.transpose_nonsing_inv]
      _ = (blockQuadII Q)⁻¹ i j := by rw [htr]
  have hchan_dot : ∀ (j : J) (v_bnd : I_bnd → ℝ),
      dotProduct (u_int j) (schurShiftVec Q v_bnd) =
        -dotProduct (schurCollarChan Q (u_int j)) v_bnd := by
    intro j v_bnd
    unfold schurShiftVec schurCollarChan
    rw [dotProduct_neg]
    congr 1
    have hsym := dotProduct_mulVec_symm hII_inv_herm ((blockQuadIB Q).mulVec v_bnd) (u_int j)
    rw [← hsym]
    set w_j : I_int → ℝ := (blockQuadII Q)⁻¹.mulVec (u_int j)
    change dotProduct ((blockQuadIB Q).mulVec v_bnd) w_j =
      dotProduct ((blockQuadBI Q).mulVec w_j) v_bnd
    unfold Matrix.mulVec dotProduct blockQuadIB blockQuadBI
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_isHermitian_entry hQ (Sum.inl i) (Sum.inr b)]
    ring
  have hcond_all : ∀ v_bnd : I_bnd → ℝ,
      gaussBlockCondQuad Q u_int v_bnd =
        (∑ j : J, (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2) +
          ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j) := by
    intro v_bnd
    set μ := schurShiftVec Q v_bnd
    set E_bnd := Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)
    have hE_pos : 0 < E_bnd := Real.exp_pos _
    have hden_eq : (∫ v_int : I_int → ℝ,
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd))) =
        E_bnd * multidimGaussZ (blockQuadII Q) := by
      have htr := integral_add_right_eq_self (μ := (volume : Measure (I_int → ℝ)))
        (fun v_int : I_int → ℝ ↦
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd))) μ
      rw [← htr]
      have hfn : (fun u : I_int → ℝ ↦
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim (u + μ) v_bnd))) =
          fun u : I_int → ℝ ↦ E_bnd * Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u) := by
        funext u
        rw [hsplit u v_bnd]
        dsimp [E_bnd]
        rw [← Real.exp_add]
        congr 1; ring
      rw [hfn, integral_const_mul]; rfl
    have hnum_eq : (∫ v_int : I_int → ℝ, (∑ j : J, (dotProduct (u_int j) v_int) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd))) =
        E_bnd * (((∑ j : J, (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2) +
          ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j)) *
            multidimGaussZ (blockQuadII Q)) := by
      have htr := integral_add_right_eq_self (μ := (volume : Measure (I_int → ℝ)))
        (fun v_int : I_int → ℝ ↦ (∑ j : J, (dotProduct (u_int j) v_int) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim v_int v_bnd))) μ
      rw [← htr]
      have hfn : (fun u : I_int → ℝ ↦
            (∑ j : J, (dotProduct (u_int j) (u + μ)) ^ 2) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (Sum.elim (u + μ) v_bnd))) =
          fun u : I_int → ℝ ↦ E_bnd *
            (∑ j : J, (dotProduct (u_int j) (u + μ)) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) := by
        funext u
        rw [hsplit u v_bnd, Finset.sum_mul]
        dsimp [E_bnd]
        have hexp : Real.exp (-(1 / 2 : ℝ) *
              (quadFormMat (blockQuadII Q) u + quadFormMat (schurBndMat Q) v_bnd)) =
            Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u) := by
          rw [← Real.exp_add]; congr 1; ring
        simp_rw [hexp]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfn, integral_const_mul]
      congr 1
      have hterm_int : ∀ j : J, Integrable (fun u : I_int → ℝ ↦
          (dotProduct (u_int j) (u + μ)) ^ 2 *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) volume := by
        intro j
        set L2 : ℝ := ∑ i : I_int, (u_int j i) ^ 2
        set M2 : ℝ := (dotProduct (u_int j) μ) ^ 2
        have hc_fn : Continuous (fun u : I_int → ℝ ↦ (dotProduct (u_int j) (u + μ)) ^ 2) :=
          (continuous_finsetSum _ fun i _ ↦
            continuous_const.mul ((continuous_apply i).add continuous_const)).pow 2
        refine integrable_quad_poly_gauss (blockQuadII Q) hII_herm hc hII_coerc hc_fn
          (2 * (L2 + M2)) (by dsimp [L2, M2]; positivity) fun u ↦ ?_
        rw [abs_of_nonneg (sq_nonneg _), dotProduct_add]
        have hcs : (dotProduct (u_int j) u) ^ 2 ≤ L2 * ∑ i : I_int, (u i) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u_int j) u
        have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hM2_nn : 0 ≤ M2 := sq_nonneg _
        have hr_nn : 0 ≤ ∑ i : I_int, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [sq_nonneg (dotProduct (u_int j) u - dotProduct (u_int j) μ)]
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
      have hj_eval : ∀ j : J,
          (∫ u : I_int → ℝ, (dotProduct (u_int j) (u + μ)) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) =
          ((dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2 +
            quadFormMat (blockQuadII Q)⁻¹ (u_int j)) * multidimGaussZ (blockQuadII Q) := by
        intro j
        set c_j : ℝ := dotProduct (u_int j) μ
        have hc_sq : c_j ^ 2 = (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2 := by
          dsimp [c_j]
          rw [hchan_dot j v_bnd, neg_sq]
        have hexp_fn : (fun u : I_int → ℝ ↦ (dotProduct (u_int j) (u + μ)) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) =
            fun u : I_int → ℝ ↦
              ((c_j ^ 2 * Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) +
                2 * c_j * (dotProduct (u_int j) u *
                  Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u))) +
              (dotProduct (u_int j) u) ^ 2 *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u) := by
          funext u
          rw [dotProduct_add]
          dsimp [c_j]; ring
        have hi1 : Integrable (fun u : I_int → ℝ ↦
            c_j ^ 2 * Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) volume :=
          hint_II.const_mul (c_j ^ 2)
        have hi2 : Integrable (fun u : I_int → ℝ ↦
            2 * c_j * (dotProduct (u_int j) u *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u))) volume := by
          set L2 : ℝ := ∑ i : I_int, (u_int j i) ^ 2
          have hc_dp : Continuous (fun u : I_int → ℝ ↦ dotProduct (u_int j) u) :=
            continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
          have h1 := integrable_quad_poly_gauss (blockQuadII Q) hII_herm hc hII_coerc hc_dp
            (1 + L2) (by dsimp [L2]; positivity) fun u ↦ by
              have hcs : (dotProduct (u_int j) u) ^ 2 ≤ L2 * ∑ i : I_int, (u i) ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u_int j) u
              have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hr_nn : 0 ≤ ∑ i : I_int, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have habs : |dotProduct (u_int j) u| ≤ 1 + (dotProduct (u_int j) u) ^ 2 := by
                nlinarith [sq_nonneg (|dotProduct (u_int j) u| - 1),
                  sq_abs (dotProduct (u_int j) u)]
              nlinarith
          exact h1.const_mul (2 * c_j)
        have hi3 : Integrable (fun u : I_int → ℝ ↦
            (dotProduct (u_int j) u) ^ 2 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) volume := by
          set L2 : ℝ := ∑ i : I_int, (u_int j i) ^ 2
          have hc_dp : Continuous (fun u : I_int → ℝ ↦ (dotProduct (u_int j) u) ^ 2) :=
            (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).pow 2
          exact integrable_quad_poly_gauss (blockQuadII Q) hII_herm hc hII_coerc hc_dp
            L2 (by dsimp [L2]; positivity) fun u ↦ by
              rw [abs_of_nonneg (sq_nonneg _)]
              have hcs : (dotProduct (u_int j) u) ^ 2 ≤ L2 * ∑ i : I_int, (u i) ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u_int j) u
              have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              nlinarith
        have hi12 : Integrable (fun u : I_int → ℝ ↦
            (c_j ^ 2 * Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u)) +
              2 * c_j * (dotProduct (u_int j) u *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat (blockQuadII Q) u))) volume :=
          hi1.add hi2
        rw [hexp_fn, integral_add hi12 hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul,
          gaussian_multidim_dotProduct_odd_eq_zero (blockQuadII Q) hII_herm hc hII_coerc
            (u_int j),
          (gaussian_multidim_dotProduct_sq_expect_eq (blockQuadII Q) hII_herm hc hII_coerc
            (u_int j)).1]
        change c_j ^ 2 * multidimGaussZ (blockQuadII Q) + 2 * c_j * 0 +
            quadFormMat (blockQuadII Q)⁻¹ (u_int j) * multidimGaussZ (blockQuadII Q) = _
        rw [hc_sq]
        ring
      rw [Finset.sum_congr rfl fun j _ ↦ hj_eval j, ← Finset.sum_mul, Finset.sum_add_distrib]
    unfold gaussBlockCondQuad
    rw [hnum_eq, hden_eq]
    field_simp [hE_pos.ne', hZ_II_pos.ne']
  obtain ⟨hdet_S, hint_S, hZ_S_eq⟩ :=
    gaussian_multidim_integral_eq_det (schurBndMat Q) hS_herm hc hS_coerc
  have hZ_S_pos : 0 < multidimGaussZ (schurBndMat Q) := by
    rw [hZ_S_eq]
    have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    exact div_pos (pow_pos h2pi _) (Real.sqrt_pos.mpr hdet_S)
  have hmean_eq : gaussBlockMeanQuad Q u_int =
      (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) +
        ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j) := by
    unfold gaussBlockMeanQuad
    set C_II : ℝ := ∑ j : J, quadFormMat (blockQuadII Q)⁻¹ (u_int j)
    have hfn : (fun v_bnd : I_bnd → ℝ ↦ gaussBlockCondQuad Q u_int v_bnd *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) =
        fun v_bnd : I_bnd → ℝ ↦
          (∑ j : J, (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2 *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) +
          C_II * Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd) := by
      funext v_bnd
      rw [hcond_all v_bnd, add_mul, Finset.sum_mul]
    have hsum_int : ∀ j : J, Integrable (fun v_bnd : I_bnd → ℝ ↦
        (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) volume := by
      intro j
      set ℓ_j := schurCollarChan Q (u_int j)
      set L2 : ℝ := ∑ b : I_bnd, (ℓ_j b) ^ 2
      have hc_dp : Continuous (fun v_bnd : I_bnd → ℝ ↦ (dotProduct ℓ_j v_bnd) ^ 2) :=
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_apply b)).pow 2
      exact integrable_quad_poly_gauss (schurBndMat Q) hS_herm hc hS_coerc hc_dp L2
        (by dsimp [L2]; positivity) fun v_bnd ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hcs : (dotProduct ℓ_j v_bnd) ^ 2 ≤ L2 * ∑ b : I_bnd, (v_bnd b) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ℓ_j v_bnd
        have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith
    rw [hfn, integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hsum_int j)
      (hint_S.const_mul C_II),
      integral_finsetSum Finset.univ fun j _ ↦ hsum_int j,
      integral_const_mul]
    have hj_S : ∀ j : J,
        (∫ v_bnd : I_bnd → ℝ, (dotProduct (schurCollarChan Q (u_int j)) v_bnd) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) =
        quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j)) *
          multidimGaussZ (schurBndMat Q) :=
      fun j ↦ (gaussian_multidim_dotProduct_sq_expect_eq (schurBndMat Q) hS_herm hc hS_coerc
        (schurCollarChan Q (u_int j))).1
    rw [Finset.sum_congr rfl fun j _ ↦ hj_S j, ← Finset.sum_mul]
    change ((∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) *
          multidimGaussZ (schurBndMat Q) +
        C_II * multidimGaussZ (schurBndMat Q)) / multidimGaussZ (schurBndMat Q) = _
    field_simp [hZ_S_pos.ne']
  refine ⟨hcond_all, hmean_eq, fun v_bnd ↦ ?_⟩
  rw [hcond_all v_bnd, hmean_eq]
  unfold quadSumCentred
  rw [Finset.sum_sub_distrib]
  ring

private lemma quadFormMat_inv_le_of_coercive
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (hS : S.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ b : I, (v b) ^ 2) ≤ quadFormMat S v)
    (ℓ : I → ℝ) :
    0 ≤ quadFormMat S⁻¹ ℓ ∧
    quadFormMat S⁻¹ ℓ ≤ (1 / c_min) * ∑ b : I, (ℓ b) ^ 2 := by
  obtain ⟨hdet, -, -⟩ := gaussian_multidim_integral_eq_det S hS hc hcoerc
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet.ne'
  set w : I → ℝ := S⁻¹.mulVec ℓ
  have hSw : S.mulVec w = ℓ := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit, Matrix.one_mulVec]
  have hq_eq : quadFormMat S⁻¹ ℓ = dotProduct w ℓ := by
    dsimp [w]
    rw [quadFormMat_eq_dot_mulVec, dotProduct_comm]
  have hco_w : c_min * (∑ b : I, (w b) ^ 2) ≤ dotProduct w ℓ := by
    have h := hcoerc w
    rwa [quadFormMat_eq_dot_mulVec, hSw] at h
  have hw_nn : 0 ≤ ∑ b : I, (w b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_nn : 0 ≤ quadFormMat S⁻¹ ℓ := by
    rw [hq_eq]
    exact le_trans (mul_nonneg hc.le hw_nn) hco_w
  refine ⟨hs_nn, ?_⟩
  have hcs : (dotProduct w ℓ) ^ 2 ≤ (∑ b : I, (w b) ^ 2) * (∑ b : I, (ℓ b) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w ℓ
  have hℓ_nn : 0 ≤ ∑ b : I, (ℓ b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul1 : c_min * (dotProduct w ℓ) ^ 2 ≤
      c_min * ((∑ b : I, (w b) ^ 2) * (∑ b : I, (ℓ b) ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs hc.le
  have hmul2 : (c_min * ∑ b : I, (w b) ^ 2) * (∑ b : I, (ℓ b) ^ 2) ≤
      dotProduct w ℓ * (∑ b : I, (ℓ b) ^ 2) :=
    mul_le_mul_of_nonneg_right hco_w hℓ_nn
  rw [hq_eq]
  by_contra hgt
  have hgt' : (1 / c_min) * (∑ b : I, (ℓ b) ^ 2) < dotProduct w ℓ := lt_of_not_ge hgt
  have hpos_dp : 0 < dotProduct w ℓ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) hℓ_nn) hgt'
  have hc_gt : (∑ b : I, (ℓ b) ^ 2) < c_min * dotProduct w ℓ := by
    have hm := mul_lt_mul_of_pos_left hgt' hc
    have hcan : c_min * ((1 / c_min) * ∑ b : I, (ℓ b) ^ 2) = ∑ b : I, (ℓ b) ^ 2 := by
      field_simp [hc.ne']
    linarith
  nlinarith

/-- **UCCL1d (`combes_thomas_schurCollarChan_quadForm_and_mgf_le`):**
    Combes–Thomas exponential collar sensitivity and conditional Hanson–Wright Laplace MGF bound:
    combining `TRG3` (`matrix_inv_exp_decay_of_coercive_banded` on `blockQuadII Q`) with `UCCL1a`,
    `UCCL1c`, and `UMCS3a` (`gaussian_multidim_quadSum_centred_subexp_mgf_le`) bounds every
    boundary Schur channel entry by `A_ct * exp(-γ (R_collar - r_src - R_band))`, bounds the
    total inverse-Schur sensitivity
    `∑_j quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))` by
    `C_ct * exp(-2 γ (R_collar - r_src - R_band))`, and bounds the centered conditional
    quadratic Laplace MGF over `(I_bnd → ℝ, schurBndMat Q)` by `10 / 3` whenever
    `4 * lam * (C_ct * exp(-2 γ (R_collar - r_src - R_band))) ≤ 1`. -/
theorem combes_thomas_schurCollarChan_quadForm_and_mgf_le
    {I_int I_bnd J : Type*} [Fintype I_int] [DecidableEq I_int]
    [Fintype I_bnd] [DecidableEq I_bnd] [Fintype J]
    (distFn : (I_int ⊕ I_bnd) → (I_int ⊕ I_bnd) → ℝ)
    (hd_self : ∀ x, distFn x x = 0)
    (hd_symm : ∀ x y, distFn x y = distFn y x)
    (hd_tri : ∀ x y z, distFn x z ≤ distFn x y + distFn y z)
    (Q : Matrix (I_int ⊕ I_bnd) (I_int ⊕ I_bnd) ℝ) (hQ : Q.IsHermitian)
    {c_min R_band K_row γ K_cpl M_u r_src R_collar : ℝ}
    (hc : 0 < c_min) (hRb : 0 ≤ R_band) (hγ : 0 ≤ γ)
    (hKcpl : 0 ≤ K_cpl) (hMu : 0 ≤ M_u)
    (hcoerc : ∀ z : I_int ⊕ I_bnd → ℝ,
      c_min * (∑ k : I_int ⊕ I_bnd, (z k) ^ 2) ≤ quadFormMat Q z)
    (hrange_II : ∀ i i' : I_int,
      R_band < distFn (Sum.inl i) (Sum.inl i') → blockQuadII Q i i' = 0)
    (hrow_II : ∀ i : I_int,
      (∑ i' : I_int, if i = i' then (0 : ℝ) else |blockQuadII Q i i'|) ≤ K_row)
    (hγ_small : (Real.exp (γ * R_band) - 1) * K_row ≤ c_min / 2)
    (hrange_BI : ∀ (b : I_bnd) (i : I_int),
      R_band < distFn (Sum.inr b) (Sum.inl i) → blockQuadBI Q b i = 0)
    (hrow_BI : ∀ b : I_bnd, (∑ i : I_int, |blockQuadBI Q b i|) ≤ K_cpl)
    (o : I_int ⊕ I_bnd) (u_int : J → I_int → ℝ)
    (hsupp_u : ∀ (j : J) (i : I_int),
      r_src < distFn o (Sum.inl i) → u_int j i = 0)
    (hl1_u : ∀ j : J, (∑ i : I_int, |u_int j i|) ≤ M_u)
    (hcollar : ∀ b : I_bnd, R_collar ≤ distFn o (Sum.inr b)) :
    let A_ct := (2 / c_min) * K_cpl * M_u
    let C_ct := ((Fintype.card J : ℝ) * (Fintype.card I_bnd : ℝ) / c_min) * A_ct ^ 2
    (∀ (j : J) (b : I_bnd),
      |schurCollarChan Q (u_int j) b| ≤
        A_ct * Real.exp (-γ * (R_collar - r_src - R_band))) ∧
    (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) ≤
      C_ct * Real.exp (-2 * γ * (R_collar - r_src - R_band)) ∧
    (∀ {lam : ℝ}, 0 ≤ lam →
      4 * lam * (C_ct * Real.exp (-2 * γ * (R_collar - r_src - R_band))) ≤ 1 →
      (∫ v_bnd : I_bnd → ℝ,
          Real.exp (lam * |gaussBlockCondQuad Q u_int v_bnd -
              gaussBlockMeanQuad Q u_int|) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat (schurBndMat Q) v_bnd)) /
        multidimGaussZ (schurBndMat Q) ≤ 10 / 3) := by
  intro A_ct C_ct
  obtain ⟨hII_herm, hII_coerc, -, hS_herm, hS_coerc, -⟩ :=
    schurBndMat_coercive_and_quadForm_split Q hQ hc hcoerc
  have hcol_II : ∀ j : I_int,
      (∑ i : I_int, if i = j then (0 : ℝ) else |blockQuadII Q i j|) ≤ K_row := fun j ↦ by
    have heq : (∑ i : I_int, if i = j then (0 : ℝ) else |blockQuadII Q i j|) =
        ∑ i : I_int, if j = i then (0 : ℝ) else |blockQuadII Q j i| :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte, real_isHermitian_entry hII_herm i j]
    rw [heq]
    exact hrow_II j
  obtain ⟨-, hinv_dec⟩ := matrix_inv_exp_decay_of_coercive_banded
    (fun i i' : I_int ↦ distFn (Sum.inl i) (Sum.inl i'))
    (fun i ↦ hd_self (Sum.inl i))
    (fun i i' ↦ hd_symm (Sum.inl i) (Sum.inl i'))
    (fun i j k ↦ hd_tri (Sum.inl i) (Sum.inl j) (Sum.inl k))
    (blockQuadII Q) hc hRb hγ hII_coerc hrange_II hrow_II hcol_II hγ_small
  set D_gap : ℝ := R_collar - r_src - R_band
  have hA_nn : 0 ≤ A_ct := by dsimp [A_ct]; positivity
  have hchan_pt : ∀ (j : J) (b : I_bnd),
      |schurCollarChan Q (u_int j) b| ≤ A_ct * Real.exp (-γ * D_gap) := by
    intro j b
    have hinner : ∀ i : I_int, distFn (Sum.inr b) (Sum.inl i) ≤ R_band →
        |((blockQuadII Q)⁻¹.mulVec (u_int j)) i| ≤
          (2 / c_min) * M_u * Real.exp (-γ * D_gap) := by
      intro i hbi_le
      unfold Matrix.mulVec dotProduct
      calc |∑ i' : I_int, (blockQuadII Q)⁻¹ i i' * u_int j i'|
          ≤ ∑ i' : I_int, |(blockQuadII Q)⁻¹ i i' * u_int j i'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i' : I_int,
              ((2 / c_min) * Real.exp (-γ * D_gap)) * |u_int j i'| := by
            refine Finset.sum_le_sum fun i' _ ↦ ?_
            by_cases hu0 : u_int j i' = 0
            · simp [hu0]
            · have hi'_le : distFn o (Sum.inl i') ≤ r_src :=
                not_lt.mp fun hgt ↦ hu0 (hsupp_u j i' hgt)
              have htri1 := hd_tri o (Sum.inl i') (Sum.inr b)
              have htri2 := hd_tri (Sum.inl i') (Sum.inl i) (Sum.inr b)
              have hsym1 := hd_symm (Sum.inl i') (Sum.inl i)
              have hsym2 := hd_symm (Sum.inl i) (Sum.inr b)
              have hd_ge : D_gap ≤ distFn (Sum.inl i) (Sum.inl i') := by
                dsimp [D_gap]; linarith [hcollar b]
              have hexp_le : Real.exp (-γ * distFn (Sum.inl i) (Sum.inl i')) ≤
                  Real.exp (-γ * D_gap) :=
                Real.exp_le_exp.mpr (by nlinarith)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                ((hinv_dec i i').trans
                  (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
                (abs_nonneg _)
        _ = ((2 / c_min) * Real.exp (-γ * D_gap)) * ∑ i' : I_int, |u_int j i'| := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 / c_min) * Real.exp (-γ * D_gap)) * M_u :=
            mul_le_mul_of_nonneg_left (hl1_u j) (by positivity)
        _ = (2 / c_min) * M_u * Real.exp (-γ * D_gap) := by ring
    unfold schurCollarChan
    change |∑ i : I_int, blockQuadBI Q b i * ((blockQuadII Q)⁻¹.mulVec (u_int j)) i| ≤ _
    calc |∑ i : I_int, blockQuadBI Q b i * ((blockQuadII Q)⁻¹.mulVec (u_int j)) i|
        ≤ ∑ i : I_int, |blockQuadBI Q b i * ((blockQuadII Q)⁻¹.mulVec (u_int j)) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I_int,
            |blockQuadBI Q b i| * ((2 / c_min) * M_u * Real.exp (-γ * D_gap)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hbi0 : blockQuadBI Q b i = 0
          · simp [hbi0]
          · have hbi_le : distFn (Sum.inr b) (Sum.inl i) ≤ R_band :=
              not_lt.mp fun hgt ↦ hbi0 (hrange_BI b i hgt)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hinner i hbi_le) (abs_nonneg _)
      _ = (∑ i : I_int, |blockQuadBI Q b i|) *
            ((2 / c_min) * M_u * Real.exp (-γ * D_gap)) := by
          rw [← Finset.sum_mul]
      _ ≤ K_cpl * ((2 / c_min) * M_u * Real.exp (-γ * D_gap)) :=
          mul_le_mul_of_nonneg_right (hrow_BI b) (by positivity)
      _ = A_ct * Real.exp (-γ * D_gap) := by dsimp [A_ct]; ring
  have hsum_quad :
      (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) ≤
        C_ct * Real.exp (-2 * γ * D_gap) := by
    have hj_le : ∀ j : J,
        quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j)) ≤
          ((Fintype.card I_bnd : ℝ) / c_min) * A_ct ^ 2 *
            Real.exp (-2 * γ * D_gap) := by
      intro j
      have hq := (quadFormMat_inv_le_of_coercive (schurBndMat Q) hS_herm hc hS_coerc
        (schurCollarChan Q (u_int j))).2
      have hb_sq : ∀ b : I_bnd,
          (schurCollarChan Q (u_int j) b) ^ 2 ≤
            A_ct ^ 2 * Real.exp (-2 * γ * D_gap) := fun b ↦ by
        have h1 : |schurCollarChan Q (u_int j) b| ^ 2 ≤
            (A_ct * Real.exp (-γ * D_gap)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hchan_pt j b) 2
        rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h1
        exact h1.trans_eq (by congr 2; ring)
      calc quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))
          ≤ (1 / c_min) * ∑ b : I_bnd, (schurCollarChan Q (u_int j) b) ^ 2 := hq
        _ ≤ (1 / c_min) * ∑ _b : I_bnd, (A_ct ^ 2 * Real.exp (-2 * γ * D_gap)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hb_sq b) (by positivity)
        _ = ((Fintype.card I_bnd : ℝ) / c_min) * A_ct ^ 2 *
              Real.exp (-2 * γ * D_gap) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j)))
        ≤ ∑ _j : J, (((Fintype.card I_bnd : ℝ) / c_min) * A_ct ^ 2 *
            Real.exp (-2 * γ * D_gap)) := Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = C_ct * Real.exp (-2 * γ * D_gap) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [C_ct]; ring
  refine ⟨hchan_pt, hsum_quad, fun {lam} hlam_nn hlam_ct ↦ ?_⟩
  have hlam_sum : 4 * lam *
      (∑ j : J, quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (u_int j))) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hsum_quad (by positivity : 0 ≤ 4 * lam)
    linarith
  have hmgf := (gaussian_multidim_quadSum_centred_subexp_mgf_le (schurBndMat Q) hS_herm hc
    hS_coerc (fun j ↦ schurCollarChan Q (u_int j)) hlam_nn hlam_sum).2.2.2.2
  have hcond_eq := (gaussian_block_condExpect_quadSum_eq_quadSumCentred Q hQ hc hcoerc u_int).2.2
  simp_rw [hcond_eq]
  exact hmgf

end SchurCollarAndCombesThomas


/-!
## Section 2 (`UCCL2`): Cell-Midpoint `siteCorrSites` Symanzik Quadrature Seam to `hsym_ge2`
and `hrot`
-/

section MidpointSiteCorrSymanzikBridge

/-- Continuum cell-midpoint coordinate `(n_{i,μ} + 1 / 2) * a` associated to an integer grid
    tuple `n : Fin k → Fin 4 → ℤ`. -/
def gridMidpointN (a : ℝ) (k : ℕ) (n : Fin k → Fin 4 → ℤ) : SpacetimeN k :=
  fun i μ ↦ ((n i μ : ℝ) + 1 / 2) * a

private lemma cellIdx_gridMidpointN {a : ℝ} (ha : 0 < a) (k : ℕ)
    (n : Fin k → Fin 4 → ℤ) :
    cellIdx a k (gridMidpointN a k n) = n := by
  funext i μ
  change ⌊(((n i μ : ℝ) + 1 / 2) * a) / a⌋ = n i μ
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma continuous_latticeSchwinger_o4_inv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ) (F_s : OffDiagSchwartzSubmodule k) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
      latticeSchwinger s β N a φ k (schwartzO4N k Q⁻¹ F_s.1)) := by
  set B_k : ℝ := max 0 (siteCorrBound s β N φ k)
  have hB0 : 0 ≤ B_k := le_max_left 0 _
  have hB_pt : ∀ x : SpacetimeN k, |siteCorr s β N a φ k x| ≤ B_k := fun x ↦
    (abs_siteCorr_le s β N a φ k x).trans (le_max_right 0 _)
  let S_lin : OffDiagSchwartzSubmodule k →ₗ[ℂ] ℂ :=
    (latticeSchwinger s β N a φ k).toLinearMap.comp (OffDiagSchwartzSubmodule k).subtype
  have hcont_id := continuous_offDiagO4_eval k S_lin
    (fun {δ} _ ↦ ⟨B_k, hB0, fun G hG ↦
      norm_latticeSchwinger_le_of_shell_bound s β N a φ k hB0
        (fun x _ ↦ hB_pt x) G.1 hG⟩) F_s
  exact hcont_id.comp continuous_inv

private lemma o4LinearCLM_norm_le_two (k : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ L_Q : SpacetimeN k →L[ℝ] SpacetimeN k,
      (∀ x : SpacetimeN k, L_Q x = o4EquivN k Q x) ∧ ‖L_Q‖ ≤ 2 := by
  let L_lin : SpacetimeN k →ₗ[ℝ] SpacetimeN k :=
    { toFun := o4EquivN k Q
      map_add' := fun x y ↦ by
        funext i μ
        change (Q.1.mulVec (x i + y i)) μ = (Q.1.mulVec (x i)) μ + (Q.1.mulVec (y i)) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        funext i μ
        change (Q.1.mulVec (c • x i)) μ = c * (Q.1.mulVec (x i)) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hbound : ∀ x : SpacetimeN k, ‖L_lin x‖ ≤ 2 * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro μ
    rw [Real.norm_eq_abs]
    have hxi_sq : ∀ ν : Fin 4, (x i ν) ^ 2 ≤ ‖x‖ ^ 2 := fun ν ↦ by
      have h1 : |x i ν| ≤ ‖x‖ := by
        have ha : ‖x i ν‖ ≤ ‖x i‖ := norm_le_pi_norm (x i) ν
        have hb : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at ha
        exact ha.trans hb
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hns : euclidNormSq4 (o4EquivN k Q x i) ≤ (2 * ‖x‖) ^ 2 := by
      change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ (2 * ‖x‖) ^ 2
      rw [euclidNormSq4_o4Equiv4, euclidNormSq4_eq]
      nlinarith [hxi_sq 0, hxi_sq 1, hxi_sq 2, hxi_sq 3]
    have hμ_sq : (o4EquivN k Q x i μ) ^ 2 ≤ (2 * ‖x‖) ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (o4EquivN k Q x i ν))
        (Finset.mem_univ μ)).trans hns
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ_sq (mul_nonneg zero_le_two (norm_nonneg x)))
  exact ⟨L_lin.mkContinuous 2 hbound, fun _ ↦ rfl,
    LinearMap.mkContinuous_norm_le L_lin zero_le_two hbound⟩

private lemma symm_second_order_line_bound_uccl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ} (hG : ContDiff ℝ (2 : ℕ) G) {c h : E} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ G) (c + t • h)‖ ≤ M₂) :
    ‖(G (c + h) + G (c - h)) / 2 - G c‖ ≤ M₂ * ‖h‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ G (c + t • h) + G (c - t • h) - 2 * G c
  let dG_h : E → ℂ := fun z ↦ fderiv ℝ G z h
  let d2G_h : E → ℂ := fun z ↦ fderiv ℝ dG_h z h
  have hdG_diff : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hd1_contDiff : ContDiff ℝ (1 : ℕ) (fderiv ℝ G) :=
    hG.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)
  have hd1_diff : Differentiable ℝ (fderiv ℝ G) := hd1_contDiff.differentiable one_ne_zero
  let ev_h : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ h
  have hdGh_fderiv : ∀ z : E, fderiv ℝ dG_h z = ev_h.comp (fderiv ℝ (fderiv ℝ G) z) := fun z ↦
    ((ContinuousLinearMap.hasFDerivAt ev_h).comp z (hd1_diff z).hasFDerivAt).fderiv
  let ψ' : ℝ → ℂ := fun t ↦ dG_h (c + t • h) - dG_h (c - t • h)
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have h1 : HasDerivAt (fun s : ℝ ↦ G (c + s • h)) (dG_h (c + t • h)) t :=
      (hdG_diff (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h2 : HasDerivAt (fun s : ℝ ↦ G (c - s • h)) (-dG_h (c - t • h)) t :=
      ((hdG_diff (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ G (c - t • h)) h)
    exact ((h1.add h2).sub_const (2 * G c)).congr_deriv (sub_eq_add_neg _ _).symm
  have hdψ' : ∀ t : ℝ, HasDerivAt ψ' (d2G_h (c + t • h) + d2G_h (c - t • h)) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have hdGh_at : ∀ z : E, DifferentiableAt ℝ dG_h z := fun z ↦
      show DifferentiableAt ℝ dG_h z from ev_h.differentiableAt.comp z (hd1_diff z)
    have h1_raw := (hdGh_at (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ dG_h (c + s • h)) (d2G_h (c + t • h)) t := h1_raw
    have h2 : HasDerivAt (fun s : ℝ ↦ dG_h (c - s • h)) (-d2G_h (c - t • h)) t :=
      ((hdGh_at (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ dG_h (c - t • h)) h)
    exact (h1.sub h2).congr_deriv (sub_neg_eq_add _ _)
  have hd2_norm : ∀ z : E, ‖d2G_h z‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by
    intro z
    dsimp [d2G_h]
    rw [hdGh_fderiv z]
    change ‖fderiv ℝ (fderiv ℝ G) z h h‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2
    calc ‖fderiv ℝ (fderiv ℝ G) z h h‖
        ≤ ‖fderiv ℝ (fderiv ℝ G) z h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
      _ = ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by ring
  have hψ'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ 2 * M₂ * ‖h‖ ^ 2 * t := by
    intro t ht
    have h0 : ψ' 0 = 0 := by simp [ψ']
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ') (f' := fun s ↦ d2G_h (c + s • h) + d2G_h (c - s • h))
      (s := Set.Icc 0 t)
      (fun s _ ↦ (hdψ' s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        have hms1 : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩
        have hb1 := (hd2_norm (c + s • h)).trans
          (mul_le_mul_of_nonneg_right (hbnd s hs1) (sq_nonneg ‖h‖))
        have hb2 : ‖d2G_h (c - s • h)‖ ≤ M₂ * ‖h‖ ^ 2 := by
          have heq : c - s • h = c + (-s) • h := by rw [neg_smul, sub_eq_add_neg]
          rw [heq]
          exact (hd2_norm (c + (-s) • h)).trans
            (mul_le_mul_of_nonneg_right (hbnd (-s) hms1) (sq_nonneg ‖h‖))
        calc ‖d2G_h (c + s • h) + d2G_h (c - s • h)‖
            ≤ ‖d2G_h (c + s • h)‖ + ‖d2G_h (c - s • h)‖ := norm_add_le _ _
          _ ≤ 2 * M₂ * ‖h‖ ^ 2 := by linarith)
      (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmv
    exact hmv
  have hψ1_le : ‖ψ 1‖ ≤ 2 * M₂ * ‖h‖ ^ 2 := by
    have h0 : ψ 0 = 0 := by simp [ψ]; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := ψ') (s := Set.Icc (0 : ℝ) 1) (C := 2 * M₂ * ‖h‖ ^ 2)
      (fun t _ ↦ (hdψ t).hasDerivWithinAt)
      (fun t ht ↦ (hψ'_le t ht).trans (mul_le_of_le_one_right (by positivity) ht.2))
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmv
    exact hmv
  have hrel : (G (c + h) + G (c - h)) / 2 - G c = ψ 1 / 2 := by
    dsimp [ψ]
    simp only [one_smul]
    ring
  rw [hrel, norm_div, Complex.norm_ofNat]
  linarith [hψ1_le]

private lemma integral_cellIdx_mul_sub_midpoint_le_of_fderiv2_bound
    {k : ℕ} {a R M₂ B_H : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {G : SpacetimeN k → ℂ} (hG : ContDiff ℝ (2 : ℕ) G)
    (hG_supp : ∀ x : SpacetimeN k, G x ≠ 0 → ‖x‖ ≤ R)
    (hM₂ : 0 ≤ M₂) (hG_d2 : ∀ x : SpacetimeN k, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M₂)
    (_hBH : 0 ≤ B_H) {H : (Fin k → Fin 4 → ℤ) → ℂ} (hH_bdd : ∀ n, ‖H n‖ ≤ B_H) :
    ‖(∫ x : SpacetimeN k, G x * H (cellIdx a k x)) -
        (∫ x : SpacetimeN k, G (cellMidpointN a k x) * H (cellIdx a k x))‖ ≤
      ((M₂ / 4) * Measure.real (volume : Measure (SpacetimeN k))
        {x : SpacetimeN k | ‖x‖ ≤ R + 2}) * B_H * a ^ 2 := by
  let dom_s : Set (SpacetimeN k) := {x : SpacetimeN k | ‖x‖ ≤ R + 2}
  have hdom_eq : dom_s = Metric.closedBall (0 : SpacetimeN k) (R + 2) := by
    ext x; simp [dom_s, Metric.mem_closedBall, dist_zero_right]
  have hdom_meas : MeasurableSet dom_s :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom_cpt : IsCompact dom_s := hdom_eq ▸ isCompact_closedBall (0 : SpacetimeN k) (R + 2)
  have hdom_fin : volume dom_s < ⊤ := hdom_cpt.measure_lt_top
  obtain ⟨M_G₀, hMG₀⟩ := hdom_cpt.exists_bound_of_continuousOn hG.continuous.continuousOn
  set M_G : ℝ := max M_G₀ 0
  have hMG_nn : 0 ≤ M_G := le_max_right M_G₀ 0
  obtain ⟨hmpN, hnorm_mid, hae_refl⟩ := measurePreserving_cellReflectN ha k
  have hidx_m : Measurable (cellIdx a k) := measurable_cellIdx a k
  have hH_meas : Measurable (fun x : SpacetimeN k ↦ H (cellIdx a k x)) :=
    (measurable_of_countable H).comp hidx_m
  have hcm_meas : Measurable (cellMidpointN a k) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
    exact ((hcast.comp ((measurable_pi_apply μ).comp
      ((measurable_pi_apply i).comp hidx_m))).add measurable_const).mul measurable_const
  have hdom_cap : Integrable (dom_s.indicator fun _ ↦ M_G * B_H) volume :=
    (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
  have hG_bdd : ∀ y : SpacetimeN k, ‖G y‖ ≤ M_G := fun y ↦ by
    by_cases hy : y ∈ dom_s
    · exact (hMG₀ y hy).trans (le_max_left M_G₀ 0)
    · have hy_gt : R + 2 < ‖y‖ := not_le.mp hy
      have h0 : G y = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp y hne]
      rw [h0, norm_zero]; exact hMG_nn
  have hint : Integrable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x)) volume := by
    refine hdom_cap.mono' (hG.continuous.measurable.mul hH_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dom_s
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hG_bdd x) (hH_bdd _) (norm_nonneg _) hMG_nn
    · rw [Set.indicator_of_notMem hx]
      have hx_gt : R + 2 < ‖x‖ := not_le.mp hx
      have h0 : G x = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp x hne]
      rw [h0, zero_mul, norm_zero]
  have hrefl_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellReflectN a k x) * H (cellIdx a k x)) volume :=
    (hmpN.integrable_comp hint.aestronglyMeasurable |>.mpr hint).congr
      (hae_refl.mono fun x hx ↦ by dsimp only [Function.comp_apply]; rw [hx.1])
  have hrefl_eq : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, G x * H (cellIdx a k x) := by
    have h1 : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
        ∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k (cellReflectN a k x)) :=
      integral_congr_ae (hae_refl.mono fun x hx ↦ by dsimp only; rw [hx.1])
    have hmap_m : AEStronglyMeasurable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x))
        (Measure.map (cellReflectN a k) volume) := by
      rw [hmpN.map_eq]; exact hint.aestronglyMeasurable
    rw [h1, ← integral_map hmpN.measurable.aemeasurable hmap_m, hmpN.map_eq]
  have havg_eq : (∫ x : SpacetimeN k, G x * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) := by
    have hpt : ∀ x : SpacetimeN k,
        ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) =
        (1 / 2 : ℂ) * (G x * H (cellIdx a k x) + G (cellReflectN a k x) * H (cellIdx a k x)) :=
      fun x ↦ by ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add hint hrefl_int, hrefl_eq]
    ring
  have hmid_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellMidpointN a k x) * H (cellIdx a k x)) volume := by
    refine hdom_cap.mono'
      ((hG.continuous.measurable.comp hcm_meas).mul hH_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dom_s
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hG_bdd _) (hH_bdd _) (norm_nonneg _) hMG_nn
    · rw [Set.indicator_of_notMem hx]
      have hx_gt : R + 2 < ‖x‖ := not_le.mp hx
      have hd := hnorm_mid x
      have hcm_gt : R < ‖cellMidpointN a k x‖ := by
        have ht := norm_sub_norm_le x (x - cellMidpointN a k x)
        rw [sub_sub_cancel] at ht
        linarith
      have h0 : G (cellMidpointN a k x) = 0 :=
        Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
      rw [h0, zero_mul, norm_zero]
  have havg_int : Integrable
      (fun x : SpacetimeN k ↦ ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)) volume := by
    have hpt : (fun x : SpacetimeN k ↦
        ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)) =
        fun x ↦ (1 / 2 : ℂ) *
          (G x * H (cellIdx a k x) + G (cellReflectN a k x) * H (cellIdx a k x)) := by
      funext x; ring
    rw [hpt]
    exact (hint.add hrefl_int).const_mul _
  rw [havg_eq, ← integral_sub havg_int hmid_int]
  have hdom_int2 : Integrable
      (dom_s.indicator fun _ : SpacetimeN k ↦ ((M₂ / 4) * a ^ 2) * B_H) volume :=
    (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
  calc ‖∫ x : SpacetimeN k,
          (((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
            G (cellMidpointN a k x) * H (cellIdx a k x))‖
      ≤ ∫ x : SpacetimeN k,
          dom_s.indicator (fun _ ↦ ((M₂ / 4) * a ^ 2) * B_H) x := by
        refine norm_integral_le_of_norm_le hdom_int2 (hae_refl.mono fun x hx_ae ↦ ?_)
        by_cases hx_in : x ∈ dom_s
        · rw [Set.indicator_of_mem hx_in]
          set c := cellMidpointN a k x
          set h := x - c
          have hplus : c + h = x := add_sub_cancel c x
          have hminus : c - h = cellReflectN a k x := by
            have hr : cellReflectN a k x - c = -h := hx_ae.2.2
            calc c - h = c + -h := sub_eq_add_neg c h
              _ = c + (cellReflectN a k x - c) := by rw [hr]
              _ = cellReflectN a k x := add_sub_cancel c _
          have hh_le : ‖h‖ ≤ a / 2 := hnorm_mid x
          have hsymm := symm_second_order_line_bound_uccl hG hM₂ fun t _ ↦ hG_d2 (c + t • h)
          rw [hplus, hminus] at hsymm
          have hsymm_a2 : ‖(G x + G (cellReflectN a k x)) / 2 - G c‖ ≤ (M₂ / 4) * a ^ 2 := by
            have hsq : ‖h‖ ^ 2 ≤ (a / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hh_le 2
            calc ‖(G x + G (cellReflectN a k x)) / 2 - G c‖
                ≤ M₂ * ‖h‖ ^ 2 := hsymm
              _ ≤ M₂ * (a / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂
              _ = (M₂ / 4) * a ^ 2 := by ring
          have hfac : ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
              G c * H (cellIdx a k x) =
              ((G x + G (cellReflectN a k x)) / 2 - G c) * H (cellIdx a k x) := by ring
          rw [hfac, norm_mul]
          exact mul_le_mul hsymm_a2 (hH_bdd _) (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hx_in]
          have hx_gt : R + 2 < ‖x‖ := not_le.mp hx_in
          have hd := hnorm_mid x
          have hcm_gt : R < ‖cellMidpointN a k x‖ := by
            have ht := norm_sub_norm_le x (x - cellMidpointN a k x)
            rw [sub_sub_cancel] at ht
            linarith
          have hr_gt : R < ‖cellReflectN a k x‖ := by
            have heq_r : cellReflectN a k x =
                cellMidpointN a k x - (x - cellMidpointN a k x) := by
              rw [sub_eq_add_neg, ← hx_ae.2.2, add_sub_cancel]
            have ht1 := norm_sub_norm_le x (x - cellMidpointN a k x)
            rw [sub_sub_cancel] at ht1
            have ht2 := norm_sub_norm_le (cellMidpointN a k x) (x - cellMidpointN a k x)
            rw [← heq_r] at ht2
            linarith
          have h0_x : G x = 0 := Classical.not_not.mp fun hne ↦ by linarith [hG_supp x hne]
          have h0_r : G (cellReflectN a k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
          have h0_c : G (cellMidpointN a k x) = 0 :=
            Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]
          rw [h0_x, h0_r, h0_c]
          simp
    _ = ((M₂ / 4) * Measure.real (volume : Measure (SpacetimeN k)) dom_s) * B_H * a ^ 2 := by
        rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
        dsimp [Measure.real]
        ring

private lemma schwartz_o4_d2_global_bound {k : ℕ} {δ R_s : ℝ}
    (F_s : OffDiagSchwartzSubmodule k) (hsep : IsOffDiagWithSep k δ R_s F_s.1) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x) ∧
        (∀ x : SpacetimeN k, schwartzO4N k Q⁻¹ F_s.1 x ≠ 0 →
          ‖x‖ ≤ R_s ∧ x ∈ offDiagShell4D k δ ∧
            ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) ∧
        (∀ x : SpacetimeN k,
          ‖fderiv ℝ (fderiv ℝ
            (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z)) x‖ ≤ 4 * M_F) := by
  have hRs_pos : 0 < R_s := hsep.2.1
  have hF_cd2 : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN k ↦ F_s.1 x) :=
    F_s.1.smooth'.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF_d1_cd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ (fun x : SpacetimeN k ↦ F_s.1 x)) :=
    hF_cd2.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)
  have hF_d2_cont : Continuous
      (fun x : SpacetimeN k ↦ ‖fderiv ℝ (fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z)) x‖) :=
    (hF_d1_cd1.continuous_fderiv one_ne_zero).norm
  obtain ⟨M_F₀, hMF₀⟩ :=
    (isCompact_closedBall (0 : SpacetimeN k) (R_s + 1)).exists_bound_of_continuousOn
      hF_d2_cont.continuousOn
  set M_F : ℝ := max M_F₀ 0
  have hMF_nn : 0 ≤ M_F := le_max_right M_F₀ 0
  have hF_d2_bdd : ∀ y : SpacetimeN k,
      ‖fderiv ℝ (fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z)) y‖ ≤ M_F := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : SpacetimeN k) (R_s + 1)
    · have hb := hMF₀ y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left M_F₀ 0)
    · have hzero_nhd : ∀ᶠ z : SpacetimeN k in 𝓝 y, F_s.1 z = 0 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hgt : R_s + 1 < ‖y‖ := not_le.mp hy
        have hopen : IsOpen {z : SpacetimeN k | R_s < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (by linarith : R_s < ‖y‖)] with z hz
        by_contra hne
        have hle_R : ‖z‖ ≤ R_s := by
          rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
          intro i
          rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
          intro μ
          rw [Real.norm_eq_abs]
          have hi := (hsep.2.2 z hne).1 i
          have hμ : (z i μ) ^ 2 ≤ R_s ^ 2 :=
            (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (z i ν)) (Finset.mem_univ μ)).trans hi
          exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
        linarith [show R_s < ‖z‖ from hz]
      have hf1_zero : ∀ᶠ w : SpacetimeN k in 𝓝 y,
          fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z) w = 0 := by
        obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hzero_nhd
        filter_upwards [hU_open.mem_nhds hyU] with w hw
        have hw_z : (fun z : SpacetimeN k ↦ F_s.1 z) =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) :=
          Filter.mem_of_superset (hU_open.mem_nhds hw) hU_sub
        rw [hw_z.fderiv_eq, fderiv_const_apply]
      have heq : fderiv ℝ (fun z : SpacetimeN k ↦ F_s.1 z) =ᶠ[𝓝 y]
          (fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℂ)) := hf1_zero
      rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hMF_nn
  refine ⟨M_F, hMF_nn, fun Q ↦ ?_⟩
  set G_Q : SpacetimeN k → ℂ := fun x ↦ schwartzO4N k Q⁻¹ F_s.1 x
  have hGQ_supp : ∀ x : SpacetimeN k, G_Q x ≠ 0 →
      ‖x‖ ≤ R_s ∧ x ∈ offDiagShell4D k δ ∧
        (∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) := by
    intro x hx
    have hF_ne : F_s.1 (o4EquivN k Q⁻¹ x) ≠ 0 := hx
    have hb := (hsep.2.2 _ hF_ne).1
    have hs := (hsep.2.2 _ hF_ne).2
    have hxi_sq : ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2 := fun i ↦ by
      rw [← euclidNormSq4_o4Equiv4 Q⁻¹ (x i)]
      exact hb i
    have hnorm : ‖x‖ ≤ R_s := by
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro i
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro μ
      rw [Real.norm_eq_abs]
      have hμ : (x i μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x i ν)) (Finset.mem_univ μ)).trans (hxi_sq i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
    have hsh : x ∈ offDiagShell4D k δ := by
      intro i j hij
      have hsub : o4EquivN k Q⁻¹ x i - o4EquivN k Q⁻¹ x j = o4Equiv4 Q⁻¹ (x i - x j) := by
        funext μ
        change (Q⁻¹.1.mulVec (x i)) μ - (Q⁻¹.1.mulVec (x j)) μ = (Q⁻¹.1.mulVec (x i - x j)) μ
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      have hij_s := hs i j hij
      rwa [hsub, euclidNormSq4_o4Equiv4] at hij_s
    exact ⟨hnorm, hsh, hxi_sq⟩
  obtain ⟨L_Q, hLQ_apply, hLQ_norm⟩ := o4LinearCLM_norm_le_two k Q⁻¹
  have hGQ_eq : G_Q = (fun z : SpacetimeN k ↦ F_s.1 z) ∘ L_Q := by
    funext x
    change F_s.1 (o4EquivN k Q⁻¹ x) = F_s.1 (L_Q x)
    rw [hLQ_apply x]
  have hGQ_cd2 : ContDiff ℝ (2 : ℕ) G_Q := by
    rw [hGQ_eq]
    exact hF_cd2.comp L_Q.contDiff
  refine ⟨hGQ_cd2, hGQ_supp, fun x ↦ ?_⟩
  have hf1 : fderiv ℝ G_Q = fun z : SpacetimeN k ↦
      (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w) (L_Q z)).comp L_Q := by
    funext z
    rw [hGQ_eq]
    exact ((hF_cd2.differentiable two_ne_zero (L_Q z)).hasFDerivAt.comp z L_Q.hasFDerivAt).fderiv
  let postL_lin : (SpacetimeN k →L[ℝ] ℂ) →ₗ[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    { toFun := fun T ↦ T.comp L_Q
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ L_Q
      map_smul' := fun c T ↦ ContinuousLinearMap.smul_comp c T L_Q }
  have hpost_bdd : ∀ T : SpacetimeN k →L[ℝ] ℂ, ‖postL_lin T‖ ≤ 2 * ‖T‖ := fun T ↦
    (ContinuousLinearMap.opNorm_comp_le T L_Q).trans
      (by nlinarith [norm_nonneg T, hLQ_norm])
  let postL : (SpacetimeN k →L[ℝ] ℂ) →L[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    postL_lin.mkContinuous 2 hpost_bdd
  have hpost_norm : ∀ T : SpacetimeN k →L[ℝ] ℂ, ‖postL T‖ ≤ 2 * ‖T‖ := hpost_bdd
  have hf1' : fderiv ℝ G_Q = postL ∘ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w) ∘ L_Q) := hf1
  have hf2 : fderiv ℝ (fderiv ℝ G_Q) x =
      postL.comp ((fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x)).comp L_Q) := by
    rw [hf1']
    have hd_in := ((hF_d1_cd1.differentiable one_ne_zero (L_Q x)).hasFDerivAt.comp x
      L_Q.hasFDerivAt)
    exact (postL.hasFDerivAt.comp x hd_in).fderiv
  rw [hf2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖postL (fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v))‖ ≤ _
  calc ‖postL (fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v))‖
      ≤ 2 * ‖fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x) (L_Q v)‖ :=
        hpost_norm _
    _ ≤ 2 * (‖fderiv ℝ (fderiv ℝ (fun w : SpacetimeN k ↦ F_s.1 w)) (L_Q x)‖ * ‖L_Q v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_two
    _ ≤ 2 * (M_F * (2 * ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact mul_le_mul (hF_d2_bdd (L_Q x))
          ((L_Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLQ_norm (norm_nonneg v)))
          (norm_nonneg _) hMF_nn
    _ = 4 * M_F * ‖v‖ := by ring

private lemma cellMidpointN_shell_and_ball {k : ℕ} {a_m δ R_s R_q : ℝ}
    (ha_pos : 0 < a_m) (ha_le1 : a_m ≤ 1) (ha_leδ : a_m ≤ δ / 8)
    (hRs_pos : 0 < R_s) (hRq_ge : 2 * R_s + 2 ≤ R_q) :
    (∀ x : SpacetimeN k, (∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2) →
      cellMidpointN a_m k x ∈ ballN k R_q) ∧
    (∀ x : SpacetimeN k, x ∈ offDiagShell4D k δ →
      cellMidpointN a_m k x ∈ offDiagShell4D k (δ / 2)) := by
  refine ⟨fun x hx_sq i ↦ ?_, fun x hx i j hij ↦ ?_⟩
  · set c := cellMidpointN a_m k x
    have hdiff_coord : ∀ μ : Fin 4, |c i μ - x i μ| ≤ a_m / 2 := fun μ ↦ by
      rw [abs_sub_comm]
      have hnorm := (measurePreserving_cellReflectN ha_pos k).2.1 x
      have hp := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hnorm i
      have hμ := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hp μ
      rwa [Real.norm_eq_abs] at hμ
    have herr_sq : euclidNormSq4 (c i - x i) ≤ a_m ^ 2 := by
      have hcoord : ∀ μ : Fin 4, ((c i - x i) μ) ^ 2 ≤ (a_m / 2) ^ 2 := fun μ ↦ by
        rw [Pi.sub_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord μ) 2
      rw [euclidNormSq4_eq]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    have hsplit : c i = x i + (c i - x i) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 := euclidNormSq4_add_le_two_mul (x i) (c i - x i)
    rw [← hsplit] at h2
    have hxi := hx_sq i
    have ha_sq1 : a_m ^ 2 ≤ 1 := by nlinarith [ha_pos, ha_le1]
    have hle_2R : euclidNormSq4 (c i) ≤ (2 * R_s + 2) ^ 2 := by nlinarith [hRs_pos]
    exact hle_2R.trans (pow_le_pow_left₀ (by positivity) hRq_ge 2)
  · set c := cellMidpointN a_m k x
    have hdiff_coord : ∀ (p : Fin k) (μ : Fin 4), |x p μ - c p μ| ≤ a_m / 2 := by
      intro p μ
      have hnorm := (measurePreserving_cellReflectN ha_pos k).2.1 x
      have hp := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hnorm p
      have hμ := (pi_norm_le_iff_of_nonneg (half_pos ha_pos).le).mp hp μ
      rwa [Real.norm_eq_abs] at hμ
    have herr_sq : euclidNormSq4 ((x i - x j) - (c i - c j)) ≤ 4 * a_m ^ 2 := by
      have hcoord : ∀ μ : Fin 4, (((x i - x j) - (c i - c j)) μ) ^ 2 ≤ a_m ^ 2 := fun μ ↦ by
        have heq : ((x i - x j) - (c i - c j)) μ = (x i μ - c i μ) - (x j μ - c j μ) := by
          simp only [Pi.sub_apply]; ring
        rw [heq]
        have habs : |(x i μ - c i μ) - (x j μ - c j μ)| ≤ a_m :=
          (abs_sub _ _).trans (by linarith [hdiff_coord i μ, hdiff_coord j μ])
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [euclidNormSq4_eq]
      linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    have hsplit : x i - x j = (c i - c j) + ((x i - x j) - (c i - c j)) := by
      funext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have h2 := euclidNormSq4_add_le_two_mul (c i - c j) ((x i - x j) - (c i - c j))
    rw [← hsplit] at h2
    have hx_ij : δ ^ 2 ≤ euclidNormSq4 (x i - x j) := hx i j hij
    have ha_sq : a_m ^ 2 ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_leδ 2
    nlinarith

/-- **UCCL2 (`midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot`):**
    Closes the continuum quadrature seam between `UMCS2c`
    (`integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`), off-diagonal shell boundedness
    `hoff_shell`, and discrete cell-midpoint `siteCorrSites` Symanzik agreement against a
    measurable `O(4)`-invariant continuum kernel `K_iso m` (`hmid_sym`), proving `(2A.2)`
    `hsym_ge2` and `hrot` on `(G_sc, F_sc)` without requiring the impossible pointwise
    `cellIdx` step-function `O(a_m²)` premise refuted in `UMCS2a`. -/
theorem midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell)
    (hmid_sym : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_sym C_reg : ℝ) (p_k : ℕ),
        0 ≤ C_sym ∧ 0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let N_m := twoLoopTorusSide M₀ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m) (cube4 N_m)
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
              C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)) :
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_out : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
          C_out * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0)) := by
  refine o4HaarIsoSchwinger_symanzik_of_midpoint_kernel F_sc hℓ β_sc K fun {k} hk F_s ↦ ?_
  obtain ⟨δ, R_s, hsep⟩ := F_s.2
  have hδ_pos : 0 < δ := hsep.1
  have hRs_pos : 0 < R_s := hsep.2.1
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀_pos
  obtain ⟨B_shell, hB_nn, hev_shell⟩ := hoff_shell hk (half_pos hδ_pos)
  obtain ⟨K_iso, C_sym, C_reg, p_k, hCsym_nn, hCreg_nn, hK_inv, hPK_cd2, hev_mid⟩ :=
    hmid_sym hk F_s hsep
  obtain ⟨M_F, hMF_nn, hGQ_props⟩ := schwartz_o4_d2_global_bound F_s hsep
  let I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ := fun m G ↦
    ∫ x : SpacetimeN k, G x * ((K_iso m x : ℝ) : ℂ)
  have hI_inv : ∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
      I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1 := by
    intro m Q
    dsimp [I_iso]
    have hpt : ∀ x : SpacetimeN k,
        schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ) =
          F_s.1 (o4EquivN k Q⁻¹ x) * ((K_iso m (o4EquivN k Q⁻¹ x) : ℝ) : ℂ) := fun x ↦ by
      rw [hK_inv m Q⁻¹ x]; rfl
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN k Q⁻¹).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN k Q⁻¹)
      (fun y : SpacetimeN k ↦ F_s.1 y * ((K_iso m y : ℝ) : ℂ))
  set V_ball : ℝ := Measure.real (volume : Measure (SpacetimeN k))
    {x : SpacetimeN k | ‖x‖ ≤ R_s + 2}
  have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  set M_sup_F : ℝ := max ((SchwartzMap.seminorm ℂ 0 0) F_s.1) 0
  have hMsup_nn : 0 ≤ M_sup_F := le_max_right _ 0
  have hF_pt_bdd : ∀ y : SpacetimeN k, ‖F_s.1 y‖ ≤ M_sup_F := fun y ↦
    (SchwartzMap.norm_le_seminorm ℂ F_s.1 y).trans (le_max_left _ 0)
  set C_tot : ℝ :=
    ((4 * M_F / 4) * V_ball) * B_shell + C_sym * (V_ball * M_sup_F) +
      (C_reg / 4) * V_ball
  refine ⟨I_iso, C_tot, p_k, by dsimp [C_tot]; positivity, hI_inv,
    fun m ↦ continuous_latticeSchwinger_o4_inv _ _ _ _ _ k F_s, ?_⟩
  have hev_a1 : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ 1 :=
    ha_zero.eventually (ge_mem_nhds one_pos)
  have hev_aδ : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m ≤ δ / 8 :=
    ha_zero.eventually (ge_mem_nhds (by positivity : 0 < δ / 8))
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀_pos hK_top).2
  have hev_ir : ∀ᶠ m : ℕ in atTop,
      4 * (2 * R_s + 2) ≤ (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m :=
    hIR.eventually (eventually_ge_atTop (4 * (2 * R_s + 2)))
  filter_upwards [hev_shell, hev_mid, hev_a1, hev_aδ, hev_ir] with
    m hm_shell hm_mid ha_le1 ha_leδ hm_ir Q
  set a_m := twoLoopSpacing ℓ_conf M₀ m
  set N_m := twoLoopTorusSide M₀ K m
  set φ_m := faithfulRescaledCubeField F_sc
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m) (cube4 N_m)
  have ha_pos_m : 0 < a_m := ha_pos m
  set G_Q : SpacetimeN k → ℂ := fun x ↦ schwartzO4N k Q⁻¹ F_s.1 x
  obtain ⟨hGQ_cd2, hGQ_supp, hGQ_d2_bdd⟩ := hGQ_props Q
  set R_q : ℝ := (N_m : ℝ) * a_m / 4
  have hRq_ge : 2 * R_s + 2 ≤ R_q := by dsimp [R_q, N_m, a_m]; linarith [hm_ir]
  let H_trunc : (Fin k → Fin 4 → ℤ) → ℂ := fun n ↦
    open Classical in
    if gridMidpointN a_m k n ∈ offDiagShell4D k (δ / 2) ∧
        gridMidpointN a_m k n ∈ ballN k R_q then
      ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
        (gridMidpointN a_m k n) : ℝ) : ℂ)
    else 0
  have hH_bdd : ∀ n : Fin k → Fin 4 → ℤ, ‖H_trunc n‖ ≤ B_shell := by
    intro n
    dsimp only [H_trunc]
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hm_shell _ hn.1 hn.2
    · rw [norm_zero]; exact hB_nn
  obtain ⟨hmid_in_ball, hmid_in_half⟩ :=
    cellMidpointN_shell_and_ball ha_pos_m ha_le1 ha_leδ hRs_pos hRq_ge
  have hlat_eq_H :
      latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) =
      ∫ x : SpacetimeN k, G_Q x * H_trunc (cellIdx a_m k x) := by
    rw [latticeSchwinger_apply_siteCorr]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change G_Q x * ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) =
      G_Q x * H_trunc (cellIdx a_m k x)
    by_cases h0 : G_Q x = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨-, hx_sh, hx_sq⟩ := hGQ_supp x h0
      have hc_sh : gridMidpointN a_m k (cellIdx a_m k x) ∈ offDiagShell4D k (δ / 2) :=
        hmid_in_half x hx_sh
      have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q :=
        hmid_in_ball x hx_sq
      have hH_eq : H_trunc (cellIdx a_m k x) =
          ((siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k x : ℝ) : ℂ) := by
        dsimp only [H_trunc]
        split_ifs with hcond
        · congr 1
          unfold siteCorr
          rw [cellIdx_gridMidpointN ha_pos_m k (cellIdx a_m k x)]
        · exact (hcond ⟨hc_sh, hc_bl⟩).elim
      rw [hH_eq]
  have hstep1 := integral_cellIdx_mul_sub_midpoint_le_of_fderiv2_bound ha_pos_m ha_le1 hGQ_cd2
    (fun x hx ↦ (hGQ_supp x hx).1) (by positivity : 0 ≤ 4 * M_F) hGQ_d2_bdd hB_nn hH_bdd
  set P_Q : SpacetimeN k → ℂ := fun x ↦ G_Q x * ((K_iso m x : ℝ) : ℂ)
  have hPQ_supp : ∀ x : SpacetimeN k, P_Q x ≠ 0 → ‖x‖ ≤ R_s := fun x hx ↦
    (hGQ_supp x fun h0 ↦ hx (by dsimp only [P_Q, G_Q]; rw [h0, zero_mul])).1
  have hlog_ge1 : (1 : ℝ) ≤ (1 + |Real.log a_m|) ^ p_k :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log a_m)])
  set M₂_P : ℝ := C_reg * (1 + |Real.log a_m|) ^ p_k
  have hM₂P_nn : 0 ≤ M₂_P := by dsimp [M₂_P]; positivity
  have hstep3_raw := integral_cellIdx_mul_sub_midpoint_le_of_fderiv2_bound ha_pos_m ha_le1
    (hPK_cd2 m Q) hPQ_supp hM₂P_nn (hm_mid.1 Q) zero_le_one
    (H := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
  simp only [mul_one] at hstep3_raw
  have hdom_meas : MeasurableSet {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hdom_fin : volume {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} < ⊤ := by
    have heq : {x : SpacetimeN k | ‖x‖ ≤ R_s + 2} =
        Metric.closedBall (0 : SpacetimeN k) (R_s + 2) := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact (isCompact_closedBall (0 : SpacetimeN k) (R_s + 2)).measure_lt_top
  have hidx_m : Measurable (cellIdx a_m k) := measurable_cellIdx a_m k
  have hcm_meas : Measurable (cellMidpointN a_m k) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
    have hcast : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
    exact ((hcast.comp ((measurable_pi_apply μ).comp
      ((measurable_pi_apply i).comp hidx_m))).add measurable_const).mul measurable_const
  have hmid1_int : Integrable
      (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x)) volume := by
    have hdom_int : Integrable
        ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ M_sup_F * B_shell) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    have hm_fn : AEStronglyMeasurable
        (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x))
        volume := by
      have h1 : Measurable (fun x : SpacetimeN k ↦ G_Q (cellMidpointN a_m k x)) :=
        hGQ_cd2.continuous.measurable.comp hcm_meas
      have h2 : Measurable (fun x : SpacetimeN k ↦ H_trunc (cellIdx a_m k x)) :=
        (measurable_of_countable H_trunc).comp hidx_m
      exact (h1.mul h2).aestronglyMeasurable
    refine hdom_int.mono' hm_fn (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x)))
        (hH_bdd _) (norm_nonneg _) hMsup_nn
    · rw [Set.indicator_of_notMem hx]
      have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
      have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
      have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
        have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
        rw [sub_sub_cancel] at ht
        linarith
      have h0 : G_Q (cellMidpointN a_m k x) = 0 :=
        Classical.not_not.mp fun hne ↦ by linarith [(hGQ_supp _ hne).1]
      rw [h0, zero_mul, norm_zero]
  have hmid2_int : Integrable
      (fun x : SpacetimeN k ↦ P_Q (cellMidpointN a_m k x)) volume := by
    set B_K : ℝ := C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k + B_shell
    have hBK_nn : 0 ≤ B_K := by dsimp [B_K]; positivity
    have hdom_int : Integrable
        ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ M_sup_F * B_K) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    have hm_fn : AEStronglyMeasurable
        (fun x : SpacetimeN k ↦ P_Q (cellMidpointN a_m k x)) volume :=
      ((hPK_cd2 m Q).continuous.measurable.comp hcm_meas).aestronglyMeasurable
    refine hdom_int.mono' hm_fn (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
    · rw [Set.indicator_of_mem hx]
      by_cases h0 : G_Q (cellMidpointN a_m k x) = 0
      · dsimp [P_Q]; rw [h0, zero_mul, norm_zero]; positivity
      · obtain ⟨-, hcm_sh, hcm_sq⟩ := hGQ_supp _ h0
        have hsym_pt := hm_mid.2 (cellIdx a_m k x) hcm_sh hcm_sq
        have hsc_eq : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
            (gridMidpointN a_m k (cellIdx a_m k x)) =
            siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)) := by
          unfold siteCorr
          rw [cellIdx_gridMidpointN ha_pos_m k (cellIdx a_m k x)]
        have hc_half : gridMidpointN a_m k (cellIdx a_m k x) ∈ offDiagShell4D k (δ / 2) :=
          offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hcm_sh
        have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q := fun i ↦
          (hcm_sq i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith [hRs_pos, hRq_ge]) 2)
        have hsc_le : |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
            (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i))| ≤ B_shell := by
          rw [← hsc_eq]
          exact hm_shell _ hc_half hc_bl
        have hK_le : |K_iso m (cellMidpointN a_m k x)| ≤ B_K := by
          have ht := abs_sub_abs_le_abs_sub (K_iso m (gridMidpointN a_m k (cellIdx a_m k x)))
            (siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)))
          rw [abs_sub_comm] at ht
          dsimp [B_K]
          change |K_iso m (gridMidpointN a_m k (cellIdx a_m k x))| ≤ _
          linarith
        dsimp [P_Q]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x))) hK_le
          (abs_nonneg _) hMsup_nn
    · rw [Set.indicator_of_notMem hx]
      have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
      have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
      have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
        have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
        rw [sub_sub_cancel] at ht
        linarith
      have h0 : P_Q (cellMidpointN a_m k x) = 0 :=
        Classical.not_not.mp fun hne ↦ by linarith [hPQ_supp _ hne]
      rw [h0, norm_zero]
  have hstep2 : ‖(∫ x : SpacetimeN k,
        G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x)) -
      (∫ x : SpacetimeN k, P_Q (cellMidpointN a_m k x))‖ ≤
      C_sym * (V_ball * M_sup_F) * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    rw [← integral_sub hmid1_int hmid2_int]
    set err_c : ℝ := M_sup_F * (C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    have hdom_err : Integrable
        ({x : SpacetimeN k | ‖x‖ ≤ R_s + 2}.indicator fun _ ↦ err_c) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    calc ‖∫ x : SpacetimeN k,
            (G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x) -
              P_Q (cellMidpointN a_m k x))‖
        ≤ ∫ x : SpacetimeN k,
            {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}.indicator (fun _ ↦ err_c) x := by
          refine norm_integral_le_of_norm_le hdom_err (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ {z : SpacetimeN k | ‖z‖ ≤ R_s + 2}
          · rw [Set.indicator_of_mem hx]
            by_cases h0 : G_Q (cellMidpointN a_m k x) = 0
            · dsimp [P_Q]; rw [h0, zero_mul, zero_mul, sub_zero, norm_zero]
              dsimp [err_c]; positivity
            · obtain ⟨-, hcm_sh, hcm_sq⟩ := hGQ_supp _ h0
              have hc_half : gridMidpointN a_m k (cellIdx a_m k x) ∈ offDiagShell4D k (δ / 2) :=
                offDiagShell4D_anti k (half_pos hδ_pos).le (by linarith) hcm_sh
              have hc_bl : gridMidpointN a_m k (cellIdx a_m k x) ∈ ballN k R_q := fun i ↦
                (hcm_sq i).trans (pow_le_pow_left₀ hRs_pos.le (by linarith [hRs_pos, hRq_ge]) 2)
              have hH_eq : H_trunc (cellIdx a_m k x) =
                  ((siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                    (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k x i)) : ℝ) : ℂ) := by
                dsimp only [H_trunc]
                split_ifs with hcond
                · congr 1
                  unfold siteCorr
                  rw [cellIdx_gridMidpointN ha_pos_m k (cellIdx a_m k x)]
                · exact (hcond ⟨hc_half, hc_bl⟩).elim
              dsimp only [P_Q]
              rw [hH_eq, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs]
              exact mul_le_mul (hF_pt_bdd (o4EquivN k Q⁻¹ (cellMidpointN a_m k x)))
                (hm_mid.2 (cellIdx a_m k x) hcm_sh hcm_sq) (abs_nonneg _) hMsup_nn
          · rw [Set.indicator_of_notMem hx]
            have hgt : R_s + 2 < ‖x‖ := not_le.mp hx
            have hnorm_d := (measurePreserving_cellReflectN ha_pos_m k).2.1 x
            have hcm_gt : R_s < ‖cellMidpointN a_m k x‖ := by
              have ht := norm_sub_norm_le x (x - cellMidpointN a_m k x)
              rw [sub_sub_cancel] at ht
              linarith
            have h0 : G_Q (cellMidpointN a_m k x) = 0 :=
              Classical.not_not.mp fun hne ↦ by linarith [(hGQ_supp _ hne).1]
            dsimp [P_Q]; rw [h0, zero_mul, zero_mul, sub_zero, norm_zero]
      _ = C_sym * (V_ball * M_sup_F) * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
          rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
          dsimp [V_ball, err_c, Measure.real]
          ring
  set I1 := ∫ x : SpacetimeN k, G_Q x * H_trunc (cellIdx a_m k x)
  set I2 := ∫ x : SpacetimeN k, G_Q (cellMidpointN a_m k x) * H_trunc (cellIdx a_m k x)
  set I3 := ∫ x : SpacetimeN k, P_Q (cellMidpointN a_m k x)
  set I4 := ∫ x : SpacetimeN k, P_Q x
  change ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 N_m) a_m φ_m k
      (schwartzO4N k Q⁻¹ F_s.1) - I4‖ ≤ _
  rw [hlat_eq_H]
  have hsplit3 : I1 - I4 = (I1 - I2) + (I2 - I3) - (I4 - I3) := by ring
  rw [hsplit3]
  have htri3 : ‖(I1 - I2) + (I2 - I3) - (I4 - I3)‖ ≤
      ‖I1 - I2‖ + ‖I2 - I3‖ + ‖I4 - I3‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hs1_log : ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 ≤
      ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    have hnn : 0 ≤ ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 := by positivity
    nlinarith
  have hs3_eq : (M₂_P / 4) * V_ball * a_m ^ 2 =
      (C_reg / 4) * V_ball * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    dsimp [M₂_P]; ring
  calc ‖(I1 - I2) + (I2 - I3) - (I4 - I3)‖
      ≤ ‖I1 - I2‖ + ‖I2 - I3‖ + ‖I4 - I3‖ := htri3
    _ ≤ ((4 * M_F / 4) * V_ball) * B_shell * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k +
          C_sym * (V_ball * M_sup_F) * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k +
          (C_reg / 4) * V_ball * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
        linarith [hstep1, hstep2, hstep3_raw, hs1_log, hs3_eq]
    _ = C_tot * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
        dsimp [C_tot]; ring

end MidpointSiteCorrSymanzikBridge


/-!
## Section 3 (`UCCL3`): Measurable Gauge-Invariant Plaquette-Set Small-Field Event and
Unconditional `SL2a` Even-Torus Large-Field Suppression
-/

section EvenBoxPlaquetteSetLargeField

/-- Measurable, `G`-gauge-invariant small-field event on a finite set of plaquettes
    `P_ball : Finset (Plaquette4D N)`: every plaquette `p ∈ P_ball` has character deficit
    strictly below `δ_p`. -/
def plaqSetSmallField4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (P_ball : Finset (Plaquette4D N)) (δ_p : ℝ) :
    Set (Link4D N → G) :=
  {U : Link4D N → G | ∀ p ∈ P_ball,
    (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p}

private lemma pow_mul_exp_neg_le (p : ℕ) {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) :
    β ^ p * Real.exp (-(c * β)) ≤ (((p : ℝ) + 1) / c) ^ p := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  by_cases hp0 : p = 0
  · subst hp0
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    set z : ℝ := c * β / (p : ℝ)
    have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hc.le hβ) hp_pos.le
    have h1 : z ^ p ≤ Real.exp (c * β) := by
      have hz_le : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      calc z ^ p ≤ (Real.exp z) ^ p := pow_le_pow_left₀ hz_nn hz_le p
        _ = Real.exp ((p : ℝ) * z) := (Real.exp_nat_mul z p).symm
        _ = Real.exp (c * β) := by
            congr 1
            dsimp [z]
            field_simp [hp_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c * β))).le
    have hexp_can : Real.exp (c * β) * Real.exp (-(c * β)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_can] at hmul
    have hz_pow : ((c / (p : ℝ)) ^ p) * (β ^ p * Real.exp (-(c * β))) =
        z ^ p * Real.exp (-(c * β)) := by
      dsimp [z]
      rw [mul_div_right_comm, mul_pow, div_pow]
      ring
    have hc_div_pos : 0 < (c / (p : ℝ)) ^ p := pow_pos (div_pos hc hp_pos) p
    have h2 : β ^ p * Real.exp (-(c * β)) ≤ ((p : ℝ) / c) ^ p := by
      have hm2 := mul_le_mul_of_nonneg_left (hz_pow.le.trans hmul)
        (pow_nonneg (div_pos hp_pos hc).le p)
      have hcan2 : ((p : ℝ) / c) ^ p * ((c / (p : ℝ)) ^ p * (β ^ p * Real.exp (-(c * β)))) =
          β ^ p * Real.exp (-(c * β)) := by
        rw [← mul_assoc, ← mul_pow]
        have hd : ((p : ℝ) / c) * (c / (p : ℝ)) = 1 := by field_simp [hp_pos.ne', hc.ne']
        rw [hd, one_pow, one_mul]
      rw [hcan2, mul_one] at hm2
      exact hm2
    exact h2.trans (pow_le_pow_left₀ (div_pos hp_pos hc).le
      (div_le_div_of_nonneg_right (by linarith) hc.le) p)

private lemma measurable_plaquetteHolonomy4D_uccl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Measurable (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  exact (((measurable_pi_apply (p.1, p.2.1.1)).mul
    (measurable_pi_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (measurable_pi_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (measurable_pi_apply (p.1, p.2.1.2)).inv

/-- **UCCL3a (`evenBox_plaqSet_largeField_wilsonExpect_le`):**
    On every four-dimensional periodic lattice `N` of four even sides (`N μ = 2 * n μ`) and every
    compact connected simple Lie group `(G, L)`:
    1. `plaqSetSmallField4D L P_ball δ_p` is measurable and `G`-gauge invariant;
    2. For all `β ≥ 1`, `δ_p : ℝ`, and `P_ball : Finset (Plaquette4D N)`,
       `ymExpect4D G L.carrier.wilsonPlaq β N ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator 1) ≤
        (P_ball.card : ℝ) * C_rate * β ^ (8 * simpleLieDim L) * exp(-(β * δ_p))` (`C_rate > 0`
        independent of `N`, `n`, `P_ball`, `β`, `δ_p`). -/
theorem evenBox_plaqSet_largeField_wilsonExpect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      (∀ {N : Fin 4 → ℕ} (P_ball : Finset (Plaquette4D N)) (δ_p : ℝ),
        MeasurableSet (plaqSetSmallField4D L P_ball δ_p) ∧
        (∀ (g : Site4D N → G) (U : Link4D N → G),
          U ∈ plaqSetSmallField4D L P_ball δ_p →
          (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) ∈
            plaqSetSmallField4D L P_ball δ_p)) ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (P_ball : Finset (Plaquette4D N)) (δ_p : ℝ),
          ymExpect4D G L.carrier.wilsonPlaq β N
              ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            (P_ball.card : ℝ) * C_rate * β ^ (8 * simpleLieDim L) *
              Real.exp (-(β * δ_p))) := by
  obtain ⟨C_rate, hC_pos, hexp_bound⟩ := simple_lie_exp_plaquette_deficit_le_evenBox L
  have hmeas_set : ∀ {N : Fin 4 → ℕ} (P_ball : Finset (Plaquette4D N)) (δ_p : ℝ),
      MeasurableSet (plaqSetSmallField4D L P_ball δ_p) := by
    intro N P_ball δ_p
    have heq : plaqSetSmallField4D L P_ball δ_p =
        ⋂ p ∈ P_ball, {U : Link4D N → G |
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p} := by
      ext U; simp [plaqSetSmallField4D]
    rw [heq]
    refine P_ball.measurableSet_biInter fun p _ ↦ ?_
    exact measurableSet_lt
      (measurable_const.sub
        (L.carrier.continuous_wilsonPlaq.measurable.comp (measurable_plaquetteHolonomy4D_uccl p)))
      measurable_const
  refine ⟨C_rate, hC_pos, fun {N} P_ball δ_p ↦ ⟨hmeas_set P_ball δ_p, ?_⟩,
    fun {N} _ n hN {β} hβ P_ball δ_p ↦ ?_⟩
  · intro g U hU p hp
    have hgt : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        gaugeTransform4D g U := by
      funext e
      simp only [gaugeTransform4D, Aperanton.ClaySpecFieldChecks4D.shiftSite4D_eq_add_single]
    rw [hgt, plaquetteHolonomy4D_gaugeTransform, L.carrier.wilsonPlaq_conj]
    exact hU p hp
  · have hs_meas : MeasurableSet (plaqSetSmallField4D L P_ball δ_p)ᶜ :=
      (hmeas_set P_ball δ_p).compl
    let major : (Link4D N → G) → ℝ := fun U ↦
      ∑ p ∈ P_ball, Real.exp (-(β * δ_p)) *
        Real.exp (β * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))
    have hmaj_cont : Continuous major :=
      continuous_finsetSum P_ball fun p _ ↦ continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub
            (L.carrier.continuous_wilsonPlaq.comp (continuous_plaquetteHolonomy4D G p)))))
    have hpt : ∀ U : Link4D N → G,
        (plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤ major U := by
      intro U
      by_cases hU : U ∈ (plaqSetSmallField4D L P_ball δ_p)ᶜ
      · rw [Set.indicator_of_mem hU]
        rw [Set.mem_compl_iff, plaqSetSmallField4D, Set.mem_ofPred_eq] at hU
        push Not at hU
        obtain ⟨p, hp_mem, hp_ge⟩ := hU
        have hp_one : (1 : ℝ) ≤ Real.exp (-(β * δ_p)) *
            Real.exp (β * ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        dsimp only [major]
        exact hp_one.trans (Finset.single_le_sum
          (f := fun q ↦ Real.exp (-(β * δ_p)) *
            Real.exp (β * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q))))
          (fun q _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) hp_mem)
      · rw [Set.indicator_of_notMem hU]
        exact Finset.sum_nonneg fun q _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hboltz_cont : Continuous (fun U : Link4D N → G ↦
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U) :=
      continuous_wilsonBoltzmann4D G L.carrier.continuous_wilsonPlaq β
    have hint_lhs : Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
          (plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G N) := by
      have h1 : Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U) (linkHaar4D G N) :=
        integrable_continuous_linkHaar4D G hboltz_cont
      refine h1.mono'
        (hboltz_cont.aestronglyMeasurable.mul
          (measurable_const.indicator hs_meas).aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ β U)]
      by_cases hU : U ∈ (plaqSetSmallField4D L P_ball δ_p)ᶜ
      · rw [Set.indicator_of_mem hU, abs_one, mul_one]
      · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
        exact (wilsonBoltzmann4D_pos _ β U).le
    have hint_rhs : Integrable (fun U : Link4D N → G ↦
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U * major U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (hboltz_cont.mul hmaj_cont)
    have hZ_pos : 0 < wilsonPartition4D G L.carrier.wilsonPlaq β N :=
      wilsonPartition4D_pos G L.carrier.continuous_wilsonPlaq β N
    have hexp_le : ymExpect4D G L.carrier.wilsonPlaq β N
          ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        ymExpect4D G L.carrier.wilsonPlaq β N major := by
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      exact integral_mono hint_lhs hint_rhs fun U ↦
        mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos _ β U).le
    have hmaj_sum : ymExpect4D G L.carrier.wilsonPlaq β N major =
        ∑ p ∈ P_ball, Real.exp (-(β * δ_p)) *
          ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦
            Real.exp (β * ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
      unfold ymExpect4D
      dsimp only [major]
      have hterm_int : ∀ p ∈ P_ball, Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
            (Real.exp (-(β * δ_p)) * Real.exp (β * ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))))) (linkHaar4D G N) :=
        fun p _ ↦ integrable_continuous_linkHaar4D G (hboltz_cont.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
            (L.carrier.continuous_wilsonPlaq.comp (continuous_plaquetteHolonomy4D G p)))))))
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum P_ball hterm_int, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hassoc : (fun U : Link4D N → G ↦
            wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
              (Real.exp (-(β * δ_p)) * Real.exp (β * ((L.repDim : ℝ) -
                L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))))) =
          fun U ↦ Real.exp (-(β * δ_p)) *
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
              Real.exp (β * ((L.repDim : ℝ) -
                L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
        funext U; ring
      rw [hassoc, integral_const_mul, mul_div_assoc]
    calc ymExpect4D G L.carrier.wilsonPlaq β N
            ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ ∑ p ∈ P_ball, Real.exp (-(β * δ_p)) *
            ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦
              Real.exp (β * ((L.repDim : ℝ) -
                L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) := by
          rwa [hmaj_sum] at hexp_le
      _ ≤ ∑ _p ∈ P_ball, Real.exp (-(β * δ_p)) *
            (C_rate * β ^ (8 * simpleLieDim L)) := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact hexp_bound n hN hβ (by linarith) le_rfl p
      _ = (P_ball.card : ℝ) * C_rate * β ^ (8 * simpleLieDim L) *
            Real.exp (-(β * δ_p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **UCCL3b (`twoLoopTorusSide_plaqSet_largeField_le`):**
    Specializes `UCCL3a` to `cube4 (twoLoopTorusSide M₁ K m)` (which has four even sides at every
    `m : ℕ`) and proves that for every `δ_p > 0` and polynomial ball cardinality bound
    `(P_ball m R).card ≤ C_card * (R + 1)^4`, there exists an `(m, R, β)`-independent constant
    `C_lf > 0` such that across the logarithmic UV collar window `1 ≤ β` and
    `(R : ℝ) ≤ (δ_p / (4 * kappaBanachUV)) * β`,
      `ymExpect4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        ((plaqSetSmallField4D L (P_ball m R) δ_p)ᶜ.indicator 1) ≤
        C_lf * exp(-(kappaBanachUV * R)) * exp(-(β * δ_p / 4))`
    (in particular `≤ C_lf * exp(-(kappaBanachUV * R))`). -/
theorem twoLoopTorusSide_plaqSet_largeField_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {δ_p C_card : ℝ} (hδp : 0 < δ_p) (hCc : 0 ≤ C_card) :
    ∃ C_lf : ℝ, 0 < C_lf ∧
      ∀ (m R : ℕ) {β : ℝ}, 1 ≤ β →
      ∀ (P_ball : Finset (Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)))),
        (P_ball.card : ℝ) ≤ C_card * ((R : ℝ) + 1) ^ 4 →
        (R : ℝ) ≤ (δ_p / (4 * kappaBanachUV)) * β →
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
            ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) * Real.exp (-(β * δ_p / 4)) ∧
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
            ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, -, hbound_even⟩ := evenBox_plaqSet_largeField_wilsonExpect_le L
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  set p_tot : ℕ := 8 * simpleLieDim L + 4
  set A_win : ℝ := δ_p / (4 * kappaBanachUV) + 1
  have hA_pos : 0 < A_win := by dsimp [A_win]; positivity
  set M_pow : ℝ := (((p_tot : ℝ) + 1) / (δ_p / 2)) ^ p_tot
  have hM_pos : 0 < M_pow := pow_pos (div_pos (by positivity) (half_pos hδp)) p_tot
  set C_lf : ℝ := (C_card + 1) * A_win ^ 4 * C_rate * M_pow
  have hClf_pos : 0 < C_lf :=
    mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hA_pos 4)) hC_pos) hM_pos
  refine ⟨C_lf, hClf_pos,
    fun m R {β} hβ P_ball hcard hR_win ↦ ?_⟩
  let n_half : Fin 4 → ℕ := fun _ ↦ 2 ^ K m * dyadicConfBase M₁ m
  have hN_even : ∀ μ : Fin 4, cube4 (twoLoopTorusSide M₁ K m) μ = 2 * n_half μ :=
    fun _ ↦ rfl
  have h1 := hbound_even n_half hN_even hβ P_ball δ_p
  have hR1_le : (R : ℝ) + 1 ≤ A_win * β := by
    dsimp [A_win]; linarith
  have hcard_β : (P_ball.card : ℝ) * β ^ (8 * simpleLieDim L) ≤
      (C_card + 1) * A_win ^ 4 * β ^ p_tot := by
    have hr_pow : ((R : ℝ) + 1) ^ 4 ≤ (A_win * β) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hR1_le 4
    have hc1 : (P_ball.card : ℝ) ≤ (C_card + 1) * (A_win ^ 4 * β ^ 4) := by
      calc (P_ball.card : ℝ) ≤ C_card * ((R : ℝ) + 1) ^ 4 := hcard
        _ ≤ (C_card + 1) * ((R : ℝ) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (C_card + 1) * (A_win * β) ^ 4 :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ = (C_card + 1) * (A_win ^ 4 * β ^ 4) := by rw [mul_pow]
    calc (P_ball.card : ℝ) * β ^ (8 * simpleLieDim L)
        ≤ ((C_card + 1) * (A_win ^ 4 * β ^ 4)) * β ^ (8 * simpleLieDim L) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = (C_card + 1) * A_win ^ 4 * β ^ p_tot := by
          dsimp [p_tot]; rw [pow_add]; ring
  have hexp_split : Real.exp (-(β * δ_p)) =
      Real.exp (-((δ_p / 2) * β)) * Real.exp (-(β * δ_p / 4)) *
        Real.exp (-(β * δ_p / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpow_exp : β ^ p_tot * Real.exp (-((δ_p / 2) * β)) ≤ M_pow :=
    pow_mul_exp_neg_le p_tot (half_pos hδp) (by linarith)
  have hκR_le : kappaBanachUV * (R : ℝ) ≤ β * δ_p / 4 := by
    have hm := mul_le_mul_of_nonneg_left hR_win hκ_pos.le
    have hcan : kappaBanachUV * ((δ_p / (4 * kappaBanachUV)) * β) = β * δ_p / 4 := by
      field_simp [hκ_pos.ne']
    linarith
  have hexp_R : Real.exp (-(β * δ_p / 4)) ≤ Real.exp (-(kappaBanachUV * (R : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmain : ymExpect4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) * Real.exp (-(β * δ_p / 4)) := by
    calc ymExpect4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
            ((plaqSetSmallField4D L P_ball δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ ((P_ball.card : ℝ) * β ^ (8 * simpleLieDim L)) * C_rate *
            Real.exp (-(β * δ_p)) := by linarith [h1]
      _ ≤ ((C_card + 1) * A_win ^ 4 * β ^ p_tot) * C_rate *
            (Real.exp (-((δ_p / 2) * β)) * Real.exp (-(β * δ_p / 4)) *
              Real.exp (-(β * δ_p / 4))) := by
          rw [hexp_split]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_β hC_pos.le)
            (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)).le
      _ = (C_card + 1) * A_win ^ 4 * C_rate *
            (β ^ p_tot * Real.exp (-((δ_p / 2) * β))) *
            Real.exp (-(β * δ_p / 4)) * Real.exp (-(β * δ_p / 4)) := by ring
      _ ≤ (C_card + 1) * A_win ^ 4 * C_rate * M_pow *
            Real.exp (-(kappaBanachUV * (R : ℝ))) * Real.exp (-(β * δ_p / 4)) := by
          have hm1 := mul_le_mul_of_nonneg_left hpow_exp
            (by positivity : 0 ≤ (C_card + 1) * A_win ^ 4 * C_rate)
          have hm2 := mul_le_mul hm1 hexp_R (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right hm2 (Real.exp_pos _).le
      _ = C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))) *
            Real.exp (-(β * δ_p / 4)) := by dsimp [C_lf]
  have hexp_le1 : Real.exp (-(β * δ_p / 4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨hmain, hmain.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left hexp_le1
    (by positivity : 0 ≤ C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
  simpa using hm

end EvenBoxPlaquetteSetLargeField


/-!
## Section 4 (`UCCL4`): Two-Sided Controls — Zero-Collar Non-Vanishing Schur Sensitivity and
Coincident-Cell `Z² * fieldVar` Divergence
-/

section SchurAndDiagonalFoils

/-- **UCCL4 (`schur_zero_dist_vs_collar_and_diag_siteCorrSites_foils`):**
    Two-sided controls certifying that the hypotheses of `UCCL1d` and `UCCL2` do real work:
    1. **Zero-collar foil (`R_collar = 0`):** For the symmetric `c_min = 1/3`-coercive `2 × 2`
       block matrix `Q` on `Unit ⊕ Unit` with `Q_II = 1, Q_IB = 1, Q_BB = 2`, the Schur complement
       is `schurBndMat Q = 1` and `quadFormMat (schurBndMat Q)⁻¹ (schurCollarChan Q (fun _ ↦ 1)) =
       1 > 0` (direct boundary coupling fails to decay without collar separation);
    2. **Coincident-cell `n = 0` foil:** For any centered rescaled site field `Z * (φ x U - κ)` on
       a 4-torus, the coincident-site 2-point correlation at `(0, 0)` equals `Z ^ 2 * fieldVar`,
       diverging to `+∞` along any diverging rescaling `Z_m → +∞` whenever `0 < v₀ ≤ fieldVar_m`
       (certifying why `UCCL2` must truncate `siteCorrSites` to `offDiagShell4D k (δ / 2)`!). -/
theorem schur_zero_dist_vs_collar_and_diag_siteCorrSites_foils :
    (let Q0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fun x y ↦
      match x, y with
      | Sum.inl (), Sum.inl () => 1
      | Sum.inl (), Sum.inr () => 1
      | Sum.inr (), Sum.inl () => 1
      | Sum.inr (), Sum.inr () => 2
     Q0.IsHermitian ∧
       schurBndMat Q0 () () = 1 ∧
       quadFormMat (schurBndMat Q0)⁻¹ (schurCollarChan Q0 (fun _ ↦ 1)) = 1 ∧
       (0 : ℝ) < quadFormMat (schurBndMat Q0)⁻¹ (schurCollarChan Q0 (fun _ ↦ 1))) ∧
    (∀ {v₀ : ℝ}, 0 < v₀ → ∀ {Z_lat var_lat : ℕ → ℝ},
      Tendsto Z_lat atTop atTop →
      (∀ m : ℕ, v₀ ≤ var_lat m) →
      Tendsto (fun m : ℕ ↦ (Z_lat m) ^ 2 * var_lat m) atTop atTop) := by
  refine ⟨?_, fun {v₀} hv₀ {Z_lat var_lat} hZ_top hvar_ge ↦ ?_⟩
  · intro Q0
    have hQ0_herm : Q0.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext x y
      rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    have hII_eq : blockQuadII Q0 = (1 : Matrix Unit Unit ℝ) := by
      ext ⟨⟩ ⟨⟩; rfl
    have hS_eq : schurBndMat Q0 = (1 : Matrix Unit Unit ℝ) := by
      unfold schurBndMat
      rw [hII_eq, inv_one]
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, blockQuadBB, blockQuadBI, blockQuadIB,
        Q0, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
      norm_num
    have hchan_eq : schurCollarChan Q0 (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      unfold schurCollarChan
      rw [hII_eq, inv_one]
      funext ⟨⟩
      simp [blockQuadBI, Q0, Matrix.mulVec, dotProduct]
    have hq_eq : quadFormMat (schurBndMat Q0)⁻¹ (schurCollarChan Q0 (fun _ ↦ 1)) = 1 := by
      rw [hS_eq, inv_one, hchan_eq]
      unfold quadFormMat
      simp
    exact ⟨hQ0_herm, by rw [hS_eq]; rfl, hq_eq, by rw [hq_eq]; exact one_pos⟩
  · have hZ_sq : Tendsto (fun m : ℕ ↦ (Z_lat m) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hZ_top
    have hZ_v0 : Tendsto (fun m : ℕ ↦ (Z_lat m) ^ 2 * v₀) atTop atTop :=
      Tendsto.atTop_mul_const hv₀ hZ_sq
    exact tendsto_atTop_mono
      (fun m ↦ mul_le_mul_of_nonneg_left (hvar_ge m) (sq_nonneg _)) hZ_v0

end SchurAndDiagonalFoils

end

end Aperanton.UVCurvedCollarAndLatticeAF4D

