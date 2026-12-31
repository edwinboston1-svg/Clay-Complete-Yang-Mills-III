/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# Known answers `K1`–`K5` for `Aperanton.CurvedSchurSaddlePushforward4D`

Staked on `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 34.2, before this file was written:

1. `K1` (`k1_nonTree_smallField_and_cellMayer_reduction`): exact unit-Jacobian `49 |Nc|`-bond
   `nonTreeHaar4D` integral representations of `stepSmallFieldWeight` and
   `cellPolymerBlockWeight` on `wilsonBoltzmann4D`.
2. `K2` (`k2_saddle_expBall_pullback_and_doubled_cover_chartConst`): joint `49 |Nc|`-dimensional
   Lie-algebra saddle-chart pullback and doubled-cover `haarChartConst` cancellation.
3. `K3` (`k3_stapledLinkKer_reciprocal_and_wire_laplace_bounds`): dispersion-cancelling
   `stapledLinkKer` reciprocal integral identity and `X`-independent two-sided wire Laplace
   bounds.
4. `K4` (`k4_multicomp_schur_pushforward_and_curved_sandwich`): `d`-component `schurCoarseMat`
   Gaussian pushforward and two-sided curved compact-group `nonTreeHaar4D` integral sandwich at
   `aBlockUV`.
5. `K5` (`k5_oneStep_curved_decomp_mem_schurUVTargetBall`): canonical free-remainder-free
   one-step constructor placing `blockAlong G hs [β_bare * a₀] (wilsonTheory G hs β_bare)` inside
   `SchurUVTargetBall G L β_target M₀`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.CurvedSchurSaddlePushforward4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CurvedSchurSaddlePushforward4D

/-- `K1`: Exact `49 |Nc|`-bond `nonTreeHaar4D` integral representations of both
    `stepSmallFieldWeight` and `cellPolymerBlockWeight` on `wilsonBoltzmann4D`. -/
theorem k1_nonTree_smallField_and_cellMayer_reduction
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Γ : Finset (Site4D Nc)) (V : Link4D Nc → G) :
    stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V =
      (∫ W : NonTreeLink4D Nc Nf → G,
        (smallFieldSet4D s Nf).indicator
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U)
          (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf)) ∧
    cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Γ V =
      ∫ W : NonTreeLink4D Nc Nf → G,
        ((∏ x ∈ Γᶜ,
            (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne W)) *
          (∏ x ∈ Γ,
            (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne W))) *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) V *
            wilsonBoltzmann4D s β (extendTreeOne W))
        ∂(nonTreeHaar4D G Nc Nf) :=
  ⟨stepSmallFieldWeight_eq_nonTree_integral G hNf hs hs_conj a
      (continuous_wilsonBoltzmann4D G hs β)
      (fun g _ U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U) V,
   cellPolymerBlockWeight_eq_nonTree_integral G hNf hs hs_conj a
      (continuous_wilsonBoltzmann4D G hs β)
      (fun g _ U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U) Γ V⟩

/-- `K2`: Joint `49 |Nc|`-dimensional Lie-algebra saddle pullback and doubled-cover
    `haarChartConst` cancellation. -/
theorem k2_saddle_expBall_pullback_and_doubled_cover_chartConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W₀ : NonTreeLink4D Nc Nf → carrierRange L)
    {F : (NonTreeLink4D Nc Nf → carrierRange L) → ℝ} (hF : Continuous F) (M₀ : ℕ) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    (∫ W in {W : NonTreeLink4D Nc Nf → H |
          ∀ w : NonTreeLink4D Nc Nf, (W₀ w)⁻¹ * W w ∈ expBall H hCl r},
        F W ∂(nonTreeHaar4D H Nc Nf)) =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
        (∫ ξ in {ξ : NonTreeLink4D Nc Nf →
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) |
            ∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r},
          F (fun w ↦ W₀ w * expEucl H hCl (ξ w)) *
            (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)))
          ∂volume) ∧
    (haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxHalf4D M₀ μ)) ^ 2 =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxFull4D M₀ μ) :=
  ⟨nonTreeHaar4D_saddle_expBall_integral_eq L hNf hr0 hr W₀ hF,
   haarChartConst_nonTree_doubled_cover_sq_eq (carrierRange L) (isClosed_carrierRange L) M₀⟩

/-- `K3`: Exact `stapledLinkKer` reciprocal ratio identity and dispersion-cancelling two-sided
    wire Laplace bounds. -/
theorem k3_stapledLinkKer_reciprocal_and_wire_laplace_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    (stapledLinkKer G L.carrier.wilsonPlaq a U ℓ v₀)⁻¹ =
      (∫ w : G, (stapledLinkKer G L.carrier.wilsonPlaq a U ℓ (v₀ * w) /
          stapledLinkKer G L.carrier.wilsonPlaq a U ℓ v₀) ∂(probHaar G)) ∧
    ∃ (r_w δ_X ρ : ℝ),
      0 < r_w ∧ 0 < δ_X ∧ 0 < ρ ∧
      ∀ {a' : ℝ}, 0 < a' →
        ∀ {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
          (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)),
          (∀ e, frobNorm (X e) ≤ δ_X) →
          let H := carrierRange L
          let hCl := isClosed_carrierRange L
          let m := lieDimSubgroup H hCl
          let r_cube := r_w / (2 * Real.sqrt ((m : ℝ) + 1))
          let Z_lo := haarChartConst H hCl *
            Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * a' * r_w ^ 3)) *
            gaussCubeZ m a' r_cube
          let Z_hi := haarChartConst H hCl *
            Real.exp (6000 * a' * r_w ^ 3) *
            (Real.sqrt (2 * Real.pi / a')) ^ m +
            Real.exp (-(3 / 32 : ℝ) * a' * ρ ^ 2)
          0 < Z_lo ∧
          Z_lo ≤ (stapledLinkKer H (matrixPlaq L) a' (expLinkCarrierRange L 1 X hX) ℓ
            (linStapledWireExp L X hX ℓ))⁻¹ ∧
          (stapledLinkKer H (matrixPlaq L) a' (expLinkCarrierRange L 1 X hX) ℓ
            (linStapledWireExp L X hX ℓ))⁻¹ ≤ Z_hi := by
  refine ⟨(stapledLinkKer_reciprocal_integral_eq G L.carrier.continuous_wilsonPlaq a U ℓ v₀).1, ?_⟩
  obtain ⟨r_w, δ_X, ρ, hrw, _, _, hδ, _, hρ, hbds⟩ := stapledLinkKer_wire_inv_two_sided_bounds L
  refine ⟨r_w, δ_X, ρ, hrw, hδ, hρ, fun {a'} ha' {X} hX hX_bdd ↦ ?_⟩
  obtain ⟨hlo_pos, _, _, hlo, hhi⟩ := hbds (Nf := Nf) (Nc := Nc) ha' hX hX_bdd ℓ
  exact ⟨hlo_pos, hlo, hhi⟩

/-- `K4`: `d`-component `schurCoarseMat` Gaussian pushforward and two-sided curved compact-group
    `nonTreeHaar4D` integral sandwich at `aBlockUV`. -/
theorem k4_multicomp_schur_pushforward_and_curved_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (d : ℕ) {β : ℝ} (hβ : 0 < β) (B₀ : Link4D Nc → Fin d → ℝ) :
    (∫ Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ),
        Real.exp (-(β / 2) *
          ∑ c : Fin d, jointIntraBlockQuad Nc aBlockUV (Φ c) (fun ℓ ↦ B₀ ℓ c))) =
      (multidimGaussZ (β • nonTreeHessMat Nc aBlockUV)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d, quadFormMat (schurCoarseMat Nc aBlockUV) (fun ℓ ↦ B₀ ℓ c)) ∧
    ∃ (r_max r_w ρ : ℝ),
      0 < r_max ∧ 0 < r_w ∧ 0 < ρ ∧
      ∀ {r_f r_shift : ℝ}, 0 < r_f → r_f ≤ r_max → 0 < r_shift →
        r_shift ≤ r_f / Real.sqrt
          ((lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) + 1) →
        ∃ (C₁ C₂ : ℝ), 0 ≤ C₁ ∧ 0 < C₂ ∧
          let H := carrierRange L
          let hCl := isClosed_carrierRange L
          let m := lieDimSubgroup H hCl
          let I_curv := ∫ W in {W : NonTreeLink4D Nc Nf → H | ∀ w, W w ∈ expBall H hCl r_f},
            stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) (β * aBlockUV)
              (extendTreeOne W) (fun _ ↦ 1) *
              wilsonBoltzmann4D (matrixPlaq L) β (extendTreeOne W)
            ∂(nonTreeHaar4D H Nc Nf)
          C₁ * (multidimGaussZ (β • nonTreeHessMat Nc aBlockUV)) ^ m ≤ I_curv ∧
          I_curv ≤ C₂ * (multidimGaussZ (β • nonTreeHessMat Nc aBlockUV)) ^ m := by
  have ha : 0 < aBlockUV := by unfold aBlockUV; norm_num
  refine ⟨(multicomp_schurCoarseMat_gaussian_pushforward d ha hβ B₀).2.1, ?_⟩
  obtain ⟨r_max, r_w, ρ, hrm_pos, _, _, hrw_pos, hρ_pos, hsand⟩ :=
    curved_nonTree_schur_integral_two_sided_sandwich L
  refine ⟨r_max, r_w, ρ, hrm_pos, hrw_pos, hρ_pos,
    fun {r_f r_shift} hrf_pos hrf_le hr_sh hr_in ↦ ?_⟩
  have hr_sad : schurSaddleSupConst aBlockUV * 0 + r_shift ≤
      r_f / Real.sqrt ((lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) + 1) := by
    rwa [mul_zero, zero_add]
  have hb0 := hsand hNf ha hβ hrf_pos hrf_le le_rfl hrf_pos.le hr_sh hr_sad
    (fun _ ↦ 0) (fun _ ↦ by simp)
  dsimp only at hb0
  have hexp0 : (fun ℓ : Link4D Nc ↦
      expEucl (carrierRange L) (isClosed_carrierRange L) 0) = fun _ ↦ (1 : carrierRange L) := by
    funext _; unfold expEucl; rw [map_zero, expLie_zero]
  have hquad0 : (∑ c : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)),
      quadFormMat (schurCoarseMat Nc aBlockUV)
        (fun _ℓ ↦
          (0 : EuclideanSpace ℝ
            (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))).ofLp c)) = 0 := by
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    unfold quadFormMat; simp
  rw [hexp0, hquad0, mul_zero, Real.exp_zero, mul_one] at hb0
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  have hβa_pos : 0 < β * aBlockUV := mul_pos hβ ha
  have hZhi_pos : 0 < haarChartConst H hCl *
      Real.exp (6000 * (β * aBlockUV) * r_w ^ 3) *
      (Real.sqrt (2 * Real.pi / (β * aBlockUV))) ^ m +
      Real.exp (-(3 / 32 : ℝ) * (β * aBlockUV) * ρ ^ 2) :=
    add_pos
      (mul_pos (mul_pos (haarChartConst_pos H hCl) (Real.exp_pos _))
        (pow_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) hβa_pos)) m))
      (Real.exp_pos _)
  have hrc_pos : 0 < r_w / (2 * Real.sqrt ((m : ℝ) + 1)) :=
    div_pos hrw_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  have hZlo_pos : 0 < haarChartConst H hCl *
      Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * (β * aBlockUV) * r_w ^ 3)) *
      gaussCubeZ m (β * aBlockUV) (r_w / (2 * Real.sqrt ((m : ℝ) + 1))) :=
    mul_pos (mul_pos (haarChartConst_pos H hCl) (Real.exp_pos _))
      (gaussCubeZ_pos_and_bounds m hβa_pos hrc_pos).1
  refine ⟨_, _, ?_, ?_, hb0.1, hb0.2⟩
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (pow_nonneg (haarChartConst_pos H hCl).le _) (Real.exp_pos _).le)
        (pow_nonneg (inv_nonneg.mpr hZhi_pos.le) _))
      (pow_nonneg (le_max_left (0 : ℝ) _) m)
  · exact mul_pos (mul_pos (pow_pos (haarChartConst_pos H hCl) _) (Real.exp_pos _))
      (pow_pos (inv_pos.mpr hZlo_pos) _)

/-- `K5`: Canonical one-step constructor placing blocked bare Wilson inside
    `SchurUVTargetBall G L β_target M₀`. -/
theorem k5_oneStep_curved_decomp_mem_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] [NeZero (2 * M₀)] (hM₀ : 7 ≤ M₀)
    {β_bare a₀ β_orth β_target c_rect δ₀ : ℝ}
    (hβ_bare : 0 < β_bare) (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 8)
    (hβ_lo : betaUVFloor G L ≤ β_orth) (hβ_hi : β_orth ≤ β_target)
    (hcrect : |c_rect| ≤ 4 * cRectGenUV G L / β_orth)
    (hδ₀ : 0 < δ₀) :
    let s := L.carrier.wilsonPlaq
    let hs := L.carrier.continuous_wilsonPlaq
    let W_fluct_h := oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
      s β_bare a₀ β_orth c_rect
    let W_fluct_f := oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
      s β_bare a₀ β_orth c_rect
    let Φ_loc := extractedPatchPotential W_fluct_f
    let W_pin_h := pinnedMobiusActivity W_fluct_h M₀
    let W_pin_f := pinnedMobiusActivity W_fluct_f M₀
    let K_poly_h : Finset (Site4D (boxHalf4D M₀)) → ℝ := fun γ ↦ supAbsOnLinks (W_pin_h γ)
    let K_poly_f : Finset (Site4D (boxFull4D M₀)) → ℝ := fun γ ↦ supAbsOnLinks (W_pin_f γ)
    let R_raw_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
      (localPatchAction4D (extractedPatchPotential W_fluct_h) U - localPatchAction4D Φ_loc U) +
        extractedWrapRemainder W_fluct_h M₀ U
    let R_raw_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
      Real.log (W_fluct_f (fun _ ↦ 1) / (W_fluct_h (fun _ ↦ 1)) ^ 2) +
        extractedWrapRemainder W_fluct_f M₀ V
    let R_cut_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
      fun U ↦ coarseSmallFieldCutoff s δ₀ U * R_raw_h U
    let R_cut_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
      fun V ↦ coarseSmallFieldCutoff s δ₀ V * R_raw_f V
    let S_cl_h := S_cl_step (Nc := boxHalf4D M₀) s a₀ (S_cl_zero (N := boxHalf4D (2 * M₀)) s)
    let S_cl_f := S_cl_step (Nc := boxFull4D M₀) s a₀ (S_cl_zero (N := boxFull4D (2 * M₀)) s)
    let base_h := dressedBoltzmann4D s 0 c_rect
      (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
        pinnedLongPolymerAction4D W_pin_h U')
    let base_f := dressedBoltzmann4D s 0 c_rect
      (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
        pinnedLongPolymerAction4D W_pin_f V')
    let z_half := W_fluct_h (fun _ ↦ 1)
    let E_lf_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
      (stepSmallFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U -
        z_half * base_h U * Real.exp (R_cut_h U)) +
      stepLargeFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
        s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U
    let E_lf_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
      (stepSmallFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V -
        z_half ^ 2 * base_f V * Real.exp (R_cut_f V)) +
      stepLargeFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
        s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V
    (∀ p : PatchLinkIdx 2 → G,
      |Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) →
    Aperanton.Measure.OscBound Φ_loc
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) →
    polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀)) K_poly_f ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)) →
    polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀)) K_poly_h ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)) →
    (∀ U : Link4D (boxHalf4D M₀) → G,
      (∀ p : Plaquette4D (boxHalf4D M₀), s 1 - s (plaquetteHolonomy4D U p) < 2 * δ₀) →
      |R_raw_h U| ≤ 1 / 2560) →
    (∀ V : Link4D (boxFull4D M₀) → G,
      (∀ p : Plaquette4D (boxFull4D M₀), s 1 - s (plaquetteHolonomy4D V p) < 2 * δ₀) →
      |R_raw_f V| ≤ 1 / 1280) →
    (∫ U, |E_lf_tot_h U| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
      (1 / 5120 : ℝ) * (z_half * dressedPartition4D G s 0 c_rect (boxHalf4D M₀)
        (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
          pinnedLongPolymerAction4D W_pin_h U' + R_cut_h U')) →
    (∫ V, |E_lf_tot_f V| ∂(linkHaar4D G (boxFull4D M₀))) ≤
      (1 / 2560 : ℝ) * (z_half ^ 2 * dressedPartition4D G s 0 c_rect (boxFull4D M₀)
        (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
          pinnedLongPolymerAction4D W_pin_f V' + R_cut_f V')) →
    GradedBridgeReduction4D.blockAlong G hs [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G hs β_bare) ∈
      SchurUVTargetBall G L β_target M₀ :=
  schurDressedTube_oneStep_of_curved_decomp G L hM₀ hβ_bare ha₀_pos ha₀_le
    hβ_lo hβ_hi hcrect hδ₀

end Aperanton.Probes.CurvedSchurSaddlePushforward4D
