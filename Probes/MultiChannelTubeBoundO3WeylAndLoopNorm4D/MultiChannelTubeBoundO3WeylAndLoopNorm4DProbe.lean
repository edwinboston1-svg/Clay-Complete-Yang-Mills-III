/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

/-!
# Known-Answer Probe for `Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D`

Compiled under `LINTSET=1` (`mathlibStandardSet`) and the default heartbeat limit.

Known answers on concrete objects:
- `K1`: `mcLoopCenteredRenormTower_expect_eq_zero` on `SU2Group`, `cube4 4`, `β = 2`, at six
  channels (three primary tags, one `curvQuad`, one `DisplacedPlaqMonomial4D`, one
  `ClosedLoopPoly4D`): the expectation is `0`.
- `K2b`: `loopPoly_schwartz_ball_rescaling` (a theorem of `MultiChannelContinuumDischarges4D`,
  whose conclusion is the pair of norm hypotheses `clayComplete_rescale_loopPoly` asks for) on a
  concrete family in `EuclideanSpace ℂ (Fin 2)`. It has no parameter.
- `K3`: `spatialReflMat4D_props` for `k = 0, 1, 2`, `swap12Neg3SO3` (`det = 1`), and
  `radialBump_o3_invariant` on the bump `radialBump (1 / 2) _ (2 • basisVec4 0)`.
- `K4`: `linearIndependent_of_strictly_diag_dominant_gram` on a strictly diagonally dominant
  triple of `EuclideanSpace ℂ (Fin 3)` that is not orthogonal, beside the module's own
  `nonStrict_diag_dominant_gram_counterexample`.

An instance on an object the library does not have:
- `K2a`: `clayComplete_rescale_loopPoly` at the factor `1`, for a
  `Q : ClayCompleteYangMills4D SU2Group _`. The library has no such `Q`. What `K2a` shows is that
  the theorem's two norm hypotheses at the factor `1` are `Q`'s own two fields, and what the
  theorem then returns. It is not a known answer on an object.

The statements of the four controls are false, each by a compiled countermodel:
- `K5` (control `Forged1`: the scalar field has mean `1`): the constant field `1`.
- `K6` (control `Forged2`: mean `0` at the site `0` alone): the field that is `0` at the site
  `0` and `1` at every other site.
- `K7` (control `Forged3`: dominance that is not strict): the module's own counterexample.
- `K8` (control `Forged4`: dominance asked of nonzero vectors alone): the family `(0)`.
`K5` and `K6` use `unitTower`, an inhabitant of `CurvatureRenormTower4D`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagTimeGap Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

noncomputable section

/-- **`K1` (`k1_su2_cube4_loop_centered_tower_expect_zero`):**
    Concrete 4D `SU(2)` lattice-measure verification (`cube4 4`, `β = 2`) of
    `mcLoopCenteredRenormTower_expect_eq_zero` across primary tags, displaced-plaquette monomials,
    and closed-loop polynomials. -/
theorem k1_su2_cube4_loop_centered_tower_expect_zero
    (base : CurvatureRenormTower4D) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let N_lat : ℕ → ℕ := fun _ ↦ 4
    let β_lat : ℕ → ℝ := fun _ ↦ 2
    let φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ :=
      fun m ↦ rescaledCubeField L2.carrier 1 (β_lat m) (cube4 (N_lat m))
    let P_loop := mcLoopCenteredRenormTower4D L2.carrier L2.carrier.rep N_lat β_lat base
    let w₀ : DisplacedPlaqMonomial4D := [(0, 0, 1)]
    let p₀ : ClosedLoopPoly4D := [(0, [(0, true), (1, true), (0, false), (1, false)], false)]
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedTag4D .scalar0pp) 0 x) = 0) ∧
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedTag4D .pseudoscalar0mp) 0 x) = 0) ∧
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedTag4D (.stress2pp 0 1)) 0 x) = 0) ∧
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedTag4D (.curvQuad 0 1 2 3)) 0 x) = 0) ∧
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedPoly4D w₀) 0 x) = 0) ∧
    (∀ x : Site4D (cube4 4),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
        (latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_loop
          (embedLoopPoly4D p₀) 0 x) = 0) := by
  intro L2 N_lat β_lat φ_0pp P_loop w₀ p₀
  have hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x) := fun m x ↦
    cont_aff _ _ (fun y ↦ continuous_plaqCubeCellField L2.carrier.continuous_wilsonPlaq y) x
  have hmean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D SU2Group L2.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0 := by
    intro m x
    unfold φ_0pp rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub SU2Group L2.carrier.continuous_wilsonPlaq
        (β_lat m) (cube4 (N_lat m))
        (continuous_plaqCubeCellField L2.carrier.continuous_wilsonPlaq x) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const SU2Group L2.carrier.continuous_wilsonPlaq
        (β_lat m) (cube4 (N_lat m)),
      ymExpect4D_site_const (G := SU2Group) (N := cube4 (N_lat m)) L2.carrier.wilsonPlaq (β_lat m)
        (plaqCubeCellField L2.carrier.wilsonPlaq)
        (plaqCubeCellField_shift L2.carrier.wilsonPlaq) x,
      sub_self, mul_zero]
  have hall := (mcLoopCenteredRenormTower_expect_eq_zero L2.carrier L2.carrier.rep N_lat β_lat base
    φ_0pp hcont hmean0).1
  exact ⟨fun x ↦ hall (embedTag4D .scalar0pp) 0 x,
    fun x ↦ hall (embedTag4D .pseudoscalar0mp) 0 x,
    fun x ↦ hall (embedTag4D (.stress2pp 0 1)) 0 x,
    fun x ↦ hall (embedTag4D (.curvQuad 0 1 2 3)) 0 x,
    fun x ↦ hall (embedPoly4D w₀) 0 x,
    fun x ↦ hall (embedLoopPoly4D p₀) 0 x⟩

/-- `Q` with its loop channels rescaled by the factor `1`. The two norm hypotheses that
    `clayCompleteRescaleLoopPoly` asks for at the factor `1` are `Q`'s own two fields. -/
def rescaledByOne (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :
    ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup :=
  clayCompleteRescaleLoopPoly Q (fun _ ↦ 1) (fun _ ↦ one_pos) Q.jw1_local_poly.q_norm
    (fun p hp f hf ↦ by
      simpa only [Complex.ofReal_one, one_smul] using
        Q.jw1_local_poly.hLoopPoly_norm_upper p hp f hf)
    (fun p hp ↦ by
      obtain ⟨R, hR, f, hsupp, hsem, hvac, hlo⟩ := Q.jw1_local_poly.hLoopPoly_norm_lower p hp
      exact ⟨R, hR, f, hsupp, hsem, by simpa only [Complex.ofReal_one, one_smul] using hvac,
        by simpa only [Complex.ofReal_one, one_smul] using hlo⟩)

/-- **`K2a` (`k2a_su2_clayComplete_rescale_loopPoly_by_one`):**
    `clayComplete_rescale_loopPoly` at the factor `1`, for a `Q` the library does not have: the
    grounded core, the asymptotic-freedom clause and `q_norm` are `Q`'s, `Z_loopPoly` is
    `1 * Q`'s, and the primary channel states are `Q`'s. -/
theorem k2a_su2_clayComplete_rescale_loopPoly_by_one
    (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :
    (rescaledByOne Q).toGroundedYangMills4D = Q.toGroundedYangMills4D ∧
    (rescaledByOne Q).jw2_asymptotic_freedom = Q.jw2_asymptotic_freedom ∧
    (rescaledByOne Q).jw1_local_poly.q_norm = Q.jw1_local_poly.q_norm ∧
    (∀ (p : ClosedLoopPoly4D) (m : ℕ),
      (rescaledByOne Q).jw1_local_poly.Z_loopPoly p m =
        1 * Q.jw1_local_poly.Z_loopPoly p m) ∧
    (∀ (t : CurvatureChannelTag4D) (f : SchwartzMap Spacetime4 ℂ),
      (rescaledByOne Q).jw1_local_poly.channelState
          ((rescaledByOne Q).jw1_local_poly.embedTag t) f =
        Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag t) f) := by
  have hresc := clayComplete_rescale_loopPoly Q (fun _ ↦ 1) (fun _ ↦ one_pos)
    Q.jw1_local_poly.q_norm
    (fun p hp f hf ↦ by
      simpa only [Complex.ofReal_one, one_smul] using
        Q.jw1_local_poly.hLoopPoly_norm_upper p hp f hf)
    (fun p hp ↦ by
      obtain ⟨R, hR, f, hsupp, hsem, hvac, hlo⟩ := Q.jw1_local_poly.hLoopPoly_norm_lower p hp
      exact ⟨R, hR, f, hsupp, hsem, by simpa only [Complex.ofReal_one, one_smul] using hvac,
        by simpa only [Complex.ofReal_one, one_smul] using hlo⟩)
  exact ⟨hresc.1, hresc.2.1, hresc.2.2.1, hresc.2.2.2.1, hresc.2.2.2.2.2.1⟩

/-- **`K2b` (`k2b_concrete_loopPoly_schwartz_ball_rescaling`):**
    `loopPoly_schwartz_ball_rescaling` on `EuclideanSpace ℂ (Fin 2)`, the vacuum `(1, 0)` and the
    family `f ↦ (∫ f) • (0, 1)`: positive factors exist with the norm at most `1` on the seminorm
    ball and at least `1 / 2` at some test function of compact support. No parameter. -/
theorem k2b_concrete_loopPoly_schwartz_ball_rescaling :
    ∃ (α_loop : ClosedLoopPoly4D → ℝ),
      (∀ p : ClosedLoopPoly4D, 0 < α_loop p) ∧
      let H := EuclideanSpace ℂ (Fin 2)
      let Ω : H := WithLp.toLp 2 ![1, 0]
      let e₁ : H := WithLp.toLp 2 ![0, 1]
      let ch_loop : ClosedLoopPoly4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H) :=
        fun _ ↦ (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₁).comp
          (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime4))
      (∀ p : ClosedLoopPoly4D,
        IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (5 * (fullChanDim4D (embedLoopPoly4D p) + 1),
            5 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖(α_loop p • ch_loop p) f - ⟪Ω, (α_loop p • ch_loop p) f⟫_ℂ • Ω‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D,
        IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (5 * (fullChanDim4D (embedLoopPoly4D p) + 1),
            5 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω, (α_loop p • ch_loop p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖(α_loop p • ch_loop p) f‖) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let Ω : H := WithLp.toLp 2 ![1, 0]
  let e₁ : H := WithLp.toLp 2 ![0, 1]
  have hΩ_norm : ‖Ω‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Ω, Fin.sum_univ_two]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have hΩe1 : ⟪Ω, e₁⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]; simp [Ω, e₁, Fin.sum_univ_two]
  let ch_loop : ClosedLoopPoly4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H) :=
    fun _ ↦ (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₁).comp
      (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime4))
  have horth : ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ), ⟪Ω, ch_loop p f⟫_ℂ = 0 := by
    intro p f
    change ⟪Ω, (∫ x : Spacetime4, f x) • e₁⟫_ℂ = 0
    rw [inner_smul_right, hΩe1, mul_zero]
  have hbd : ∀ p : ClosedLoopPoly4D,
      IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
      ∃ C_up : ℝ, 0 < C_up ∧ ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖ch_loop p f‖ ≤ C_up *
          (Finset.Iic (5 * (fullChanDim4D (embedLoopPoly4D p) + 1),
            5 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
    intro p _
    let I5 : ℝ := ∫ x : Spacetime4, (1 + ‖x‖) ^ (-(5 : ℝ))
    have hI5_nn : 0 ≤ I5 := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    refine ⟨(2 : ℝ) ^ 5 * I5 + 1, by positivity, fun f ↦ ?_⟩
    have h1 : ‖ch_loop p f‖ = ‖∫ x : Spacetime4, f x‖ := by
      change ‖(∫ x : Spacetime4, f x) • e₁‖ = _
      rw [norm_smul, he1_norm, mul_one]
    rw [h1]
    let S5 : ℝ := (Finset.Iic ((5, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ Spacetime4 ℂ) f
    have hdom : Integrable (fun x : Spacetime4 ↦ ((2 : ℝ) ^ 5 * S5) * (1 + ‖x‖) ^ (-(5 : ℝ)))
        volume := by
      have h5 : Integrable (fun x : Spacetime4 ↦ (1 + ‖x‖) ^ (-(5 : ℝ))) volume := by
        refine integrable_one_add_norm ?_
        have hfr : Module.finrank ℝ Spacetime4 = 4 := by simp [Spacetime4]
        rw [hfr]; norm_num
      exact h5.const_mul _
    have hpt : ∀ x : Spacetime4, ‖f x‖ ≤ ((2 : ℝ) ^ 5 * S5) * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
      intro x
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hf5 : (1 + ‖x‖) ^ 5 * ‖f x‖ ≤ (2 : ℝ) ^ 5 * S5 := by
        have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (5, 0))
          (k := 5) (n := 0) le_rfl le_rfl f x
        rw [norm_iteratedFDeriv_zero] at h; exact h
      calc ‖f x‖ = ((1 + ‖x‖) ^ 5 * ‖f x‖) * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
            rw [Real.rpow_neg h1x.le, Real.rpow_ofNat]; field_simp [h1x.ne']
        _ ≤ ((2 : ℝ) ^ 5 * S5) * (1 + ‖x‖) ^ (-(5 : ℝ)) :=
            mul_le_mul_of_nonneg_right hf5 (Real.rpow_nonneg h1x.le _)
    have hint_le : ‖∫ x : Spacetime4, f x‖ ≤ ((2 : ℝ) ^ 5 * I5) * S5 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : (∫ x : Spacetime4, ‖f x‖) ≤
          ∫ x : Spacetime4, ((2 : ℝ) ^ 5 * S5) * (1 + ‖x‖) ^ (-(5 : ℝ)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
          (Eventually.of_forall hpt)
      rw [integral_const_mul] at hmono
      refine hmono.trans_eq ?_; dsimp [I5]; ring
    have hS5_le : S5 ≤ (Finset.Iic (5 * (fullChanDim4D (embedLoopPoly4D p) + 1),
        5 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
      refine Seminorm.finset_sup_apply_le (apply_nonneg _ f) fun kl hkl ↦ ?_
      rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hk, hl⟩
      have hmem : kl ∈ Finset.Iic (5 * (fullChanDim4D (embedLoopPoly4D p) + 1),
          5 * (fullChanDim4D (embedLoopPoly4D p) + 1)) :=
        Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩)
      exact Seminorm.le_def.mp
        (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) hmem) f
    calc ‖∫ x : Spacetime4, f x‖
        ≤ ((2 : ℝ) ^ 5 * I5) * S5 := hint_le
      _ ≤ ((2 : ℝ) ^ 5 * I5 + 1) * S5 := by
          have hS5_nn : 0 ≤ S5 := apply_nonneg _ f
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hS5_le (by positivity)
  have hexc : ∀ p : ClosedLoopPoly4D,
      IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
      ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧ ch_loop p f₀ ≠ 0 := by
    intro p _
    refine ⟨1, one_pos, nbump 1 one_pos, fun v hv ↦ (lt_of_nbump_ne_zero one_pos hv).le, ?_⟩
    change (∫ x : Spacetime4, nbump 1 one_pos x) • e₁ ≠ 0
    rw [integral_nbump 1 one_pos, one_smul]
    intro h0
    have h1 := congrArg norm h0
    rw [he1_norm, norm_zero] at h1
    exact one_ne_zero h1
  obtain ⟨α_loop, hα_pos, hup, hlo⟩ := loopPoly_schwartz_ball_rescaling
    su2IsCompactConnectedSimpleLieGroup.carrier.rep Ω hΩ_norm 5 ch_loop horth hbd hexc
  exact ⟨α_loop, hα_pos, hup, hlo⟩

/-- **`K3` (`k3_spatialRefl_o3_swap12Neg3_and_radialBump_invariance`):**
    Concrete verification of `spatialReflMat4D 0, 1, 2` (`det = -1`, involution, fixes
    `basisVec4 0`), `swap12Neg3SO3` (`det = +1`), and `radialBump_o3_invariant` at `r = 1 / 2`,
    `t₀ = 2`. -/
theorem k3_spatialRefl_o3_swap12Neg3_and_radialBump_invariance :
    (∀ k : Fin 3,
      (spatialReflMat4D k).1.det = -1 ∧
      spatialReflMat4D k * spatialReflMat4D k = 1 ∧
      Matrix.mulVec (spatialReflMat4D k).1 (basisVec4 0) = basisVec4 0) ∧
    (swap12Neg3SO3.1.det = 1) ∧
    let f := radialBump (1 / 2) (by norm_num) ((2 : ℝ) • basisVec4 0)
    f ((2 : ℝ) • basisVec4 0) ≠ 0 ∧
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (5 / 2 : ℝ) ^ 2) ∧
    (∀ v : Spacetime4, f v ≠ 0 → (3 / 2 : ℝ) ≤ v 0) ∧
    (∀ (k : Fin 3) (v : Spacetime4), f (Matrix.mulVec (spatialReflMat4D k).1 v) = f v) ∧
    (∀ v : Spacetime4, f (Matrix.mulVec swap12Neg3Lorentz.mat v) = f v) := by
  have hrb := radialBump_o3_invariant (r := 1 / 2) (by norm_num) (2 : ℝ)
  have h52 : (|(2 : ℝ)| + 1 / 2) = (5 / 2 : ℝ) := by norm_num
  have h32 : (2 : ℝ) - 1 / 2 = (3 / 2 : ℝ) := by norm_num
  refine ⟨fun k ↦ ⟨(spatialReflMat4D_props k).2.1, (spatialReflMat4D_props k).2.2.1,
      (spatialReflMat4D_props k).2.2.2.1⟩,
    swap12Neg3SO3.2.2, hrb.1, ?_, ?_, hrb.2.2.2.1, hrb.2.2.2.2⟩
  · intro v hv; simpa only [h52] using hrb.2.1 v hv
  · intro v hv; simpa only [h32] using hrb.2.2.1 v hv

/-- **`K4` (`k4_gram_strict_diag_dominance_3d_and_nonstrict_foil`):**
    `linearIndependent_of_strictly_diag_dominant_gram` on a strictly diagonally dominant family
    of three vectors of `EuclideanSpace ℂ (Fin 3)` that is not orthogonal (off-diagonal sums
    `1`, `2`, `1` against squared norms `4`, `17 / 4`, `17 / 4`), beside the module's
    counterexample for `≤`. -/
theorem k4_gram_strict_diag_dominance_3d_and_nonstrict_foil :
    let v : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
      ![WithLp.toLp 2 ![2, 0, 0],
        WithLp.toLp 2 ![1 / 2, 2, 0],
        WithLp.toLp 2 ![0, 1 / 2, 2]]
    LinearIndependent ℂ v ∧
    ((∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        ‖⟪((fun _ : Fin 2 ↦ (1 : ℂ)) i), ((fun _ : Fin 2 ↦ (1 : ℂ)) j)⟫_ℂ‖ ≤
          ‖((fun _ : Fin 2 ↦ (1 : ℂ)) i)‖ ^ 2) ∧
      ¬ LinearIndependent ℂ (fun _ : Fin 2 ↦ (1 : ℂ))) := by
  intro v
  have h01 : ⟪v 0, v 1⟫_ℂ = (1 : ℂ) := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have h02 : ⟪v 0, v 2⟫_ℂ = 0 := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have h10 : ⟪v 1, v 0⟫_ℂ = (1 : ℂ) := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have h12 : ⟪v 1, v 2⟫_ℂ = (1 : ℂ) := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have h20 : ⟪v 2, v 0⟫_ℂ = 0 := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have h21 : ⟪v 2, v 1⟫_ℂ = (1 : ℂ) := by
    apply Complex.ext <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three]
  have hn0 : ‖v 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [v]
  have hn1 : ‖v 1‖ ^ 2 = 17 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [v]
  have hn2 : ‖v 2‖ ^ 2 = 17 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [v]
  have hd0 : ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖⟪v 0, v j⟫_ℂ‖ < ‖v 0‖ ^ 2 := by
    have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [he, Finset.sum_pair (by decide), h01, h02, hn0]; norm_num
  have hd1 : ∑ j ∈ Finset.univ.erase (1 : Fin 3), ‖⟪v 1, v j⟫_ℂ‖ < ‖v 1‖ ^ 2 := by
    have he : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    rw [he, Finset.sum_pair (by decide), h10, h12, hn1]; norm_num
  have hd2 : ∑ j ∈ Finset.univ.erase (2 : Fin 3), ‖⟪v 2, v j⟫_ℂ‖ < ‖v 2‖ ^ 2 := by
    have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [he, Finset.sum_pair (by decide), h20, h21, hn2]; norm_num
  refine ⟨linearIndependent_of_strictly_diag_dominant_gram v fun i ↦ ?_,
    nonStrict_diag_dominant_gram_counterexample⟩
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- A renormalisation tower with every factor `1`, no mixing and no subtraction: an inhabitant
    of `CurvatureRenormTower4D`. -/
def unitTower : CurvatureRenormTower4D where
  r_mix := fun _ ↦ 0
  Z_0mp := fun _ ↦ 1
  hZ_0mp_pos := fun _ ↦ one_pos
  Z_2pp_diag := fun _ ↦ 1
  hZ_2pp_diag_pos := fun _ ↦ one_pos
  Z_2pp_off := fun _ ↦ 1
  hZ_2pp_off_pos := fun _ ↦ one_pos
  Z_trace_mix := fun _ ↦ 1
  c_trace_sub := fun _ ↦ 0
  Z_curvQuad := fun _ _ _ _ _ ↦ 1
  hZ_curvQuad_pos := fun _ _ _ _ _ ↦ one_pos
  curvQuadMix := fun _ _ _ _ _ _ _ _ _ ↦ 0
  c_curvQuad_trace := fun _ _ _ _ _ ↦ 0
  c_curvQuad_sub := fun _ _ _ _ _ ↦ 0
  Z_poly := fun _ _ ↦ 1
  hZ_poly_pos := fun _ _ ↦ one_pos
  polyMix := fun _ _ ↦ []
  hPolyMix_len := fun _ _ _ h ↦ absurd h List.not_mem_nil
  hPolyMix_rad := fun _ _ _ h ↦ absurd h List.not_mem_nil
  c_poly := fun _ _ ↦ 0
  Z_loopPoly := fun _ _ ↦ 1
  hZ_loopPoly_pos := fun _ _ ↦ one_pos
  loopPolyMix := fun _ _ ↦ []
  hLoopPolyMix_rad := fun _ _ _ h ↦ absurd h List.not_mem_nil
  c_loopPoly := fun _ _ ↦ 0
  Z_auxLoop := fun _ _ ↦ 1
  hZ_auxLoop_pos := fun _ _ ↦ one_pos
  auxLoopMix := fun _ _ ↦ []
  hAuxLoopMix_rad := fun _ _ _ h ↦ absurd h List.not_mem_nil
  c_auxLoop := fun _ _ ↦ 0

/-- The mean of a constant on `SU(2)`, `cube4 4`, `β = 2` is that constant. -/
theorem su2_cube4_expect_const (c : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 (cube4 4)
      (fun _ ↦ c) = c :=
  Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 2 (cube4 4) c

/-- **`K5` (`k5_forged1_bent_statement_is_false`):**
    The statement of control `Forged1` is false: the constant field `1` is continuous and has
    mean `1`, and the scalar channel of the tower built on it is that field, of mean `1`. -/
theorem k5_forged1_bent_statement_is_false :
    ¬ ∀ (base : CurvatureRenormTower4D)
        (φ_0pp : ∀ m : ℕ, Site4D (cube4 ((fun _ : ℕ ↦ 4) m)) →
          (Link4D (cube4 ((fun _ : ℕ ↦ 4) m)) → SU2Group) → ℝ),
        (∀ (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))), Continuous (φ_0pp m x)) →
        (∀ (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))),
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m)) (φ_0pp m x) = 1) →
        ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))),
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m))
            (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
              su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) φ_0pp
              (mcLoopCenteredRenormTower4D su2IsCompactConnectedSimpleLieGroup.carrier
                su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) (fun _ ↦ 2) base)
              α m x) = 0 := by
  intro h
  let φ : ∀ _ : ℕ, Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ := fun _ _ _ ↦ 1
  have h0 := h unitTower φ (fun _ _ ↦ continuous_const) (fun _ _ ↦ su2_cube4_expect_const 1)
    (embedTag4D .scalar0pp) 0 0
  have h0' : ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2
      (cube4 4) (fun _ ↦ (1 : ℝ)) = 0 := h0
  rw [su2_cube4_expect_const 1] at h0'
  exact one_ne_zero h0'

/-- **`K6` (`k6_forged2_bent_statement_is_false`):**
    The statement of control `Forged2` is false: the field that is the constant `0` at the site
    `0` and the constant `1` at every other site is continuous and has mean `0` at the site `0`,
    and at the site `(1, 1, 1, 1)` the scalar channel is the constant `1`, of mean `1`. -/
theorem k6_forged2_bent_statement_is_false :
    ¬ ∀ (base : CurvatureRenormTower4D)
        (φ_0pp : ∀ m : ℕ, Site4D (cube4 ((fun _ : ℕ ↦ 4) m)) →
          (Link4D (cube4 ((fun _ : ℕ ↦ 4) m)) → SU2Group) → ℝ),
        (∀ (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))), Continuous (φ_0pp m x)) →
        (∀ m : ℕ,
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m)) (φ_0pp m 0) = 0) →
        ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 ((fun _ : ℕ ↦ 4) m))),
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            ((fun _ : ℕ ↦ (2 : ℝ)) m) (cube4 ((fun _ : ℕ ↦ 4) m))
            (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
              su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) φ_0pp
              (mcLoopCenteredRenormTower4D su2IsCompactConnectedSimpleLieGroup.carrier
                su2IsCompactConnectedSimpleLieGroup.carrier.rep (fun _ ↦ 4) (fun _ ↦ 2) base)
              α m x) = 0 := by
  classical
  intro h
  let x₁ : Site4D (cube4 4) := fun _ ↦ 1
  have hx₁ : x₁ ≠ 0 := by
    intro hx
    have h4 : (1 : ZMod 4) = 0 := congrFun hx 0
    exact absurd h4 (by decide)
  let φ : ∀ _ : ℕ, Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ :=
    fun _ x _ ↦ if x = 0 then 0 else 1
  have hφ0 : ∀ m : ℕ, φ m 0 = fun _ ↦ 0 := fun m ↦ by funext _; simp [φ]
  have hφ1 : φ 0 x₁ = fun _ ↦ 1 := by funext _; simp [φ, hx₁]
  have hbad : ∀ m : ℕ,
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 (cube4 4)
        (φ m 0) = 0 := fun m ↦ by rw [hφ0 m]; exact su2_cube4_expect_const 0
  have h0 := h unitTower φ (fun _ _ ↦ continuous_const) hbad (embedTag4D .scalar0pp) 0 x₁
  have h0' : ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2
      (cube4 4) (φ 0 x₁) = 0 := h0
  rw [hφ1, su2_cube4_expect_const 1] at h0'
  exact one_ne_zero h0'

/-- **`K7` (`k7_forged3_bent_statement_is_false`):**
    The statement of control `Forged3` is false, by the module's own counterexample: the family
    `(1, 1)` of `ℂ` meets dominance with `≤` and is not linearly independent. -/
theorem k7_forged3_bent_statement_is_false :
    ¬ ∀ v : Fin 2 → ℂ,
        (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ ≤ ‖v i‖ ^ 2) →
          LinearIndependent ℂ v := fun h ↦
  nonStrict_diag_dominant_gram_counterexample.2
    (h (fun _ ↦ (1 : ℂ)) nonStrict_diag_dominant_gram_counterexample.1)

/-- **`K8` (`k8_forged4_bent_statement_is_false`):**
    The statement of control `Forged4` is false: the family `(0)` of `ℂ` has no nonzero member,
    so dominance asked of nonzero members holds, and it is not linearly independent. -/
theorem k8_forged4_bent_statement_is_false :
    ¬ ∀ v : Fin 1 → ℂ,
        (∀ i : Fin 1, v i ≠ 0 → ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) →
          LinearIndependent ℂ v := fun h ↦
  (h (fun _ ↦ 0) (fun _ hi ↦ absurd rfl hi)).ne_zero 0 rfl

end

end Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DProbe
