/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOffDiagExtraction4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Known-Answer Verification Suite (`K1`–`K4`) for `Aperanton.MultiChannelOffDiagExtraction4D`

1. `K1` (`k1_su2_two_channel_mixed_offDiag_exact`):
   Instantiates `exists_subseq_mixed_offDiag_limit` on `SU2Group` with `ι = Bool` and constant
   channels `φ_m false _ _ = 2`, `φ_m true _ _ = -3`, reconciling `S_mix 2 ![false, true] F₂`.
2. `K2` (`k2_schwartz_ball_rescaling_point_eval_two_dim`):
   Instantiates `schwartz_ball_rescaling_pin` on `EuclideanSpace ℂ (Fin 2)` at `Q = 0`.
3. `K3` (`k3_centered_product_two_and_three_factors_exact`):
   Checks `centeredProduct_eq_combo` explicitly at lengths `2` and `3`.
4. `K4` (`k4_su2_plaq_and_su3_loop_centered_combo_exact`):
   Verifies `displacedPlaq_centeredProduct_eq_combo` on `SU2Group` and
   `closedLoop_centeredProduct_eq_combo` on `SU3Group`.
-/

set_option autoImplicit false

section MultiChannelOSHilbertProbeSuite

open Filter Set Topology MeasureTheory Metric Finset
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D

/-- **K1 (`k1_su2_two_channel_mixed_offDiag_exact`):**
    Concrete two-channel `SU(2)` evaluation of `exists_subseq_mixed_offDiag_limit` on `ι = Bool`
    with `φ false = 2` and `φ true = -3`. -/
theorem k1_su2_two_channel_mixed_offDiag_exact
    (F₂ : OffDiagSchwartzSubmodule 2) (F₀ : OffDiagSchwartzSubmodule 0) :
    ∃ (ν : ℕ → ℕ) (S_mix : ∀ n : ℕ, (Fin n → Bool) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      StrictMono ν ∧
      S_mix 0 Fin.elim0 F₀ = F₀.1 0 ∧
      S_mix 2 ![false, true] F₂ = (-6 : ℂ) * ∫ x : SpacetimeN 2, F₂.1 x := by
  let N_lat : ℕ → ℕ := fun m ↦ 2 * (m + 1) ^ 2
  let a_lat : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let β_lat : ℕ → ℝ := fun m ↦ (m : ℝ)
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨by dsimp [N_lat]; positivity⟩
  let φ_m : Bool → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ :=
    fun b _ _ _ ↦ if b then -3 else 2
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by dsimp [a_lat]; positivity
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop := by
    have hlin : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
    refine hlin.congr fun m ↦ ?_
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    dsimp [N_lat, a_lat]
    push_cast
    field_simp [hm1]
  have hcorr_eq : ∀ (m n : ℕ) (αs : Fin n → Bool) (y : SpacetimeN n),
      latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ_m (αs i) m) y =
      ∏ i : Fin n, (if αs i then (-3 : ℝ) else 2) := by
    intro m n αs y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    dsimp only [φ_m]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const SU2Group
      su2GaugeCarrier.continuous_wilsonPlaq (β_lat m) (cube4 (N_lat m)) _
  let M_shell : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ := fun n _ _ ↦ (3 : ℝ) ^ n
  have hM_shell : ∀ (n : ℕ) (αs : Fin n → Bool) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) n (fun i ↦ φ_m (αs i) m) y| ≤ M_shell n αs δ := by
    intro n αs _ _
    refine Filter.Eventually.of_forall fun m y _ _ ↦ ?_
    rw [hcorr_eq m n αs y, Finset.abs_prod]
    calc (∏ i : Fin n, |if αs i then (-3 : ℝ) else 2|)
        ≤ ∏ _i : Fin n, (3 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
          cases αs i <;> norm_num
      _ = (3 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨ν, hν, S_mix, hconv, _, _, hzero, _, _⟩ :=
    exists_subseq_mixed_offDiag_limit N_lat a_lat β_lat ha_pos ha_zero hIR
      su2GaugeCarrier.continuous_wilsonPlaq φ_m
      (fun _ _ _ ↦ continuous_const) (fun _ _ _ _ _ ↦ rfl) M_shell hM_shell
  refine ⟨ν, S_mix, hν, hzero Fin.elim0 F₀, ?_⟩
  have hlat2 : ∀ k : ℕ,
      latticeMixedSchwinger su2GaugeCarrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) 2 (fun i ↦ φ_m (![false, true] i) (ν k)) F₂.1 =
      (-6 : ℂ) * ∫ x : SpacetimeN 2, F₂.1 x := by
    intro k
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hc2 : ∀ x : SpacetimeN 2,
        ((latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) 2 (fun i ↦ φ_m (![false, true] i) (ν k)) x : ℝ) : ℂ) = (-6 : ℂ) := by
      intro x
      rw [hcorr_eq, Fin.prod_univ_two]
      norm_num
    simp_rw [hc2, integral_mul_const, mul_comm]
  exact tendsto_nhds_unique (hconv 2 ![false, true] F₂)
    (tendsto_const_nhds.congr fun k ↦ (hlat2 k).symm)

/-- Continuous linear point evaluation `f ↦ f 0` on `SchwartzMap Spacetime4 ℂ`. -/
noncomputable def evalZeroSchwartz4D : SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let L₀ : SchwartzMap Spacetime4 ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hbd : ∀ f : SchwartzMap Spacetime4 ℂ, ‖L₀ f‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := fun f ↦ by
      have h0 := SchwartzMap.le_seminorm ℂ 0 0 f 0
      rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    refine continuous_of_continuousAt_zero L₀ ?_
    unfold ContinuousAt
    rw [map_zero]
    have hcont : Continuous (SchwartzMap.seminorm ℂ 0 0 : SchwartzMap Spacetime4 ℂ → ℝ) :=
      (schwartz_withSeminorms ℂ Spacetime4 ℂ).continuous_seminorm (0, 0)
    exact squeeze_zero_norm hbd (by simpa using hcont.tendsto 0)

/-- **K2 (`k2_schwartz_ball_rescaling_point_eval_two_dim`):**
    Concrete Hilbert-space verification of `schwartz_ball_rescaling_pin` on
    `EuclideanSpace ℂ (Fin 2)` at `Q = 0`. -/
theorem k2_schwartz_ball_rescaling_point_eval_two_dim :
    let _Ω : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let Ψ : SchwartzMap Spacetime4 ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ContinuousLinearMap.smulRight evalZeroSchwartz4D ((100 : ℂ) • e₁)
    ∃ (α_scale R : ℝ) (_ : 0 < α_scale) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      (Finset.Iic ((0, 0) : ℕ × ℕ)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
      (1 / 2 : ℝ) ≤ ‖(α_scale • Ψ) f‖ ∧
      ‖(α_scale • Ψ) f‖ ≤ 1 := by
  intro Ω e₁ Ψ
  have hΩ_norm : ‖Ω‖ = 1 := by simp [Ω]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have horth_e : ⟪Ω, e₁⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Ω, e₁, dotProduct]
  have h_orth : ∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω, Ψ f⟫_ℂ = 0 := fun f ↦ by
    dsimp [Ψ]
    rw [inner_smul_right, inner_smul_right, horth_e, mul_zero, mul_zero]
  have h_bound : ∃ C_up : ℝ, 0 < C_up ∧
      ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖Ψ f‖ ≤ C_up * (Finset.Iic ((0, 0) : ℕ × ℕ)).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
    refine ⟨100, by norm_num, fun f ↦ ?_⟩
    dsimp [Ψ, evalZeroSchwartz4D]
    have h100 : ‖(100 : ℂ)‖ = (100 : ℝ) := by norm_num
    rw [norm_smul, norm_smul, he₁_norm, mul_one, h100, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h0 := SchwartzMap.le_seminorm ℂ 0 0 f 0
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    have hIic0 : Finset.Iic ((0, 0) : ℕ × ℕ) = {(0, 0)} := by
      ext ⟨a, b⟩
      simp [Prod.le_def]
    rw [hIic0, Finset.sup_singleton]
    exact h0
  have h_nontriv : ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧ Ψ f₀ ≠ 0 := by
    let f₀ : SchwartzMap Spacetime4 ℂ := cutoffSchwartz4D boxPlateauSchwartz4D 0
    refine ⟨4, by norm_num, f₀, ?_, ?_⟩
    · intro v hv
      simpa using cutoffSchwartz4D_euclidNormSq4_le boxPlateauSchwartz4D 0 v hv
    · have hf0 : f₀ 0 = 1 := by
        dsimp [f₀]
        rw [cutoffSchwartz4D_apply, cutoffRaw4D, smul_zero, boxPlateauSchwartz4D_apply]
        have h1 : boxPlateauRaw4D 0 = 1 := by
          unfold boxPlateauRaw4D axisPlateau1D
          simp only [Pi.zero_apply]
          have hp :
              (∏ _μ : Fin 4, Real.smoothTransition (2 - 0) * Real.smoothTransition (2 + 0)) = 1 :=
              by
            refine Finset.prod_eq_one fun _ _ ↦ ?_
            rw [sub_zero, add_zero, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
          rw [hp, Complex.ofReal_one]
        rw [h1, one_mul]
      intro hzero
      have hn := congrArg norm hzero
      change ‖(f₀ 0) • ((100 : ℂ) • e₁)‖ = ‖(0 : EuclideanSpace ℂ (Fin 2))‖ at hn
      rw [hf0, one_smul, norm_smul, he₁_norm, mul_one, norm_zero] at hn
      norm_num at hn
  obtain ⟨α_scale, hα_pos, h_upper, R, hR_pos, f, hf_supp, hf_sem, hf_orth, hf_low⟩ :=
    schwartz_ball_rescaling_pin Ω hΩ_norm 0 Ψ h_orth h_bound h_nontriv
  have hf_up : ‖(α_scale • Ψ) f‖ ≤ 1 := by
    have h1 := h_upper f hf_sem
    rwa [hf_orth, zero_smul, sub_zero] at h1
  exact ⟨α_scale, R, hα_pos, hR_pos, f, hf_supp, hf_sem, hf_low, hf_up⟩

/-- **K3 (`k3_centered_product_two_and_three_factors_exact`):**
    Explicit verification of `centeredProduct_eq_combo`, `centeredSublistMix`, and
    `centeredEmptyConst` for two-factor (`[0, 1]`) and three-factor (`[0, 1, 2]`) lists. -/
theorem k3_centered_product_two_and_three_factors_exact
    (val mu : Fin 3 → ℝ) :
    (centeredSublistMix mu ([0, 1] : List (Fin 3))).length = 2 ∧
    (centeredSublistMix mu ([0, 1, 2] : List (Fin 3))).length = 6 ∧
    centeredEmptyConst mu ([0, 1] : List (Fin 3)) = -mu 0 * mu 1 ∧
    centeredEmptyConst mu ([0, 1, 2] : List (Fin 3)) = mu 0 * mu 1 * mu 2 ∧
    (val 0 - mu 0) * (val 1 - mu 1) =
      val 0 * val 1 +
        (((centeredSublistMix mu ([0, 1] : List (Fin 3))).map fun q ↦
          q.1 * (q.2.map val).prod).sum) -
        centeredEmptyConst mu ([0, 1] : List (Fin 3)) ∧
    (val 0 - mu 0) * (val 1 - mu 1) * (val 2 - mu 2) =
      val 0 * val 1 * val 2 +
        (((centeredSublistMix mu ([0, 1, 2] : List (Fin 3))).map fun q ↦
          q.1 * (q.2.map val).prod).sum) -
        centeredEmptyConst mu ([0, 1, 2] : List (Fin 3)) := by
  have h2 := (centeredProduct_eq_combo val mu ([0, 1] : List (Fin 3))).1
  have h3 := (centeredProduct_eq_combo val mu ([0, 1, 2] : List (Fin 3))).1
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [centeredEmptyConst]
    ring
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h2
    exact h2
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h3
    linarith

/-- **K4 (`k4_su2_plaq_and_su3_loop_centered_combo_exact`):**
    Concrete four-dimensional gauge-lattice check of `displacedPlaq_centeredProduct_eq_combo` on
    `SU2Group` (`w₂` of length `2`, radius `3`) and `closedLoop_centeredProduct_eq_combo` on
    `SU3Group` (`p₂` of length `2`). -/
theorem k4_su2_plaq_and_su3_loop_centered_combo_exact
    (β : ℝ) (x : Site4D (cube4 4))
    (U_su2 : Link4D (cube4 4) → SU2Group)
    (U_su3 : Link4D (cube4 4) → SU3Group) :
    let w₂ : DisplacedPlaqMonomial4D :=
      [(0, (0, 1)), (Pi.single 0 2, (2, 3))]
    let steps₀ : List (Fin 4 × Bool) :=
      [((0 : Fin 4), true), (1, true), (0, false), (1, false)]
    let p₂ : ClosedLoopPoly4D :=
      [(0, steps₀, true), (Pi.single 2 1, steps₀, false)]
    IsProperPlaqWord4D w₂ ∧
    plaqWordRadius w₂ = 3 ∧
    (plaqCenteredMix SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4) w₂).length = 2 ∧
    (∀ q ∈ plaqCenteredMix SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4) w₂,
      IsProperPlaqWord4D q.2 ∧ plaqWordRadius q.2 ≤ 3) ∧
    displacedPlaqCombo su2GaugeCarrier.wilsonPlaq w₂
        (plaqCenteredMix SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4) w₂) x U_su2 -
      plaqCenteredConst SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4) w₂ =
      (singlePlaqObs su2GaugeCarrier.wilsonPlaq (0, (0, 1)) x U_su2 -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4)
          (singlePlaqObs su2GaugeCarrier.wilsonPlaq (0, (0, 1)) x)) *
      (singlePlaqObs su2GaugeCarrier.wilsonPlaq (Pi.single 0 2, (2, 3)) x U_su2 -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 4)
          (singlePlaqObs su2GaugeCarrier.wilsonPlaq (Pi.single 0 2, (2, 3)) x)) ∧
    IsActiveClosedLoopPoly4D p₂ ∧
    (∀ q ∈ loopCenteredMix SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 4) su3GaugeCarrier.rep p₂,
      IsActiveClosedLoopPoly4D q.2 ∧ loopPolyRadius q.2 ≤ loopPolyRadius p₂) ∧
    closedLoopPolyCombo su3GaugeCarrier.rep p₂
        (loopCenteredMix SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 4) su3GaugeCarrier.rep p₂)
        x U_su3 -
      loopCenteredConst SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 4) su3GaugeCarrier.rep p₂ =
      (singleLoopObs su3GaugeCarrier.rep (0, steps₀, true) x U_su3 -
        ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 4)
          (singleLoopObs su3GaugeCarrier.rep (0, steps₀, true) x)) *
      (singleLoopObs su3GaugeCarrier.rep (Pi.single 2 1, steps₀, false) x U_su3 -
        ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 4)
          (singleLoopObs su3GaugeCarrier.rep (Pi.single 2 1, steps₀, false) x)) := by
  have : NeZero (4 : ℕ) := ⟨by decide⟩
  intro w₂ steps₀ p₂
  have hw₂_prop : IsProperPlaqWord4D w₂ := by
    refine ⟨List.cons_ne_nil _ _, fun item hit ↦ ?_⟩
    simp only [w₂, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> (dsimp only; decide)
  have hw₂_rad : plaqWordRadius w₂ = 3 := by
    unfold plaqWordRadius
    simp only [w₂, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Fin.sum_univ_four, Pi.zero_apply, Pi.single_apply, Fin.isValue]
    decide
  have hdisp₀ : netLoopDisp4D steps₀ = 0 := by
    funext μ
    fin_cases μ <;> decide
  have hp₂_act : IsActiveClosedLoopPoly4D p₂ := by
    refine ⟨List.cons_ne_nil _ _, fun item hit ↦ ?_⟩
    simp only [p₂, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact ⟨hdisp₀, List.cons_ne_nil _ _⟩
  have hplaq := displacedPlaq_centeredProduct_eq_combo SU2Group
    su2GaugeCarrier.wilsonPlaq β (cube4 4) w₂
  have hloop := closedLoop_centeredProduct_eq_combo SU3Group
    su3GaugeCarrier.wilsonPlaq β (cube4 4) su3GaugeCarrier.rep p₂
  refine ⟨hw₂_prop, hw₂_rad, rfl, ?_, ?_, hp₂_act, ?_, ?_⟩
  · intro q hq
    obtain ⟨_, _, _, hrad, hp⟩ := hplaq.2 q hq
    rw [hw₂_rad] at hrad
    exact ⟨hp hw₂_prop, hrad⟩
  · have heq := hplaq.1 x U_su2
    simp only [w₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
    exact heq
  · intro q hq
    obtain ⟨_, _, _, hrad, hp⟩ := hloop.2 q hq
    exact ⟨hp hp₂_act, hrad⟩
  · have heq := hloop.1 x U_su3
    simp only [p₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
    exact heq

end MultiChannelOSHilbertProbeSuite
