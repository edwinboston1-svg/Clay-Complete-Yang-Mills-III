/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

/-!
# Retyped `C_cw / R ^ 4` Cold-Wall Clause, Exact First-Moment Cold-Ball Shift Elimination, and
# All-20-Families `hoffB` Synthesis
# (`Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D`, `RCBK1`--`RCBK4`, Wave 93)

## Reconciliation with `§9CX.4` (`Row 55`) and `§9CY`

1. **`RCBK1a`--`RCBK1b` (`§9CX.4` Retyped `C_cw / (R : ℝ) ^ 4` Cold-Wall Shell-MGF & `hoffB`):**
   On the two-loop schedule at the top of the UV window `R * a_m = δ_uv / 16`, the cold-wall shift
   scales as `κ / (β_R * R ^ 4)` with the running coupling `β_R` at scale `R` rather than the
   bare
   coupling `β_sc m`, so `β_sc m / β_R` is unbounded in `m`. `RCBK1a` retypes `hcw_shift` to
   `|domCondExpect ... D Φ_0 1 - fieldMean| ≤ C_cw / (R : ℝ) ^ 4` (`0 ≤ C_cw`, zero bare `1
   / β`
   factor), proving `hmgf_shell` with the exact ceiling
   `max (2 * Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) * M_ext)
     (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * ((max R₀ 1 : ℕ) : ℝ) ^ 4))`
   and welding directly into all-`20`-families `hoffB` (`RCBK1b`).
2. **`RCBK2` (`coldDomain_shift_eq_neg_mean_response_and_firstMoment_le`, `0` open hypotheses!):**
   By `ymExpect4D_domCondExpect_tower` (`SDSM2a` at `g = 1`), at any fixed finite domain `D`
   containing `[0, 1]^4`, the cold-wall shift `domCondExpect ... D Φ_0 1 - fieldMean` is
   **identically minus the mean of the exterior response** `domCondExpect ... D Φ_0 U -
   domCondExpect ... D Φ_0 1`, and is bounded by `(β / c_rate) * ymExpect4D (1_E * exp (c_rate *
   B_duh)) + 2 * ymExpect4D (1_{Eᶜ})`!
3. **`RCBK3` (`hoffB_hlfFree_of_combFixed_ballAndStopDom_without_coldBallShift`):**
   Combines `RCBK1b`, `RCBK2` on `B_R = torusInfBall4D M_m 0 R`, `RSGT3c`
   (`roughSpanGoodEvent_hlf_span_of_tendsto_atTop`), and `u ^ 4 ≤ 256 * Real.exp u` to
   **completely
   eliminate `hball_even_shift` / `fieldMean` as a separate hypothesis**, requiring only the pure
   `W = 1` domain-to-ball cold comparison `|domCondExpect ... D Φ_0 1 - domCondExpect ... B_R Φ_0
   1| ≤ C_br / (R : ℝ) ^ 4`!
4. **`RCBK4` (`rcbk_su2_su3_firstMoment_and_quartic_exp_checks`):**
   Concrete `Rule 15.6` `SU(2)` and `SU(3)` checks.

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` and `hmgf_shell` are not proved; `RCBK1`
and `RCBK3` remain conditional on their explicit boundary Duhamel, exponential moment, and `W = 1`
cold-bridge hypotheses; `CLAY_STATEMENT_4D` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

noncomputable section

private lemma rcbk_pow_four_le_const_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 4 ≤ 256 * Real.exp u := by
  have h1 : 1 + u / 4 ≤ Real.exp (u / 4) := by
    linarith [Real.add_one_le_exp (u / 4)]
  have h0 : 0 ≤ u / 4 := by positivity
  have hpow1 : (u / 4) ^ 4 ≤ (1 + u / 4) ^ 4 :=
    pow_le_pow_left₀ h0 (by linarith) 4
  have hpow2 : (1 + u / 4) ^ 4 ≤ (Real.exp (u / 4)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) h1 4
  have hexp4 : (Real.exp (u / 4)) ^ 4 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hcomb : (u / 4) ^ 4 ≤ Real.exp u := (hpow1.trans hpow2).trans_eq hexp4
  linarith [show u ^ 4 = 256 * (u / 4) ^ 4 by ring]

private lemma rcbk_continuous_domCondExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_c : Continuous Φ) :
    Continuous (domCondExpect G s β M D Φ) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hpatch : Continuous (fun p : (Link4D (cube4 M) → G) ×
      (Subtype (domIntLinkPred M D) → G) ↦ patchDomLinks M D p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchDomLinks
    by_cases he : domIntLinkPred M D e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB := (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hp := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hp
  have hn := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
      Φ (patchDomLinks M D u_in W))
    (hB.mul (hΦ_c.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hn
  have hZ_ne : ∀ W : Link4D (cube4 M) → G,
      (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W)
        ∂(domLinkHaar4D G M D)) ≠ 0 := fun W ↦ by
    have hpu : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
        patchDomLinks M D u_in W) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchDomLinks
      by_cases he : domIntLinkPred M D e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    have hwt_c : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
        wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) :=
      (continuous_wilsonBoltzmann4D G hs β).comp hpu
    obtain ⟨u_min, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hwt_c.continuousOn
    have hpos : 0 < wilsonBoltzmann4D s β (patchDomLinks M D u_min W) :=
      wilsonBoltzmann4D_pos s β _
    have hle := MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (μ := domLinkHaar4D G M D) _)
      (hwt_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hmin (Set.mem_univ u))
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
    exact (lt_of_lt_of_le hpos hle).ne'
  exact hn.div hp hZ_ne

private lemma rcbk_measurable_stopCondCentred
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M))
    (Φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : Continuous (Φ z)) :
    Measurable (stopCondCentred G s β δ₀ M z R Φ) := by
  classical
  have h1 : (fun U : Link4D (cube4 M) → G ↦
        domCondExpect G s β M (roughStopDom s δ₀ M z R U) (Φ z) U) =
      fun U ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M z R V = D}).indicator
          (domCondExpect G s β M D (Φ z)) U := funext fun U ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M z R U)]
    · have hm : U ∈ {V | roughStopDom s δ₀ M z R V = roughStopDom s δ₀ M z R U} := rfl
      rw [Set.indicator_of_mem hm]
    · intro D _ hne
      rw [Set.indicator_of_notMem (fun h ↦ hne h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs δ₀ hR1 hM z
  unfold stopCondCentred
  refine Measurable.sub ?_ measurable_const
  rw [h1]
  exact Finset.measurable_sum Finset.univ fun D _ ↦
    (rcbk_continuous_domCondExpect hs β D hΦ_cont).measurable.indicator (hsdsm.2.2.2.2.2.1 D)

private lemma rcbk_ymExpect4D_indicator_le_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f : (Link4D (cube4 M) → G) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hf0 : ∀ U ∈ E, 0 ≤ f U) (hfC : ∀ U ∈ E, f U ≤ C) :
    ymExpect4D G s β (cube4 M) (Set.indicator E f) ≤ C := by
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U)
      (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D s β U * Set.indicator E f U ≤ wilsonBoltzmann4D s β U * C :=
        fun U ↦ by
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU]; exact mul_le_mul_of_nonneg_left (hfC U hU) hBp
    · rw [Set.indicator_of_notMem hU, mul_zero]; exact mul_nonneg hBp hC0
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * Set.indicator E f U) (linkHaar4D G (cube4 M)) := by
    refine (hB_int.mul_const C).mono'
      (hB_cont.aestronglyMeasurable.mul (hf.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    have h0 : 0 ≤ Set.indicator E f U := by
      by_cases hU : U ∈ E
      · rw [Set.indicator_of_mem hU]; exact hf0 U hU
      · rw [Set.indicator_of_notMem hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBp h0)]
    exact hpt U
  unfold ymExpect4D
  rw [div_le_iff₀ hZ_pos]
  calc ∫ U, wilsonBoltzmann4D s β U * Set.indicator E f U ∂(linkHaar4D G (cube4 M))
      ≤ ∫ U, wilsonBoltzmann4D s β U * C ∂(linkHaar4D G (cube4 M)) :=
        MeasureTheory.integral_mono hint_lhs (hB_int.mul_const C) hpt
    _ = C * wilsonPartition4D G s β (cube4 M) := by
        rw [MeasureTheory.integral_mul_const, mul_comm]; rfl

private lemma rcbk_ymExpect4D_indicator_le_const_mul_indicator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f g : (Link4D (cube4 M) → G) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B_g : ℝ} (hA0 : 0 ≤ A) (hBg0 : 0 ≤ B_g)
    (hf0 : ∀ U ∈ E, 0 ≤ f U) (hg0 : ∀ U ∈ E, 0 ≤ g U)
    (hg_bdd : ∀ U ∈ E, g U ≤ B_g)
    (hfg : ∀ U ∈ E, f U ≤ A * g U) :
    ymExpect4D G s β (cube4 M) (Set.indicator E f) ≤
      A * ymExpect4D G s β (cube4 M) (Set.indicator E g) := by
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U)
      (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * Set.indicator E g U) (linkHaar4D G (cube4 M)) := by
    refine (hB_int.mul_const B_g).mono'
      (hB_cont.aestronglyMeasurable.mul (hg.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBp (hg0 U hU))]
      exact mul_le_mul_of_nonneg_left (hg_bdd U hU) hBp
    · rw [Set.indicator_of_notMem hU, mul_zero, norm_zero]
      exact mul_nonneg hBp hBg0
  have hpt : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D s β U * Set.indicator E f U ≤
        A * (wilsonBoltzmann4D s β U * Set.indicator E g U) := fun U ↦ by
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      calc wilsonBoltzmann4D s β U * f U
          ≤ wilsonBoltzmann4D s β U * (A * g U) := mul_le_mul_of_nonneg_left (hfg U hU) hBp
        _ = A * (wilsonBoltzmann4D s β U * g U) := by ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero, mul_zero]
  have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * Set.indicator E f U) (linkHaar4D G (cube4 M)) := by
    refine (hint_g.const_mul A).mono'
      (hB_cont.aestronglyMeasurable.mul (hf.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    have h0 : 0 ≤ Set.indicator E f U := by
      by_cases hU : U ∈ E
      · rw [Set.indicator_of_mem hU]; exact hf0 U hU
      · rw [Set.indicator_of_notMem hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBp h0)]
    exact hpt U
  have _ := hA0
  unfold ymExpect4D
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  calc ∫ U, wilsonBoltzmann4D s β U * Set.indicator E f U ∂(linkHaar4D G (cube4 M))
      ≤ ∫ U, A * (wilsonBoltzmann4D s β U * Set.indicator E g U) ∂(linkHaar4D G (cube4 M)) :=
        MeasureTheory.integral_mono hint_f (hint_g.const_mul A) hpt
    _ = A * ∫ U, wilsonBoltzmann4D s β U * Set.indicator E g U ∂(linkHaar4D G (cube4 M)) :=
        MeasureTheory.integral_const_mul A _

/-! ## Section 1 (`RCBK1`). Retyped `C_cw / (R : ℝ) ^ 4` Cold-Wall Shell-MGF & All-20 `hoffB` -/

/-- **`RCBK1a` (`hmgf_shell_of_retypedColdWall_and_gaugeFixed_signedBdryAction`):**
    **`§9CX.4` (`Row 55`)-Reconciled Retyped Cold-Wall Shell-MGF Theorem:**
    retypes `hcw_retyped` to `C_cw / (R : ℝ) ^ 4` (`0 ≤ C_cw`, no bare `1 / β_sc m` factor
    needed,
    valid uniformly up to `R * a_m = δ_uv / 16`), yielding the exact ceiling
    `max (2 * Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) * M_ext)
      (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * ((max R₀ 1 : ℕ) : ℝ) ^ 4))`! -/
theorem hmgf_shell_of_retypedColdWall_and_gaugeFixed_signedBdryAction
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) * M_ext)
          (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * ((max R₀ 1 : ℕ) : ℝ) ^ 4)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_conj : ∀ h u : G_sc, F_sc.wilsonPlaq (h * u * h⁻¹) = F_sc.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G_sc F_sc.rep h u
  have hΦ_gi : ∀ {N : Fin 4 → ℕ} (γ : Site4D N → G_sc) (U : Link4D N → G_sc),
      plaqCubeCellField F_sc.wilsonPlaq 0 (gaugeTransform4D γ U) =
        plaqCubeCellField F_sc.wilsonPlaq 0 U := fun γ U ↦ by
    unfold plaqCubeCellField; congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h4a : Tendsto (fun m ↦ (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 ((1 : ℝ) / 4)) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ) / 4)).add (ha_props.2.2.2.const_mul 4)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h4a.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) / 4 < 1)),
      hIR.eventually (eventually_ge_atTop (1 : ℝ))] with m h1 h2
    linarith
  set K_dip : ℝ := (F_sc.c_R * C_mgf)⁻¹ * C_dip
  set K_cw : ℝ := (F_sc.c_R * C_mgf)⁻¹ * C_cw
  set c_tilt : ℝ := (F_sc.c_R * C_mgf)⁻¹ * C_lin
  have hinv_pos : 0 < (F_sc.c_R * C_mgf)⁻¹ := inv_pos.mpr (mul_pos hcR (by linarith))
  have hct_nn : 0 ≤ c_tilt := mul_nonneg hinv_pos.le hC_lin
  have _ := hC_cw
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_rate : ∀ᶠ m : ℕ in atTop, K_dip * (β_sc m)⁻¹ ≤ Real.log 2 := by
    have ht0 : Tendsto (fun m : ℕ ↦ K_dip * (β_sc m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hβ_top).const_mul K_dip
    exact ht0.eventually (eventually_le_nhds hlog2)
  set R_cut : ℕ := max R₀ 1
  set A_cw : ℝ := 2 * Real.exp K_cw
  have hAcw_pos : 0 < A_cw := mul_pos zero_lt_two (Real.exp_pos K_cw)
  set M_mgf : ℝ := max (A_cw * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4))
  have hM_nn : 0 ≤ M_mgf :=
    (mul_nonneg hAcw_pos.le (by linarith : (0 : ℝ) ≤ M_ext)).trans (le_max_left _ _)
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_rate, hev_box,
    hsigned_gf, hext_mgf, hcw_retyped]
    with m hβ1 hrate hbox hm_dip hm_ext hm_cw R hR1 hRa
  have hβ_pos : 0 < β_sc m := by linarith
  have hRa16 : (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ 1 / 16 := hRa.trans (by linarith)
  have h4R4 : 4 * R + 4 ≤ twoLoopTorusSide M₁ K m := by
    have hmul : ((4 * R + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4
    (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
  have hG_meas :
      MeasurableSet (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R) :=
    hsdsm.2.2.2.2.1
  have hsc_meas := rcbk_measurable_stopCondCentred hs_cont (β_sc m) δ₀ hR1 h4R4
    (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (plaqCubeCellField F_sc.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
  have hf_meas : Measurable (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
      Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
        |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
          (plaqCubeCellField F_sc.wilsonPlaq) U|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs)
  rcases le_or_gt R R_cut with hR_le | hR_gt
  · refine rcbk_ymExpect4D_indicator_le_const hs_cont (β_sc m) hG_meas hf_meas hM_nn
      (fun U _ ↦ (Real.exp_pos _).le) fun W _ ↦ ?_
    have h2 := abs_stopCondCentred_le_two F_sc (β_sc m) δ₀
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m))) R W
    have hR4 : (R : ℝ) ^ 4 ≤ (R_cut : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hR_le) 4
    have hexp_arg : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
        2 * (F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4 := by
      have h1 : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          ((F_sc.c_R * C_mgf)⁻¹ * (R_cut : ℝ) ^ 4) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR4 hinv_pos.le) h2
          (abs_nonneg _) (mul_nonneg hinv_pos.le (pow_nonneg (Nat.cast_nonneg R_cut) 4))
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans (le_max_right _ _)
  · have hR2 : 2 ≤ R := by dsimp [R_cut] at hR_gt; omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨B_ext, hB_ext⟩ := hΦ_ext_bdd m R
    have hg_meas : Measurable (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
        Real.exp (c_tilt * Φ_ext m R W)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hΦ_ext_meas m R))
    have hpt_fg : ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
      R,
        Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W|) ≤
          A_cw * Real.exp (c_tilt * Φ_ext m R W) := fun W hW ↦ by
      obtain ⟨hinner, _, _, _⟩ := hsdsm.2.2.2.1 W hW
      have hbdry := card_domBdryPlaqs_le_of_subset_ball hR1 h4R4
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
      have hΦ_int_gf : ∀ u_in : Subtype (domIntLinkPred (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)) → G_sc,
          plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in
              (gaugeTransform4D (γ_fix m R W) W)) =
            plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in 1) :=
        fun u_in ↦
          (hbdry.2 hR2 hinner).2 F_sc.wilsonPlaq u_in (gaugeTransform4D (γ_fix m R W) W) 1
      have hgf_eq := (domCondExpect_gaugeTransform4D hs_cont hs_conj (β_sc m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
        (continuous_plaqCubeCellField hs_cont 0) (γ_fix m R W) W).2 (hΦ_gi (γ_fix m R W))
      have hduh := domCondExpect_sub_coldWall_le_signed_bdryCov hs_cont (β_sc m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
        (continuous_plaqCubeCellField hs_cont 0) (gaugeTransform4D (γ_fix m R W) W) hΦ_int_gf
        (hm_dip R hR_gt hRa W hW)
      rw [hgf_eq, abs_of_pos hβ_pos] at hduh
      have hduh_r : |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) W -
          domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1| ≤
          C_dip / (β_sc m * (R : ℝ) ^ 4) +
            (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
        calc _ ≤ β_sc m * (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
                (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W) := hduh
          _ = C_dip / (β_sc m * (R : ℝ) ^ 4) +
                (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
              field_simp [hβ_pos.ne', hR_pos.ne']
      have hcw_r := hm_cw R hR_gt hRa W hW
      have htot : |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K
        m) 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          C_dip / (β_sc m * (R : ℝ) ^ 4) + C_cw / (R : ℝ) ^ 4 +
            (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W := by
        unfold stopCondCentred
        set a := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
          (plaqCubeCellField F_sc.wilsonPlaq 0) W
        set b := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
          (plaqCubeCellField F_sc.wilsonPlaq 0) 1
        set c := fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F_sc.wilsonPlaq)
        have hsp : a - c = (a - b) + (b - c) := by ring
        rw [hsp]
        linarith [abs_add_le (a - b) (b - c), hduh_r, hcw_r]
      have hprod_le : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          Real.log 2 + K_cw + c_tilt * Φ_ext m R W := by
        calc ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|
            ≤ ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                (C_dip / (β_sc m * (R : ℝ) ^ 4) + C_cw / (R : ℝ) ^ 4 +
                  (C_lin / (R : ℝ) ^ 4) * Φ_ext m R W) :=
              mul_le_mul_of_nonneg_left htot
                (mul_nonneg hinv_pos.le (pow_nonneg hR_pos.le 4))
          _ = K_dip * (β_sc m)⁻¹ + K_cw + c_tilt * Φ_ext m R W := by
              dsimp only [K_dip, K_cw, c_tilt]
              field_simp [hβ_pos.ne', hR_pos.ne']
          _ ≤ Real.log 2 + K_cw + c_tilt * Φ_ext m R W := by linarith
      calc Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|)
          ≤ Real.exp (Real.log 2 + K_cw + c_tilt * Φ_ext m R W) := Real.exp_le_exp.mpr hprod_le
        _ = A_cw * Real.exp (c_tilt * Φ_ext m R W) := by
            dsimp only [A_cw]
            rw [Real.exp_add, Real.exp_add, Real.exp_log zero_lt_two]
    have hdom := rcbk_ymExpect4D_indicator_le_const_mul_indicator hs_cont (β_sc m)
      hG_meas hf_meas hg_meas hAcw_pos.le
      (Real.exp_pos (c_tilt * max B_ext 0)).le
      (fun U _ ↦ (Real.exp_pos _).le) (fun U _ ↦ (Real.exp_pos _).le)
      (fun U _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _)) hct_nn))
      hpt_fg
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
              R)
              (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m)
                  0 R
                  (plaqCubeCellField F_sc.wilsonPlaq) U|)))
        ≤ A_cw * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
              R)
              (fun W ↦ Real.exp (c_tilt * Φ_ext m R W))) := hdom
      _ ≤ A_cw * M_ext := mul_le_mul_of_nonneg_left (hm_ext R hR_gt hRa) hAcw_pos.le
      _ ≤ M_mgf := le_max_left _ _

/-- **`RCBK1b` (`hoffB_hlfFree_of_retypedColdWall_and_gaugeFixed_signedBdryAction`):**
    **All-20-Families `hoffB` Weld with Retyped `C_cw / (R : ℝ) ^ 4` Cold-Wall Clause
    (`§9CX.4`):**
    welds `RCBK1a` directly into `RSGT3d` (`faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf`). -/
theorem hoffB_hlfFree_of_retypedColdWall_and_gaugeFixed_signedBdryAction
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_cw : 0 ≤ C_cw) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have h1_exp : (1 : ℝ) ≤ Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) :=
    Real.one_le_exp (mul_nonneg (inv_nonneg.mpr (mul_nonneg F_sc.hc_R_pos.le (by linarith))) hC_cw)
  have hM_mgf : 1 ≤ max (2 * Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) * M_ext)
      (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * ((max R₀ 1 : ℕ) : ℝ) ^ 4)) :=
    (by nlinarith : (1 : ℝ) ≤ 2 * Real.exp ((F_sc.c_R * C_mgf)⁻¹ * C_cw) * M_ext).trans
      (le_max_left _ _)
  have hmgf := hmgf_shell_of_retypedColdWall_and_gaugeFixed_signedBdryAction
    F_sc R₀ hℓ hC_mgf hC_lin hC_cw hM_ext huv_le1 hK_top hβ_top
    γ_fix Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw_retyped
  exact faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf
    F_sc hℓ hC_mgf hM_mgf hδ₀ huv_pos huv_le1 hK_top hβ_top hmgf

/-! ## Section 2 (`RCBK2`). Exact First-Moment Cold-Domain Shift Identity & Exponential Bound -/

/-- **`RCBK2` (`coldDomain_shift_eq_neg_mean_response_and_firstMoment_le`):**
    **Exact `Row 55` First-Moment Identity & Exponential-to-First-Moment Bound (`0` open
    hypotheses!):**
    at any fixed finite domain `D` containing `[0, 1]^4` (`2 ≤ R`, `4 * R + 4 ≤ M`,
    `∀ u, torusInfDist M 0 u < R → u ∈ D`):
    1. `domCondExpect ... D Φ_0 1 - fieldMean = - ymExpect4D (fun U ↦ domCondExpect ... D Φ_0
    U -
       domCondExpect ... D Φ_0 1)`;
    2. For any measurable event `E` and bounded measurable `B_duh` dominating the gauge-fixed signed
       boundary Duhamel covariance on `E × [0, 1]`, `|domCondExpect ... D Φ_0 1 - fieldMean| ≤
       (β / c_rate) * ymExpect4D (1_E * exp (c_rate * B_duh)) + 2 * ymExpect4D (1_{Eᶜ})`! -/
theorem coldDomain_shift_eq_neg_mean_response_and_firstMoment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    {β c_rate : ℝ} (hβ : 0 ≤ β) (hc_rate : 0 < c_rate)
    {M R : ℕ} [NeZero M] (hR2 : 2 ≤ R) (h4R4 : 4 * R + 4 ≤ M)
    (D : Finset (Site4D (cube4 M))) (hinner : ∀ u : Site4D (cube4 M), torusInfDist M 0 u < R →
      u ∈ D)
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    (γ_fix : (Link4D (cube4 M) → G) → (Site4D (cube4 M) → G))
    {B_duh : (Link4D (cube4 M) → G) → ℝ} (hB_meas : Measurable B_duh)
    {M_B : ℝ} (hB_bdd : ∀ U : Link4D (cube4 M) → G, B_duh U ≤ M_B)
    (hduh_bd : ∀ U ∈ E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |duhamelDomCov G s β M D 1 (gaugeTransform4D (γ_fix U) U) t (plaqCubeCellField s 0)
        (domBdryActionDiff4D s M D 1 (gaugeTransform4D (γ_fix U) U))| ≤ B_duh U) :
    domCondExpect G s β M D (plaqCubeCellField s 0) 1 -
        fieldMean s β (cube4 M) (plaqCubeCellField s) =
      -ymExpect4D G s β (cube4 M)
        (fun U ↦ domCondExpect G s β M D (plaqCubeCellField s 0) U -
          domCondExpect G s β M D (plaqCubeCellField s 0) 1) ∧
    |domCondExpect G s β M D (plaqCubeCellField s 0) 1 -
        fieldMean s β (cube4 M) (plaqCubeCellField s)| ≤
      (β / c_rate) * ymExpect4D G s β (cube4 M)
          (Set.indicator E (fun U ↦ Real.exp (c_rate * B_duh U))) +
        2 * ymExpect4D G s β (cube4 M) (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
  have hΦ_c := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M))
  have hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField s 0 (gaugeTransform4D γ U) = plaqCubeCellField s 0 U := fun γ U ↦ by
    unfold plaqCubeCellField; congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have htow := ymExpect4D_domCondExpect_tower (G := G) hs β D
    (g := fun _ ↦ (1 : ℝ)) measurable_const (Mg := 1) (fun _ ↦ by norm_num) hΦ_c
    (fun _ _ _ ↦ rfl)
  simp only [one_mul] at htow
  have hdce_c : Continuous (domCondExpect G s β M D (plaqCubeCellField s 0)) :=
    rcbk_continuous_domCondExpect hs β D hΦ_c
  set c₁ := domCondExpect G s β M D (plaqCubeCellField s 0) 1
  have hid : c₁ - fieldMean s β (cube4 M) (plaqCubeCellField s) =
      -ymExpect4D G s β (cube4 M)
        (fun U ↦ domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁) := by
    have hfm : fieldMean s β (cube4 M) (plaqCubeCellField s) =
        ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0) := rfl
    rw [hfm, htow, WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hdce_c continuous_const,
      WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) c₁]
    ring
  refine ⟨hid, ?_⟩
  rw [hid, abs_neg]
  have hdce_abs_le : ∀ W : Link4D (cube4 M) → G,
      |domCondExpect G s β M D (plaqCubeCellField s 0) W| ≤ 1 := fun W ↦ by
    have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
    have hp_w : Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦
        patchDomLinks M D u_in W) := by
      refine continuous_pi fun e ↦ ?_; unfold patchDomLinks
      by_cases he : domIntLinkPred M D e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
      · simp only [he, ↓reduceDIte]; exact continuous_const
    have hw_c : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) :=
      (continuous_wilsonBoltzmann4D G hs β).comp hp_w
    obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_c.continuousOn
    have hpos : 0 < wilsonBoltzmann4D s β (patchDomLinks M D u_min W) :=
      wilsonBoltzmann4D_pos s β _
    have hi_w : Integrable (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W))
        (domLinkHaar4D G M D) :=
      hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_wφ : Integrable (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
        plaqCubeCellField s 0 (patchDomLinks M D u_in W)) (domLinkHaar4D G M D) :=
      (hw_c.mul (hΦ_c.comp hp_w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hZ_pos : 0 < ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W)
        ∂(domLinkHaar4D G M D) := by
      have hle := MeasureTheory.integral_mono
        (MeasureTheory.integrable_const (μ := domLinkHaar4D G M D) _) hi_w
        (fun u ↦ hmin (Set.mem_univ u))
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le hpos hle
    have h_eq : domCondExpect G s β M D (plaqCubeCellField s 0) W =
        (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          plaqCubeCellField s 0 (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) /
        (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)) := by
      have h0 := (duhamelDomExpect_endpoints_and_ftc hs β D W W hΦ_c).1
      simpa only [duhamelDomExpect, duhamelDomBoltzmann, zero_mul, Real.exp_zero, mul_one]
        using h0.symm
    rw [h_eq, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos, one_mul]
    calc |∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
            plaqCubeCellField s 0 (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D)|
        ≤ ∫ u_in, |wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
            plaqCubeCellField s 0 (patchDomLinks M D u_in W)| ∂(domLinkHaar4D G M D) :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * 1
            ∂(domLinkHaar4D G M D) := by
          refine MeasureTheory.integral_mono hi_wφ.abs (hi_w.mul_const 1) fun u_in ↦ ?_
          have hbp := (wilsonBoltzmann4D_pos s β (patchDomLinks M D u_in W)).le
          rw [abs_mul, abs_of_nonneg hbp]
          exact mul_le_mul_of_nonneg_left
            (abs_plaqCubeCellField_le s habs hs1 0 _) hbp
      _ = ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar4D G M D) := by
          simp only [mul_one]
  have hbdry := card_domBdryPlaqs_le_of_subset_ball (by omega : 1 ≤ R) h4R4 D
  have hpt_bound : ∀ U : Link4D (cube4 M) → G,
      |domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁| ≤
        (β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
          2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hU : U ∈ E
    · have hUc : U ∉ Eᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_mem hU, Set.indicator_of_notMem hUc, mul_zero, add_zero]
      have hΦ_int : ∀ u_in : Subtype (domIntLinkPred M D) → G,
          plaqCubeCellField s 0 (patchDomLinks M D u_in (gaugeTransform4D (γ_fix U) U)) =
            plaqCubeCellField s 0 (patchDomLinks M D u_in 1) :=
        fun u_in ↦ (hbdry.2 hR2 hinner).2 s u_in (gaugeTransform4D (γ_fix U) U) 1
      have hgf_eq := (domCondExpect_gaugeTransform4D hs hs_conj β D hΦ_c (γ_fix U) U).2
        (hΦ_gi (γ_fix U))
      have hduh := domCondExpect_sub_coldWall_le_signed_bdryCov hs β D hΦ_c
        (gaugeTransform4D (γ_fix U) U) hΦ_int (hduh_bd U hU)
      rw [hgf_eq, abs_of_nonneg hβ] at hduh
      have hexp_ge : c_rate * B_duh U ≤ Real.exp (c_rate * B_duh U) := by
        linarith [Real.add_one_le_exp (c_rate * B_duh U)]
      have hB_le : B_duh U ≤ Real.exp (c_rate * B_duh U) / c_rate := by
        rw [le_div_iff₀ hc_rate]; linarith
      calc |domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁|
          ≤ β * B_duh U := hduh
        _ ≤ β * (Real.exp (c_rate * B_duh U) / c_rate) := mul_le_mul_of_nonneg_left hB_le hβ
        _ = (β / c_rate) * Real.exp (c_rate * B_duh U) := by ring
    · have hUc : U ∈ Eᶜ := hU
      rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hUc, mul_zero, zero_add, mul_one]
      exact (abs_sub _ _).trans (by linarith [hdce_abs_le U, hdce_abs_le 1])
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U)
      (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg1_m : Measurable (Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hB_meas)).indicator hE
  have hg2_m : Measurable (Set.indicator Eᶜ (fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ))) :=
    measurable_const.indicator hE.compl
  have hi_g1 : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U)
      (linkHaar4D G (cube4 M)) := by
    refine (hB_int.mul_const (Real.exp (c_rate * max M_B 0))).mono'
      (hB_cont.aestronglyMeasurable.mul hg1_m.aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hBp (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((hB_bdd U).trans (le_max_left _ _)) hc_rate.le)) hBp
    · rw [Set.indicator_of_notMem hU, mul_zero, norm_zero]
      exact mul_nonneg hBp (Real.exp_pos _).le
  have hi_g2 : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    refine (hB_int.mul_const 1).mono'
      (hB_cont.aestronglyMeasurable.mul hg2_m.aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hBp := (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ Eᶜ
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBp zero_le_one)]
    · rw [Set.indicator_of_notMem hU, mul_zero, norm_zero]; exact mul_nonneg hBp zero_le_one
  have hi_diff : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁))
      (linkHaar4D G (cube4 M)) :=
    (hB_cont.mul (hdce_c.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos]
  have hrhs_eq : (β / c_rate) *
        ((∫ U, wilsonBoltzmann4D s β U *
            Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U
          ∂(linkHaar4D G (cube4 M))) / wilsonPartition4D G s β (cube4 M)) +
      2 * ((∫ U, wilsonBoltzmann4D s β U * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G (cube4 M))) / wilsonPartition4D G s β (cube4 M)) =
      (∫ U, wilsonBoltzmann4D s β U *
          ((β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
            2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U)
        ∂(linkHaar4D G (cube4 M))) / wilsonPartition4D G s β (cube4 M) := by
    have hlin : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D s β U *
            ((β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
              2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U)) =
        fun U ↦ (β / c_rate) *
            (wilsonBoltzmann4D s β U *
              Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U) +
          2 * (wilsonBoltzmann4D s β U * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) := by
      funext U; ring
    rw [hlin, MeasureTheory.integral_add (hi_g1.const_mul _) (hi_g2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    field_simp [hZ_pos.ne']
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  have hi_rhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U *
        ((β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
          2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U)) (linkHaar4D G (cube4 M)) := by
    have hlin : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D s β U *
            ((β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
              2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U)) =
        fun U ↦ (β / c_rate) *
            (wilsonBoltzmann4D s β U *
              Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U) +
          2 * (wilsonBoltzmann4D s β U * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) := by
      funext U; ring
    rw [hlin]; exact (hi_g1.const_mul _).add (hi_g2.const_mul _)
  calc |∫ U, wilsonBoltzmann4D s β U *
          (domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁) ∂(linkHaar4D G (cube4 M))|
      ≤ ∫ U, |wilsonBoltzmann4D s β U *
          (domCondExpect G s β M D (plaqCubeCellField s 0) U -
            c₁)| ∂(linkHaar4D G (cube4 M)) :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ U, wilsonBoltzmann4D s β U *
          ((β / c_rate) * Set.indicator E (fun V ↦ Real.exp (c_rate * B_duh V)) U +
            2 * Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G (cube4 M)) := by
        refine MeasureTheory.integral_mono hi_diff.abs hi_rhs fun U ↦ ?_
        have hbp := (wilsonBoltzmann4D_pos s β U).le
        rw [abs_mul, abs_of_nonneg hbp]
        exact mul_le_mul_of_nonneg_left (hpt_bound U) hbp

/-! ## Section 3 (`RCBK3`). Complete Cold-Ball Shift Elimination & All-20-Families `hoffB` -/

/-- **`RCBK3` (`hoffB_hlfFree_of_combFixed_ballAndStopDom_without_coldBallShift`):**
    **Complete Elimination of `hball_even_shift` / `fieldMean` Hypothesis (`§9CX.4` / `Row 55`):**
    derives `|domCondExpect ... B_R Φ_0 1 - fieldMean| ≤ C_ball / (R : ℝ) ^ 4`
    **automatically**
    from `RCBK2` on `B_R = torusInfBall4D M_m 0 R` + `RSGT3c`
    (`roughSpanGoodEvent_hlf_span_of_tendsto_atTop`), leaving only:
    1. comb-gauge-fixed signed boundary Duhamel on `roughStopDom` and `torusInfBall4D` (`hsigned_gf`
       & `hball_signed_gf`) + exponential moment `hext_mgf`, and
    2. the pure `W = 1` vacuum domain-to-ball comparison `|domCondExpect ... D Φ_0 1 -
    domCondExpect
       ... B_R Φ_0 1| ≤ C_br / (R : ℝ) ^ 4` (`0` exterior fluctuations, retyped `C_br / R ^
       4`!). -/
theorem hoffB_hlfFree_of_combFixed_ballAndStopDom_without_coldBallShift
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_br M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_br : 0 ≤ C_br) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hball_signed_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (domBdryActionDiff4D F_sc.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hdom_ball_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1| ≤
          C_br / (R : ℝ) ^ 4) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_conj : ∀ h u : G_sc, F_sc.wilsonPlaq (h * u * h⁻¹) = F_sc.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G_sc F_sc.rep h u
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    rw [show F_sc.wilsonPlaq 1 = (d_sc : ℝ) from charPlaq_one_dim F_sc.rep]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have habs_s : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim G_sc F_sc.rep g
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hC_lf_nn : (0 : ℝ) ≤ 192 * 81 * (4 / Real.log (100 / 81)) ^ 4 := by
    have hlog : 0 < Real.log (100 / 81) := Real.log_pos (by norm_num)
    positivity
  set c₀ : ℝ := (F_sc.c_R * C_mgf)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (mul_pos hcR (by linarith))
  set C_lf : ℝ := 192 * 81 * (4 / Real.log (100 / 81)) ^ 4
  set C_ball : ℝ := (2 * M_ext) / c₀ + 512 * C_lf / kappaBanachUV ^ 4
  have hC_ball_nn : 0 ≤ C_ball := by dsimp [C_ball]; positivity
  have hC_cw_nn : 0 ≤ C_br + C_ball := add_nonneg hC_br hC_ball_nn
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h4a : Tendsto (fun m ↦ (1 : ℝ) / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 ((1 : ℝ) / 4)) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ) / 4)).add (ha_props.2.2.2.const_mul 4)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h4a.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) / 4 < 1)),
      hIR.eventually (eventually_ge_atTop (1 : ℝ))] with m h1 h2
    linarith
  have hev_dip : ∀ᶠ m : ℕ in atTop, (c₀ * C_dip) * (β_sc m)⁻¹ ≤ Real.log 2 := by
    have ht0 : Tendsto (fun m : ℕ ↦ (c₀ * C_dip) * (β_sc m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hβ_top).const_mul (c₀ * C_dip)
    exact ht0.eventually (eventually_le_nhds (Real.log_pos one_lt_two))
  have htail := roughSpanGoodEvent_hlf_span_of_tendsto_atTop F_sc hδ₀ hβ_top
  have hcw_tot : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          (C_br + C_ball) / (R : ℝ) ^ 4 := by
    filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_dip, hev_box,
      hball_signed_gf, hext_mgf, hdom_ball_retyped, htail]
      with m hβ1 hdip hbox hm_bsg hm_ext hm_br hm_tail R hR_gt hRa W hW
    have hR2 : 2 ≤ R := by omega
    have hR1 : 1 ≤ R := by omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hβ_pos : 0 < β_sc m := by linarith
    have hRa16 : (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ 1 / 16 := hRa.trans (by linarith)
    have h4R4 : 4 * R + 4 ≤ twoLoopTorusSide M₁ K m := by
      have hmul : ((4 * R + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
          (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
        push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
    obtain ⟨B_ext, hB_ext⟩ := hΦ_ext_bdd m R
    have hG_meas : MeasurableSet
        (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R) :=
      (roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))).2.2.2.2.1
    let B_duh : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ := fun U ↦
      C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
        (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R U
    have hB_meas : Measurable B_duh :=
      measurable_const.add (measurable_const.mul (hΦ_ext_meas m R))
    have hlin_coef_nn : 0 ≤ C_lin / (β_sc m * (R : ℝ) ^ 4) :=
      div_nonneg hC_lin (mul_pos hβ_pos (pow_pos hR_pos 4)).le
    have hB_bdd : ∀ U, B_duh U ≤ C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
        (C_lin / (β_sc m * (R : ℝ) ^ 4)) * max B_ext 0 := fun U ↦
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _)) hlin_coef_nn)
    set c_rate : ℝ := c₀ * β_sc m * (R : ℝ) ^ 4
    have hc_rate_pos : 0 < c_rate := by dsimp [c_rate]; positivity
    have hinner_ball : ∀ u : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        torusInfDist (twoLoopTorusSide M₁ K m) 0 u < R →
        u ∈ torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R :=
      fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hfm := (coldDomain_shift_eq_neg_mean_response_and_firstMoment_le
      hs_cont hs_conj habs_s hs1_pos hβ_pos.le hc_rate_pos hR2 h4R4
      (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R) hinner_ball hG_meas
      (torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m)) hB_meas hB_bdd
      (fun U hU t ht ↦ hm_bsg R hR_gt hRa U hU t ht)).2
    have hratio : β_sc m / c_rate = 1 / (c₀ * (R : ℝ) ^ 4) := by
      dsimp [c_rate]; field_simp [hc₀_pos.ne', hβ_pos.ne', hR_pos.ne']
    have hg_meas : Measurable (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
        Real.exp ((c₀ * C_lin) * Φ_ext m R W)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hΦ_ext_meas m R))
    have hf_meas : Measurable (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
        Real.exp (c_rate * B_duh U)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hB_meas)
    have hpt_exp : ∀ U ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m)
      0 R,
        Real.exp (c_rate * B_duh U) ≤ 2 * Real.exp ((c₀ * C_lin) * Φ_ext m R U) :=
          fun U _ ↦ by
      have halg : c_rate * B_duh U =
          (c₀ * C_dip) * (β_sc m)⁻¹ + (c₀ * C_lin) * Φ_ext m R U := by
        dsimp [c_rate, B_duh]
        field_simp [hβ_pos.ne', hR_pos.ne']
      have hle : c_rate * B_duh U ≤ Real.log 2 + (c₀ * C_lin) * Φ_ext m R U := by
        rw [halg]; linarith
      calc Real.exp (c_rate * B_duh U)
          ≤ Real.exp (Real.log 2 + (c₀ * C_lin) * Φ_ext m R U) := Real.exp_le_exp.mpr hle
        _ = 2 * Real.exp ((c₀ * C_lin) * Φ_ext m R U) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
    have hdom_exp := rcbk_ymExpect4D_indicator_le_const_mul_indicator hs_cont (β_sc m)
      hG_meas hf_meas hg_meas (by norm_num : (0 : ℝ) ≤ 2)
      (Real.exp_pos ((c₀ * C_lin) * max B_ext 0)).le
      (fun U _ ↦ (Real.exp_pos _).le) (fun U _ ↦ (Real.exp_pos _).le)
      (fun U _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _))
          (mul_nonneg hc₀_pos.le hC_lin)))
      hpt_exp
    have hterm1 : (β_sc m / c_rate) * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
            (fun U ↦ Real.exp (c_rate * B_duh U))) ≤
        ((2 * M_ext) / c₀) / (R : ℝ) ^ 4 := by
      rw [hratio]
      have h1 : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
              R)
              (fun U ↦ Real.exp (c_rate * B_duh U))) ≤ 2 * M_ext :=
        hdom_exp.trans (mul_le_mul_of_nonneg_left (hm_ext R hR_gt hRa) (by norm_num))
      calc (1 / (c₀ * (R : ℝ) ^ 4)) * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
                (twoLoopTorusSide M₁ K m) 0 R) (fun U ↦ Real.exp (c_rate * B_duh U)))
          ≤ (1 / (c₀ * (R : ℝ) ^ 4)) * (2 * M_ext) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 * M_ext) / c₀) / (R : ℝ) ^ 4 := by
            field_simp [hc₀_pos.ne', hR_pos.ne']
    have heven : twoLoopTorusSide M₁ K m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
    have htail_m := hm_tail (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m) R
      heven hR1 h4R4 0
    have hexp_inv : Real.exp (-(kappaBanachUV * (R : ℝ))) ≤
        256 / (kappaBanachUV ^ 4 * (R : ℝ) ^ 4) := by
      have hp4 := rcbk_pow_four_le_const_mul_exp (mul_nonneg hκ_pos.le hR_pos.le)
      have hexp_prod : Real.exp (-(kappaBanachUV * (R : ℝ))) *
          Real.exp (kappaBanachUV * (R : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hp4
        (Real.exp_pos (-(kappaBanachUV * (R : ℝ)))).le
      calc Real.exp (-(kappaBanachUV * (R : ℝ))) * (kappaBanachUV ^ 4 * (R : ℝ) ^ 4)
          = Real.exp (-(kappaBanachUV * (R : ℝ))) * (kappaBanachUV * (R : ℝ)) ^ 4 := by ring
        _ ≤ Real.exp (-(kappaBanachUV * (R : ℝ))) *
              (256 * Real.exp (kappaBanachUV * (R : ℝ))) := hmul
        _ = 256 * (Real.exp (-(kappaBanachUV * (R : ℝ))) *
              Real.exp (kappaBanachUV * (R : ℝ))) := by ring
        _ = 256 := by rw [hexp_prod, mul_one]
    have hterm2 : 2 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
            R)ᶜ
            (fun _ ↦ (1 : ℝ))) ≤
        (512 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 := by
      calc 2 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
                (twoLoopTorusSide M₁ K m) 0 R)ᶜ (fun _ ↦ (1 : ℝ)))
          ≤ 2 * (C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left htail_m (by norm_num)
        _ ≤ 2 * (C_lf * (256 / (kappaBanachUV ^ 4 * (R : ℝ) ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_inv hC_lf_nn) (by norm_num)
        _ = (512 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 := by
            field_simp [hκ_pos.ne', hR_pos.ne']; ring
    have hball_le : |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
          (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F_sc.wilsonPlaq)| ≤ C_ball / (R : ℝ) ^ 4 := by
      have hsum_ball : ((2 * M_ext) / c₀) / (R : ℝ) ^ 4 +
            (512 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 = C_ball / (R : ℝ) ^ 4 := by
        dsimp [C_ball]; field_simp [hR_pos.ne']
      linarith
    have hbr_le := hm_br R hR_gt hRa W hW
    set a := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
      (plaqCubeCellField F_sc.wilsonPlaq 0) 1
    set b := domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
      (torusInfBall4D (twoLoopTorusSide M₁ K m) 0 R)
      (plaqCubeCellField F_sc.wilsonPlaq 0) 1
    set c := fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (plaqCubeCellField F_sc.wilsonPlaq)
    have hsp : a - c = (a - b) + (b - c) := by ring
    rw [hsp]
    have hsum_tot : C_br / (R : ℝ) ^ 4 + C_ball / (R : ℝ) ^ 4 =
        (C_br + C_ball) / (R : ℝ) ^ 4 := by field_simp [hR_pos.ne']
    linarith [abs_add_le (a - b) (b - c), hbr_le, hball_le]
  exact hoffB_hlfFree_of_retypedColdWall_and_gaugeFixed_signedBdryAction
    F_sc R₀ hℓ hC_mgf hC_lin hC_cw_nn hM_ext hδ₀ huv_pos huv_le1 hK_top hβ_top
    (fun m _ W ↦ torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W)
    Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw_tot

/-! ## Section 4 (`RCBK4`). Concrete `SU(2)` / `SU(3)` First-Moment & Quartic-Exponential Checks -/

/-- **`RCBK4` (`rcbk_su2_su3_firstMoment_and_quartic_exp_checks`):**
    Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. Exact `Row 55` first-moment identity on `torusInfBall4D 16 0 2` at every `β ≥ 0` on
       `SU2Group`;
    2. Exact `β = 0` cold-ball shift vanishing (`= 0`) on `SUNGroup 3`;
    3. Elementary `u ^ 4 ≤ 256 * Real.exp u` check for all `u ≥ 0`. -/
theorem rcbk_su2_su3_firstMoment_and_quartic_exp_checks
    {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
      fieldMean su2FaithfulCarrierRSGT.wilsonPlaq β (cube4 16)
        (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq) =
      -ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β (cube4 16)
        (fun U ↦ domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
            (torusInfBall4D 16 0 2)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) U -
          domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 (torusInfBall4D 16 0 2)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1) ∧
    domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) 1 -
      fieldMean sbagSu3Carrier.wilsonPlaq 0 (cube4 16)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq) = 0 ∧
    u ^ 4 ≤ 256 * Real.exp u := by
  have hs2_c : Continuous su2FaithfulCarrierRSGT.wilsonPlaq :=
    continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs2_conj : ∀ h v : SU2Group,
      su2FaithfulCarrierRSGT.wilsonPlaq (h * v * h⁻¹) = su2FaithfulCarrierRSGT.wilsonPlaq v :=
    fun h v ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep h v
  have hs2_pos : 0 < su2FaithfulCarrierRSGT.wilsonPlaq 1 := by
    change 0 < charPlaq SU2Group su2FaithfulCarrierRSGT.rep 1
    rw [charPlaq_one_dim]; norm_num
  have hs2_abs : ∀ v : SU2Group,
      |su2FaithfulCarrierRSGT.wilsonPlaq v| ≤ su2FaithfulCarrierRSGT.wilsonPlaq 1 := fun v ↦ by
    change |charPlaq SU2Group su2FaithfulCarrierRSGT.rep v| ≤
      charPlaq SU2Group su2FaithfulCarrierRSGT.rep 1
    rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim SU2Group su2FaithfulCarrierRSGT.rep v
  have hinner : ∀ x : Site4D (cube4 16), torusInfDist 16 0 x < 2 →
    x ∈ torusInfBall4D 16 0 2 :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have h1 := (coldDomain_shift_eq_neg_mean_response_and_firstMoment_le
    hs2_c hs2_conj hs2_abs hs2_pos hβ zero_lt_one (by decide : 2 ≤ 2) (by decide : 4 * 2 +
      4 ≤ 16)
    (torusInfBall4D 16 0 2) hinner MeasurableSet.empty (fun _ ↦ 1)
    (B_duh := fun _ ↦ 0) measurable_const (M_B := 0) (fun _ ↦ le_rfl)
    (fun _ hU ↦ False.elim hU)).1
  have hs3_c : Continuous sbagSu3Carrier.wilsonPlaq :=
    continuous_charPlaq (SUNGroup 3) sbagSu3Carrier.rep
  have hs3_conj : ∀ h v : SUNGroup 3,
      sbagSu3Carrier.wilsonPlaq (h * v * h⁻¹) = sbagSu3Carrier.wilsonPlaq v :=
    fun h v ↦ charPlaq_conj (SUNGroup 3) sbagSu3Carrier.rep h v
  have hs3_pos : 0 < sbagSu3Carrier.wilsonPlaq 1 := by
    change 0 < charPlaq (SUNGroup 3) sbagSu3Carrier.rep 1
    rw [charPlaq_one_dim]; norm_num
  have hs3_abs : ∀ v : SUNGroup 3,
      |sbagSu3Carrier.wilsonPlaq v| ≤ sbagSu3Carrier.wilsonPlaq 1 := fun v ↦ by
    change |charPlaq (SUNGroup 3) sbagSu3Carrier.rep v| ≤
      charPlaq (SUNGroup 3) sbagSu3Carrier.rep 1
    rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim (SUNGroup 3) sbagSu3Carrier.rep v
  have h0_id := (coldDomain_shift_eq_neg_mean_response_and_firstMoment_le
    hs3_c hs3_conj hs3_abs hs3_pos le_rfl zero_lt_one
    (by decide : 2 ≤ 2) (by decide : 4 * 2 + 4 ≤ 16)
    (torusInfBall4D 16 0 2) hinner MeasurableSet.empty (fun _ ↦ 1)
    (B_duh := fun _ ↦ 0) measurable_const (M_B := 0) (fun _ ↦ le_rfl)
    (fun _ hU ↦ False.elim hU)).1
  have h0_pt : (fun U : Link4D (cube4 16) → SUNGroup 3 ↦
      domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
          (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) U -
        domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
          (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) 1) = fun _ ↦ (0 : ℝ) := by
    funext U
    exact (sbag_su2_su3_pureGauge_vanishing_and_oddness_checks 0 1 1 1 U
      (0, ⟨(0, 1), by decide⟩) 1).2.2.2.2.2
  have h0_3 : domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16
        (torusInfBall4D 16 0 2) (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) 1 -
      fieldMean sbagSu3Carrier.wilsonPlaq 0 (cube4 16)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq) = 0 := by
    rw [h0_id, h0_pt,
      WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 3) hs3_c 0 (cube4 16) 0, neg_zero]
  exact ⟨h1, h0_3, rcbk_pow_four_le_const_mul_exp hu⟩

end

end Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D
