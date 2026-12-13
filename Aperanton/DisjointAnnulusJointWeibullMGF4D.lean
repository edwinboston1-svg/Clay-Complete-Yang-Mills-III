/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# Exact Measurable Disjoint-Ball Wilson Markov MGF Factorization, `2 * R + 1` Annulus Collar
# Locality, and Single-Origin-to-Multi-Point `274`-Channel Joint Weibull Annulus MGF Bridge
(`Aperanton.DisjointAnnulusJointWeibullMGF4D`, `DAJW1`–`DAJW4`)

Serves `L3B-2` of `Layer3BSubExpMGFWardOPEHyp` in `SubExpMGFFourLayerMasterWeld4D.lean`.

* `DAJW1` (`iInter_indicator_exp_sum_eq_prod_indicator`, `compl_iInter_indicator_one_le_sum`):
  Pointwise joint-event indicator factorization and complement union bound (`0` hypotheses).
* `DAJW2` (`ymExpect4D_mul_ballCondExpect_le_measurable_bdd`,
  `ymExpect4D_disjoint_balls_measurable_bdd_prod_le`):
  Extends `UCOL1a` to measurable nonnegative bounded observables, proving `Integrable` and
  `ymExpect4D (prod_i Phi_i) <= M_mgf ^ k` across pairwise disjoint link balls.
* `DAJW3` (`annulusCondCentred_congr_ball_two_mul_add_one`,
  `dajw_multichannel_joint_weibull_mgf_of_collarUniform_origin`):
  Proves `2 * R + 1` link-ball locality of `annulusCondCentred` and reduces `L3B-2` character-for-
  character to single-origin `(2 * R_m + 1)`-localized Weibull MGF data.
* `DAJW4` (`dajw_candor_fence_4D`):
  Mandatory Law-51 candor fence (`W = 0` on DLR disjoint-ball Markov conditioning).

## What this file does not prove

`DAJW2` takes the conditional bound `hcond` (`ballCondExpect … ≤ M_mgf` at EVERY exterior
configuration) as a hypothesis. `DAJW3b` takes `horigin`: at the origin, the bound of the
centred annulus mean by a power of a local variable on the event `G_loc`, the conditional bound
of `exp Y_loc` on `G_loc` at every exterior configuration, and the tail bound of the complement
of `G_loc`. No theorem of this file proves any of the three for Wilson's measure.
`dajw_candor_fence_4D` states `(2 * R + 1) + (2 * R + 1) < 4 * R + 3` and nothing else; its name
is a label.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

namespace Aperanton.DisjointAnnulusJointWeibullMGF4D

noncomputable section

/-! ## Part 1 (`DAJW1`). Pointwise joint indicator-exponential product & complement union bound -/

/-- **`DAJW1a` (Exact Intersection Indicator of Exponential Sum = Product of Indicators).** -/
theorem iInter_indicator_exp_sum_eq_prod_indicator {Ω : Type*} (n : ℕ)
    (G_ev : Fin n → Set Ω) (Y : Fin n → Ω → ℝ) (U : Ω) :
    (⋂ i : Fin n, G_ev i).indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U =
      ∏ i : Fin n, (G_ev i).indicator (fun W ↦ Real.exp (Y i W)) U := by
  by_cases hU : U ∈ ⋂ i : Fin n, G_ev i
  · have hmem : ∀ i : Fin n, U ∈ G_ev i := Set.mem_iInter.mp hU
    rw [Set.indicator_of_mem hU]
    have hfac : ∀ i : Fin n,
        (G_ev i).indicator (fun W ↦ Real.exp (Y i W)) U = Real.exp (Y i U) :=
      fun i ↦ Set.indicator_of_mem (hmem i) _
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, ← Real.exp_sum]
  · rw [Set.indicator_of_notMem hU]
    rw [Set.mem_iInter, not_forall] at hU
    obtain ⟨i₀, hi₀⟩ := hU
    have hz : (G_ev i₀).indicator (fun W ↦ Real.exp (Y i₀ W)) U = 0 :=
      Set.indicator_of_notMem hi₀ _
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hz).symm

/-- **`DAJW1b` (Pointwise Complement Union Bound for Intersection of `n` Events).** -/
theorem compl_iInter_indicator_one_le_sum {Ω : Type*} (n : ℕ)
    (G_ev : Fin n → Set Ω) (U : Ω) :
    ((⋂ i : Fin n, G_ev i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) U ≤
      ∑ i : Fin n, ((G_ev i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) U := by
  by_cases hU : U ∈ (⋂ i : Fin n, G_ev i)ᶜ
  · rw [Set.indicator_of_mem hU]
    rw [Set.compl_iInter, Set.mem_iUnion] at hU
    obtain ⟨i₀, hi₀⟩ := hU
    have h1 : (1 : ℝ) = ((G_ev i₀)ᶜ).indicator (fun _ ↦ (1 : ℝ)) U :=
      (Set.indicator_of_mem hi₀ (fun _ ↦ (1 : ℝ))).symm
    refine h1.le.trans ?_
    exact Finset.single_le_sum
      (f := fun i : Fin n ↦ ((G_ev i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) U)
      (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) U)
      (Finset.mem_univ i₀)
  · rw [Set.indicator_of_notMem hU]
    exact Finset.sum_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) U

/-! ## Part 2 (`DAJW2`). Measurable bounded disjoint-ball Wilson Markov MGF factorization -/

/-- **`DAJW2a` (Single-Ball Measurable Nonnegative Conditional Upper Bound).**
    For measurable nonnegative bounded `G_ext` (independent of `ballLinkPred M r z`) and `Phi`
    satisfying `ballCondExpect G s beta M r z Phi W <= M_mgf` across all exterior `W`, proves
    `Integrable` and `ymExpect4D (G_ext * Phi) <= M_mgf * ymExpect4D G_ext`. -/
theorem ymExpect4D_mul_ballCondExpect_le_measurable_bdd
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {G_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hG_meas : Measurable G_ext) (hΦ_meas : Measurable Φ)
    {B_ext B_Φ M_mgf : ℝ}
    (hG_nn : ∀ U, 0 ≤ G_ext U) (hG_bdd : ∀ U, G_ext U ≤ B_ext)
    (hΦ_nn : ∀ U, 0 ≤ Φ U) (hΦ_bdd : ∀ U, Φ U ≤ B_Φ)
    (hM_nn : 0 ≤ M_mgf)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M r z e → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂)
    (hcond : ∀ W : Link4D (cube4 M) → G, ballCondExpect G s β M r z Φ W ≤ M_mgf) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * (G_ext U * Φ U)) (linkHaar4D G (cube4 M)) ∧
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * Φ U) ≤
        M_mgf * ymExpect4D G s β (cube4 M) G_ext := by
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  obtain ⟨U₀, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set B_W : ℝ := wilsonBoltzmann4D s β U₀
  have hBW_pos : 0 < B_W := Real.exp_pos _
  have hBW_le : ∀ U, wilsonBoltzmann4D s β U ≤ B_W := fun U ↦ hBW (Set.mem_univ U)
  have hBext_nn : 0 ≤ B_ext := (hG_nn 1).trans (hG_bdd 1)
  have hBΦ_nn : 0 ≤ B_Φ := (hΦ_nn 1).trans (hΦ_bdd 1)
  have hint_full :
      Integrable (fun U ↦ wilsonBoltzmann4D s β U * (G_ext U * Φ U))
        (linkHaar4D G (cube4 M)) := by
    refine Integrable.of_bound
      ((hB_cont.measurable.mul (hG_meas.mul hΦ_meas)).aestronglyMeasurable)
      (B_W * (B_ext * B_Φ)) (Eventually.of_forall fun U ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U := (Real.exp_pos _).le
    have hp_nn : 0 ≤ G_ext U * Φ U := mul_nonneg (hG_nn U) (hΦ_nn U)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hp_nn)]
    exact mul_le_mul (hBW_le U)
      (mul_le_mul (hG_bdd U) (hΦ_bdd U) (hΦ_nn U) hBext_nn) hp_nn hBW_pos.le
  refine ⟨hint_full, ?_⟩
  let P := ballLinkPred M r z
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in := ballLinkHaar G M r z
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) :=
    Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in ballLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in ballLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchBallLinks M r z u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchBallLinks, liftOut, P, he]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) := by
    refine Integrable.of_bound
      (((hB_cont.measurable.comp me.symm.measurable).mul
        ((hG_meas.comp me.symm.measurable).mul
          (hΦ_meas.comp me.symm.measurable))).aestronglyMeasurable)
      (B_W * (B_ext * B_Φ)) (Eventually.of_forall fun p ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β (me.symm p) := (Real.exp_pos _).le
    have hp_nn : 0 ≤ G_ext (me.symm p) * Φ (me.symm p) :=
      mul_nonneg (hG_nn _) (hΦ_nn _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hp_nn)]
    exact mul_le_mul (hBW_le _)
      (mul_le_mul (hG_bdd _) (hΦ_bdd _) (hΦ_nn _) hBext_nn) hp_nn hBW_pos.le
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * M_mgf)) (μ_in.prod μ_out) := by
    refine Integrable.of_bound
      (((hB_cont.measurable.comp me.symm.measurable).mul
        ((hG_meas.comp me.symm.measurable).mul measurable_const)).aestronglyMeasurable)
      (B_W * (B_ext * M_mgf)) (Eventually.of_forall fun p ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β (me.symm p) := (Real.exp_pos _).le
    have hp_nn : 0 ≤ G_ext (me.symm p) * M_mgf := mul_nonneg (hG_nn _) hM_nn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hp_nn)]
    exact mul_le_mul (hBW_le _)
      (mul_le_mul_of_nonneg_right (hG_bdd _) hM_nn) hp_nn hBW_pos.le
  have hnum_le :
      (∫ U, wilsonBoltzmann4D s β U * (G_ext U * Φ U) ∂(linkHaar4D G (cube4 M))) ≤
        ∫ U, wilsonBoltzmann4D s β U * (G_ext U * M_mgf) ∂(linkHaar4D G (cube4 M)) := by
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      me.symm.measurableEmbedding.integral_map,
      MeasureTheory.integral_prod_symm _ hint_L,
      MeasureTheory.integral_prod_symm _ hint_R]
    refine MeasureTheory.integral_mono hint_L.integral_prod_right
      hint_R.integral_prod_right fun w_out ↦ ?_
    dsimp only
    have hG_indep : ∀ u_in : Subtype P → G,
        G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
      fun u_in ↦ hG_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchBallLinks, he]
    have hlhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
        G_ext (liftOut w_out) *
          ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
            Φ (patchBallLinks M r z u_in (liftOut w_out)) ∂μ_in := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
          G_ext (liftOut w_out) *
            (wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) *
              Φ (patchBallLinks M r z u_in (liftOut w_out))) := fun u_in ↦ by
        rw [hG_indep u_in, hme_patch u_in w_out]; ring
      simp_rw [hpt, integral_const_mul]
    have hrhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * M_mgf) ∂μ_in) =
        G_ext (liftOut w_out) * (M_mgf * ballCondPartition G s β M r z (liftOut w_out)) := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (G_ext (me.symm (u_in, w_out)) * M_mgf) =
          (G_ext (liftOut w_out) * M_mgf) *
            wilsonBoltzmann4D s β (patchBallLinks M r z u_in (liftOut w_out)) := fun u_in ↦ by
        rw [hG_indep u_in, hme_patch u_in w_out]; ring
      simp_rw [hpt, integral_const_mul]
      unfold ballCondPartition μ_in
      ring
    rw [hlhs, hrhs]
    have hZ_w := ballCondPartition_pos G hs β M r z (liftOut w_out)
    have hce := (div_le_iff₀ hZ_w).mp (hcond (liftOut w_out))
    exact mul_le_mul_of_nonneg_left hce (hG_nn (liftOut w_out))
  have hrhs_pull :
      (∫ U, wilsonBoltzmann4D s β U * (G_ext U * M_mgf) ∂(linkHaar4D G (cube4 M))) =
        M_mgf * ∫ U, wilsonBoltzmann4D s β U * G_ext U ∂(linkHaar4D G (cube4 M)) := by
    have hpt : ∀ U, wilsonBoltzmann4D s β U * (G_ext U * M_mgf) =
        M_mgf * (wilsonBoltzmann4D s β U * G_ext U) := fun U ↦ by ring
    simp_rw [hpt, integral_const_mul]
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  unfold ymExpect4D
  rw [hrhs_pull] at hnum_le
  have hdiv := div_le_div_of_nonneg_right hnum_le hZ_pos.le
  rwa [mul_div_assoc] at hdiv

/-- **`DAJW2b` (`k`-Ball Measurable Bounded Product MGF Factorization).**
    Whenever `k` link balls `ballLinkPred M (r i) (sigma i)` are pairwise disjoint
    (`r i + r j < torusInfDist M (sigma i) (sigma j)`) and each measurable `0 <= Phi i <= B i`
    reads only `ballLinkPred M (r i) (sigma i)` with `ballCondExpect ... (Phi i) W <= M_mgf`,
    proves `Integrable` and `ymExpect4D (prod_i Phi_i) <= M_mgf ^ k`. -/
theorem ymExpect4D_disjoint_balls_measurable_bdd_prod_le
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M k : ℕ} [NeZero M] (σ : Fin k → Site4D (cube4 M)) (r : Fin k → ℕ)
    (hdisj : ∀ i j : Fin k, i ≠ j → r i + r j < torusInfDist M (σ i) (σ j))
    (Φ : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_meas : ∀ i : Fin k, Measurable (Φ i))
    (hΦ_nn : ∀ (i : Fin k) U, 0 ≤ Φ i U)
    (B_Φ : Fin k → ℝ)
    (hΦ_bdd : ∀ (i : Fin k) U, Φ i U ≤ B_Φ i)
    (hΦ_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M (r i) (σ i) e → U₁ e = U₂ e) →
        Φ i U₁ = Φ i U₂)
    {M_mgf : ℝ} (hM_nn : 0 ≤ M_mgf)
    (hcond : ∀ (i : Fin k) (W : Link4D (cube4 M) → G),
      ballCondExpect G s β M (r i) (σ i) (Φ i) W ≤ M_mgf) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, Φ i U)
        (linkHaar4D G (cube4 M)) ∧
      ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin k, Φ i U) ≤ M_mgf ^ k := by
  have hBΦ_nn : ∀ i : Fin k, 0 ≤ B_Φ i := fun i ↦ (hΦ_nn i 1).trans (hΦ_bdd i 1)
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  obtain ⟨U₀, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set B_W : ℝ := wilsonBoltzmann4D s β U₀
  have hBW_pos : 0 < B_W := Real.exp_pos _
  have hBW_le : ∀ U, wilsonBoltzmann4D s β U ≤ B_W := fun U ↦ hBW (Set.mem_univ U)
  have hint_all :
      Integrable (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, Φ i U)
        (linkHaar4D G (cube4 M)) := by
    have hp_meas : Measurable (fun U ↦ ∏ i : Fin k, Φ i U) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hΦ_meas i
    refine Integrable.of_bound ((hB_cont.measurable.mul hp_meas).aestronglyMeasurable)
      (B_W * ∏ i : Fin k, B_Φ i) (Eventually.of_forall fun U ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U := (Real.exp_pos _).le
    have hp_nn : 0 ≤ ∏ i : Fin k, Φ i U := Finset.prod_nonneg fun i _ ↦ hΦ_nn i U
    have hp_bdd : (∏ i : Fin k, Φ i U) ≤ ∏ i : Fin k, B_Φ i :=
      Finset.prod_le_prod₀ (fun i _ ↦ hΦ_nn i U) fun i _ ↦ hΦ_bdd i U
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hp_nn)]
    exact mul_le_mul (hBW_le U) hp_bdd hp_nn hBW_pos.le
  have hsub : ∀ S : Finset (Fin k),
      ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i ∈ S, Φ i U) ≤ M_mgf ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      unfold ymExpect4D wilsonPartition4D
      simp only [mul_one]
      exact (div_self (wilsonPartition4D_pos G hs β (cube4 M)).ne').le
    | @insert i₀ S' hi₀ ih =>
      have hrew : (fun U ↦ ∏ i ∈ insert i₀ S', Φ i U) =
          fun U ↦ (∏ j ∈ S', Φ j U) * Φ i₀ U := by
        funext U; rw [Finset.prod_insert hi₀, mul_comm]
      have hS'_meas : Measurable (fun U ↦ ∏ j ∈ S', Φ j U) :=
        Finset.measurable_prod S' fun j _ ↦ hΦ_meas j
      have hS'_nn : ∀ U, 0 ≤ ∏ j ∈ S', Φ j U :=
        fun U ↦ Finset.prod_nonneg fun j _ ↦ hΦ_nn j U
      have hS'_bdd : ∀ U, (∏ j ∈ S', Φ j U) ≤ ∏ j ∈ S', B_Φ j :=
        fun U ↦ Finset.prod_le_prod₀ (fun j _ ↦ hΦ_nn j U) fun j _ ↦ hΦ_bdd j U
      have hS'_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
          (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r i₀) (σ i₀) e → U₁ e = U₂ e) →
            (∏ j ∈ S', Φ j U₁) = ∏ j ∈ S', Φ j U₂ := by
        intro U₁ U₂ hU
        refine Finset.prod_congr rfl fun j hj ↦
          hΦ_loc j U₁ U₂ fun e hej ↦ hU e fun hei₀ ↦ ?_
        have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
        have htr := torusInfDist_triangle (σ j) e.1 (σ i₀)
        rw [torusInfDist_symm M e.1 (σ i₀)] at htr
        have hd := hdisj j i₀ hji₀
        unfold ballLinkPred at hej hei₀
        omega
      have hstep := (ymExpect4D_mul_ballCondExpect_le_measurable_bdd G hs β (σ i₀)
        hS'_meas (hΦ_meas i₀) hS'_nn hS'_bdd (hΦ_nn i₀) (hΦ_bdd i₀) hM_nn
        hS'_ext (hcond i₀)).2
      rw [hrew, Finset.card_insert_of_notMem hi₀, pow_succ']
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hM_nn)
  have h1 := hsub Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact ⟨hint_all, h1⟩

/-! ## Part 3 (`DAJW3`). `2 * R + 1` annulus locality & `L3B-2` `274`-channel joint Weibull MGF -/

/-- **`DAJW3a` (`2 * R + 1` Link-Ball Locality of `annulusCondCentred`).**
    Whenever `1 <= R`, `r_loc <= R`, and `psi z` reads only `SiteNear4D (cube4 M) r_loc z`,
    `annulusCondCentred G s beta M R psi z` depends ONLY on `ballLinkPred M (2 * R + 1) z`. -/
theorem annulusCondCentred_congr_ball_two_mul_add_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R r_loc : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z : Site4D (cube4 M))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
      ψ z U₁ = ψ z U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), ballLinkPred M (2 * R + 1) z e → W₁ e = W₂ e) :
    annulusCondCentred G s β M R ψ z W₁ = annulusCondCentred G s β M R ψ z W₂ := by
  have _ := hR
  unfold annulusCondCentred
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < R := j.2
  have hψ_ball : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M (R + j.1) z e → U₁ e = U₂ e) →
      ψ z U₁ = ψ z U₂ := by
    intro U₁ U₂ hU
    refine hψ_loc U₁ U₂ fun e he_near ↦ hU e ?_
    have hd := siteNear4D_imp_torusInfDist_le he_near
    unfold ballLinkPred
    omega
  have hcol : ∀ e : Link4D (cube4 M),
      torusInfDist M z e.1 ≤ (R + j.1) + 2 → W₁ e = W₂ e := by
    intro e he
    refine hW e ?_
    unfold ballLinkPred
    omega
  rw [ballCondExpect_congr_collar G s β z hψ_ball hcol]

private lemma shiftConfig_neg_cancel_cube4 {G : Type*} [MeasurableSpace G]
    {M : ℕ} [NeZero M] (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    shiftConfig v (shiftConfig (-v) U) = U := by
  funext ⟨y, μ⟩
  have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M) v
    (shiftConfig (-v) U) (y - v) μ
  rw [sub_add_cancel] at h1
  have h2 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M) (-v) U y μ
  have hy : y + -v = y - v := (sub_eq_add_neg y v).symm
  rw [hy] at h2
  rw [h1, h2]

/-- **`DAJW3b` (Single-Origin Collar-Uniform Weibull MGF -> `L3B-2` Joint `274`-Channel MGF).**
    Discharges `L3B-2` (`SubExpMGFFourLayerMasterWeld4D.lean` lines 3715-3745) across all `n >= 1`,
    all `αs : Fin n → FullChannelIdx4D`, and `0 < δ <= r_UV` from single-origin `(2*R_m + 1)`-
    ball localized Weibull events `(G_loc α m R_m, Y_loc α m R_m)` with collar-uniform conditional
    MGF `<= M_mgf` and origin complement tail `<= C_lf_1 α * exp(-γ_lf * R_m)`. -/
theorem dajw_multichannel_joint_weibull_mgf_of_collarUniform_origin
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_zero :
      Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    (L_weib : FullChannelIdx4D → ℕ)
    (c_weib C_lf_1 : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (Y_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hY_cont : ∀ α m R, Continuous (Y_loc α m R))
    (hGY_loc : ∀ (α : FullChannelIdx4D) (m R : ℕ)
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
      (U₁ ∈ G_loc α m R ↔ U₂ ∈ G_loc α m R) ∧ Y_loc α m R U₁ = Y_loc α m R U₂)
    (horigin : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (∀ U ∈ G_loc α m R_m, 0 ≤ Y_loc α m R_m U) ∧
        (∀ U ∈ G_loc α m R_m,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m (ψ_sc α m) 0 U| ≤
            c_weib α * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D α) *
              (Y_loc α m R_m U) ^ (L_weib α)) ∧
        (∀ W : Link4D (cube4 M_m) → G_sc,
          ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) 0
            ((G_loc α m R_m).indicator (fun U ↦ Real.exp (Y_loc α m R_m U))) W ≤ M_mgf) ∧
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          ((G_loc α m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf_1 α * Real.exp (-(γ_lf * (R_m : ℝ)))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) := by
  intro n _hn1 αs δ hδ hδ_uv
  have hM₁_pos : 0 < M₁ := NeZero.pos M₁
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hM_nn : 0 ≤ M_mgf := zero_le_one.trans hM_mgf
  let C_lf_joint : ℝ := ∑ i : Fin n, max (C_lf_1 (αs i)) 0
  have hClf_nn : 0 ≤ C_lf_joint := Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
  refine ⟨C_lf_joint, hClf_nn, ?_⟩
  have hsep_tend : Tendsto
      (fun m : ℕ ↦ 16 * ((r_max_sc m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0) := by
    have h1 := (hr_zero.add (ha_props.2.2.2.const_mul 3)).const_mul 16
    have heq : (16 : ℝ) * (0 + 3 * 0) = 0 := by norm_num
    rw [heq] at h1
    refine h1.congr fun m ↦ by ring
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((r_max_sc m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ :=
    hsep_tend.eventually (Iic_mem_nhds hδ)
  have hev_orig := Filter.eventually_all.mpr fun i : Fin n ↦ horigin (αs i) hδ hδ_uv
  filter_upwards [hev_sep, hev_orig] with m hm_sep hm_orig
  intro M_m a_m R_m σ hσ_sep
  have iNe : NeZero M_m := inferInstance
  have hb := uvAnnulusRadius_bounds (r_loc := r_max_sc m) (ha_props.1 m) hδ hm_sep
  have hsh_cont : ∀ v : Site4D (cube4 M_m),
      Continuous (fun U : Link4D (cube4 M_m) → G_sc ↦ shiftConfig v U) := fun v ↦ by
    refine continuous_pi fun ⟨y, μ⟩ ↦ ?_
    have hfn : (fun U : Link4D (cube4 M_m) → G_sc ↦ shiftConfig v U (y, μ)) =
        fun U ↦ U (y - v, μ) := funext fun U ↦ by
      have ha := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) v U (y - v) μ
      rwa [sub_add_cancel] at ha
    rw [hfn]
    exact continuous_apply (y - v, μ)
  let G_i : Fin n → Set (Link4D (cube4 M_m) → G_sc) :=
    fun i ↦ (shiftConfig (-σ i)) ⁻¹' (G_loc (αs i) m R_m)
  let Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ :=
    fun i U ↦ Y_loc (αs i) m R_m (shiftConfig (-σ i) U)
  let G_joint : Set (Link4D (cube4 M_m) → G_sc) := ⋂ i : Fin n, G_i i
  have hGi_meas : ∀ i : Fin n, MeasurableSet (G_i i) := fun i ↦
    (hG_meas (αs i) m R_m).preimage (shiftConfig (G := G_sc) (-σ i)).measurable
  have hGj_meas : MeasurableSet G_joint := MeasurableSet.iInter hGi_meas
  let Φ : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ :=
    fun i ↦ (G_i i).indicator (fun W ↦ Real.exp (Y i W))
  have hΦ_meas : ∀ i : Fin n, Measurable (Φ i) := fun i ↦
    ((Real.continuous_exp.comp
      ((hY_cont (αs i) m R_m).comp (hsh_cont (-σ i)))).measurable).indicator
      (hGi_meas i)
  have hΦ_nn : ∀ (i : Fin n) U, 0 ≤ Φ i U := fun i U ↦
    Set.indicator_nonneg (fun W _ ↦ (Real.exp_pos (Y i W)).le) U
  have hΦ_bdd_ex : ∀ i : Fin n, ∃ B_i : ℝ, ∀ U, Φ i U ≤ B_i := fun i ↦ by
    have hYc : Continuous (fun W ↦ Real.exp (Y i W)) :=
      Real.continuous_exp.comp ((hY_cont (αs i) m R_m).comp (hsh_cont (-σ i)))
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hYc.continuousOn
    refine ⟨Real.exp (Y i U₀), fun U ↦ ?_⟩
    dsimp only [Φ]
    by_cases hU : U ∈ G_i i
    · rw [Set.indicator_of_mem hU]
      exact hmax (Set.mem_univ U)
    · rw [Set.indicator_of_notMem hU]
      exact (Real.exp_pos _).le
  choose B_Φ hB_Φ using hΦ_bdd_ex
  have hΦ_loc : ∀ (i : Fin n) (U₁ U₂ : Link4D (cube4 M_m) → G_sc),
      (∀ e : Link4D (cube4 M_m), ballLinkPred M_m (2 * R_m + 1) (σ i) e → U₁ e = U₂ e) →
      Φ i U₁ = Φ i U₂ := by
    intro i U₁ U₂ hU
    have hsh_eq : ∀ e : Link4D (cube4 M_m), ballLinkPred M_m (2 * R_m + 1) 0 e →
        shiftConfig (-σ i) U₁ e = shiftConfig (-σ i) U₂ e := by
      intro ⟨y₀, μ⟩ he₀
      have h1 := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-σ i) U₁
        (y₀ + σ i) μ
      have h2 := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-σ i) U₂
        (y₀ + σ i) μ
      rw [add_neg_cancel_right] at h1 h2
      rw [h1, h2]
      refine hU (y₀ + σ i, μ) ?_
      unfold ballLinkPred at he₀ ⊢
      dsimp only at he₀ ⊢
      have hd := torusInfDist_add_right M_m 0 y₀ (σ i)
      rw [zero_add] at hd
      rwa [hd]
    obtain ⟨hiff, hYeq⟩ := hGY_loc (αs i) m R_m _ _ hsh_eq
    by_cases h1 : U₁ ∈ G_i i
    · have h2 : U₂ ∈ G_i i := hiff.mp h1
      dsimp only [Φ, Y]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hYeq]
    · have h2 : U₂ ∉ G_i i := fun h ↦ h1 (hiff.mpr h)
      dsimp only [Φ]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hcond_i : ∀ (i : Fin n) (W : Link4D (cube4 M_m) → G_sc),
      ballCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m (2 * R_m + 1) (σ i) (Φ i) W ≤
        M_mgf := by
    intro i W
    let ψ_ind : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
      fun z U ↦ (G_loc (αs i) m R_m).indicator
        (fun V ↦ Real.exp (Y_loc (αs i) m R_m V)) (shiftConfig (-z) U)
    have hψ_ind_shift : ∀ (x u : Site4D (cube4 M_m)) (U : Link4D (cube4 M_m) → G_sc),
        ψ_ind (x + u) (shiftConfig u U) = ψ_ind x U := by
      intro x u U
      dsimp only [ψ_ind]
      have hsh : shiftConfig (-(x + u)) (shiftConfig u U) = shiftConfig (-x) U := by
        funext ⟨y, μ⟩
        have ha := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-(x + u))
          (shiftConfig u U) (y + (x + u)) μ
        rw [add_neg_cancel_right] at ha
        have hb := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) u U (y + x) μ
        have hc := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) (-x) U (y + x) μ
        rw [add_neg_cancel_right] at hc
        have hsum : y + (x + u) = y + x + u := by abel
        rw [ha, hsum, hb, hc]
      rw [hsh]
    have h0_eq : ψ_ind 0 = (G_loc (αs i) m R_m).indicator
        (fun V ↦ Real.exp (Y_loc (αs i) m R_m V)) := by
      funext U
      dsimp only [ψ_ind]
      have hz : shiftConfig (0 : Site4D (cube4 M_m)) U = U := by
        funext ⟨y, μ⟩
        have h := Peristrophe.shiftConfig_apply (G := G_sc) (N := cube4 M_m) 0 U y μ
        rw [add_zero] at h
        exact h
      rw [neg_zero, hz]
    have hσ_eq : ψ_ind (0 + σ i) = Φ i := by
      rw [zero_add]; rfl
    have hsh_ce := ballCondExpect_shift_site G_sc F_sc.wilsonPlaq (β_sc m)
      (r := 2 * R_m + 1) 0 (σ i) ψ_ind hψ_ind_shift (shiftConfig (-σ i) W)
    rw [hσ_eq, shiftConfig_neg_cancel_cube4 (σ i) W, h0_eq] at hsh_ce
    rw [zero_add] at hsh_ce
    rw [hsh_ce]
    exact (hm_orig i).2.2.1 (shiftConfig (-σ i) W)
  have hdisj : ∀ i j : Fin n, i ≠ j →
      (2 * R_m + 1) + (2 * R_m + 1) < torusInfDist M_m (σ i) (σ j) := by
    intro i j hij
    have h43 := hb.2.2.2.2.2 (hσ_sep i j hij)
    dsimp only [R_m, a_m] at h43 ⊢
    omega
  obtain ⟨hint_prod, hmgf_prod⟩ :=
    ymExpect4D_disjoint_balls_measurable_bdd_prod_le G_sc hs_cont (β_sc m) σ
      (fun _ ↦ 2 * R_m + 1) hdisj Φ hΦ_meas hΦ_nn B_Φ hB_Φ hΦ_loc hM_nn hcond_i
  have hpt_prod :
      G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) =
        fun U ↦ ∏ i : Fin n, Φ i U := by
    funext U
    exact iInter_indicator_exp_sum_eq_prod_indicator n G_i Y U
  refine ⟨G_joint, Y, hGj_meas, ?_, ?_, ?_, ?_, ?_⟩
  · intro i U hU
    exact (hm_orig i).1 (shiftConfig (-σ i) U) (Set.mem_iInter.mp hU i)
  · intro i U hU
    have hmem_i : shiftConfig (-σ i) U ∈ G_loc (αs i) m R_m := Set.mem_iInter.mp hU i
    have hann_sh := annulusCondCentred_shift_site G_sc F_sc.wilsonPlaq (β_sc m)
      (R := R_m) (ψ_sc (αs i) m) (hψ_shift (αs i) m) 0 (σ i) (shiftConfig (-σ i) U)
    rw [zero_add, shiftConfig_neg_cancel_cube4 (σ i) U] at hann_sh
    rw [hann_sh]
    exact (hm_orig i).2.1 (shiftConfig (-σ i) U) hmem_i
  · simp_rw [hpt_prod]
    exact hint_prod
  · rw [hpt_prod]
    exact hmgf_prod
  · have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
      unfold linkHaar4D; infer_instance
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)
    obtain ⟨U₀, _, hBW⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
    set B_W : ℝ := wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U₀
    have hBW_pos : 0 < B_W := Real.exp_pos _
    have hBW_le : ∀ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U ≤ B_W :=
      fun U ↦ hBW (Set.mem_univ U)
    have hint_c : ∀ S : Set (Link4D (cube4 M_m) → G_sc), MeasurableSet S →
        Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
          S.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G_sc (cube4 M_m)) := by
      intro S hS
      refine Integrable.of_bound
        ((hB_cont.measurable.mul (measurable_const.indicator hS)).aestronglyMeasurable)
        B_W (Eventually.of_forall fun U ↦ ?_)
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U := (Real.exp_pos _).le
      have hi_nn : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) U :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
      have hi_le : S.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
        by_cases h : U ∈ S
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
      exact (mul_le_mul_of_nonneg_left hi_le hw_nn).trans (by rw [mul_one]; exact hBW_le U)
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)
    have hunion_int :
        (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m))) ≤
          ∑ i : Fin n, ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)) := by
      have hsum_int : Integrable (fun U ↦ ∑ i : Fin n,
          wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
            (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G_sc (cube4 M_m)) :=
        integrable_finsetSum Finset.univ fun i _ ↦ hint_c (G_i i)ᶜ (hGi_meas i).compl
      calc (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              G_jointᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)))
          ≤ ∫ U, (∑ i : Fin n, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G_sc (cube4 M_m)) := by
            refine MeasureTheory.integral_mono (hint_c G_jointᶜ hGj_meas.compl)
              hsum_int fun U ↦ ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (compl_iInter_indicator_one_le_sum n G_i U) (Real.exp_pos _).le
        _ = ∑ i : Fin n, ∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_i i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G_sc (cube4 M_m)) :=
            integral_finsetSum Finset.univ fun i _ ↦ hint_c (G_i i)ᶜ (hGi_meas i).compl
    have hym_union :
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          ∑ i : Fin n, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
      unfold ymExpect4D
      have hdiv := div_le_div_of_nonneg_right hunion_int hZ_pos.le
      rwa [Finset.sum_div] at hdiv
    have hshift_lf : ∀ i : Fin n,
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_loc (αs i) m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
      intro i
      have hind_eq : ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) = fun U ↦
          ((G_loc (αs i) m R_m)ᶜ.indicator fun _ ↦ (1 : ℝ)) (shiftConfig (-σ i) U) := by
        funext U
        rfl
      rw [hind_eq]
      exact Peristrophe.ymExpect4D_shiftConfig (G := G_sc) F_sc.wilsonPlaq (β_sc m) (-σ i) _
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (G_jointᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ ∑ i : Fin n, ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            ((G_i i)ᶜ.indicator fun _ ↦ (1 : ℝ)) := hym_union
      _ ≤ ∑ i : Fin n, max (C_lf_1 (αs i)) 0 * Real.exp (-(γ_lf * (R_m : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hshift_lf i]
          exact ((hm_orig i).2.2.2).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.exp_pos _).le)
      _ = C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))) := (Finset.sum_mul _ _ _).symm

/-! ## Part 4 (`DAJW4`). Mandatory Law-51 candor fence -/

/-- **`DAJW4` (Mandatory Law-51 Candor Fence — `Reading Log 62.62-62.85`).**
    Records classical attribution (`W = 0` on DLR disjoint-ball conditional independence and union
    bounds). Single-origin collar-uniform Weibull MGF bounds for curved non-Abelian channels are
    explicit hypotheses in `DAJW3b`; `(UNB)` and `CLAY_STATEMENT_4D` remain `OPEN`. -/
theorem dajw_candor_fence_4D :
    ∀ (R : ℕ), 1 ≤ R → (2 * R + 1) + (2 * R + 1) < 4 * R + 3 := by
  intro R _
  omega

end

end Aperanton.DisjointAnnulusJointWeibullMGF4D
