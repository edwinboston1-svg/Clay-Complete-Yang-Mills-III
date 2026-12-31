/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

/-!
# Scale-Consistent Exponential-Free Duhamel Variation Bounds (`3 * |beta| * M_psi * M_bdry`),
# Cold-Interior Deficit Sum Obstruction to `sup_{u_in}` Envelopes, Exact Comb-Gauge-Fixed
# Cold-Wall Tower Identity, and `§9CR`-Reconciled `hoffB` Weld
# (`Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D`, `SDMQ1`--`SDMQ4`, Wave 88)

## Full Reconciliation with `§9CR.1`--`§9CR.10` and `§9CS.3`--`§9CS.5`

1. **`§9CR.3`--`§9CR.4` (`plaqCubeCellField` bound `<= 1`, scale-consistent `SDMQ2a`):**
   Replaces the erroneous 6-plaquette unfolding (`<= s 1`) by the library lemma
   `abs_plaqCubeCellField_le` (`<= 1`), yielding both the sharp `t`-integrated bound
   `|ballSurfacePlaqSecondOrderRem G s beta M r p U| <= 3 * |beta| * M_psi * M_bdry` and
   `<= 6 * |beta| * M_psi * M_bdry` with **zero `s 1` factor** (manifestly invariant under
   `s ↦ lambda * s, beta ↦ beta / lambda`).
2. **`§9CR.5`--`§9CR.7` & `u_in = 1` Sup-Envelope Obstruction (`SDMQ2b`):**
   Compiles the exact identity `domBdryActionDiff4D s M D 1 U 1 = - ∑_{q ∈ ∂D} (s 1 - s(K_q
   U))`
   and the lower bound `∑_{q ∈ ∂D} (s 1 - s(K_q U)) <= M_bdry` whenever
   `∀ u_in, |domBdryActionDiff4D s M D 1 U u_in| <= M_bdry`.
   - At unfixed `U`, `s(K_q U)` is Haar distributed at deep mixed corners (`§9CR.6`--`§9CR.7`), so
     `M_bdry ~ card(∂D)`.
   - Even *after* comb-gauge fixing `U_gf := combFixedConfig4D M U`, `E[s 1 - s(K_q U_gf)] ~ c /
     beta` across `~ r ^ 3` boundary plaquettes gives `M_bdry(U_gf) ~ r ^ 3 / beta` (`sup_{u_in}`
     discards interior Boltzmann concentration `u_in ≈ 1` and `0 <-> ∂D` spatial propagator
     decay).
   Hence `SDMQ1a`--`SDMQ2a` are kept strictly as **exact bounded-`beta` / strong-coupling Lipschitz
   lemmas**, and **no `sup_{u_in}` envelope** is used in the continuum `hoffB` weld `SDMQ3`!
3. **`§9CR.10(c)` Comb-Gauge-Fixed Cold-Wall Tower Identity & `hoffB` Weld (`SDMQ2c`, `SDMQ3`):**
   Combining `ymExpect4D_domCondExpect_tower` (`RoughStoppingDomainStrongMarkov4D`) with `SBAG1c`
   (`domCondExpect_gaugeTransform4D`) yields the **exact concentric-ball-free identity**
   `fieldMean s beta (cube4 M) (plaqCubeCellField s) - domCondExpect ... D Φ_0 1 =
     ymExpect4D ... (fun U ↦ domCondExpect ... D Φ_0 (combFixedConfig4D M U) -
       domCondExpect ... D Φ_0 1)`,
   welding comb-gauge-fixed torus expectation + comb-gauge-fixed signed boundary Duhamel directly
   into `hoffB` (`SDMQ3`), with `Probe` and `Forged1`--`Forged4` exercising and bending `SDMQ3`'s
   open hypotheses (`§9CR.2`).

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `SDMQ3` remains conditional
on `hsigned_gf`, `hext_mgf`, and `htorus_comb_shift`; `CLAY_STATEMENT_4D` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

noncomputable section

/-! ## Section 1 (`SDMQ1`). Exponential-Free Duhamel Interior-Mean & Covariance Bounds -/

private instance sdmq_isProbabilityMeasure_domLinkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    IsProbabilityMeasure (domLinkHaar4D G M D) := by
  unfold domLinkHaar4D; infer_instance

private lemma sdmq_integrable_domLinkHaar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (f : (Subtype (domIntLinkPred M D) → G) → ℝ) (hf : Continuous f) :
    Integrable f (domLinkHaar4D G M D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Interior-link Duhamel expectation on `Subtype (domIntLinkPred M D) → G`. -/
def duhamelIntMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    (g : (Subtype (domIntLinkPred M D) → G) → ℝ) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in ∂(domLinkHaar4D G M D)) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D))

private lemma sdmq_abs_one_sub_exp_neg_le (x : ℝ) :
    |1 - Real.exp (-x)| ≤ |x| * Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h1_le_exp : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg (by linarith)]
    calc 1 - Real.exp (-x)
        ≤ x * 1 := by linarith
      _ ≤ x * Real.exp x := mul_le_mul_of_nonneg_left h1_le_exp hx
  · have hx_lt : x < 0 := not_le.mp hx
    set y : ℝ := -x
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have habs_x : |x| = y := abs_of_neg hx_lt
    rw [habs_x]
    have hexp_ge1 : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
    rw [abs_of_nonpos (by linarith), neg_sub]
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
    have hprod : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hprod] at hmul
    linarith

private lemma sdmq_continuous_patch_uin {G : Type*} [TopologicalSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦ patchDomLinks M D u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchDomLinks
  by_cases he : domIntLinkPred M D e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma sdmq_duhamelBoltzmann_cont_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) :
    Continuous (duhamelDomBoltzmann s β M D W₀ W₁ t) ∧
    0 < ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D) := by
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  have hbd_c : Continuous (domBdryActionDiff4D s M D W₀ W₁) := by
    unfold domBdryActionDiff4D
    refine continuous_finsetSum _ fun p' _ ↦ ?_
    exact (hs.comp ((continuous_plaquetteHolonomy4D G p').comp
      (sdmq_continuous_patch_uin M D W₁))).sub
      (hs.comp ((continuous_plaquetteHolonomy4D G p').comp
        (sdmq_continuous_patch_uin M D W₀)))
  have hwt_c : Continuous (duhamelDomBoltzmann s β M D W₀ W₁ t) := by
    unfold duhamelDomBoltzmann
    exact ((continuous_wilsonBoltzmann4D G hs β).comp (sdmq_continuous_patch_uin M D W₀)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hbd_c)))
  obtain ⟨u_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hwt_c.continuousOn
  have hpos : 0 < duhamelDomBoltzmann s β M D W₀ W₁ t u_min := by
    unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hle := MeasureTheory.integral_mono
    (MeasureTheory.integrable_const (μ := domLinkHaar4D G M D)
      (duhamelDomBoltzmann s β M D W₀ W₁ t u_min))
    (hwt_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u ↦ hmin (Set.mem_univ u))
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hle
  exact ⟨hwt_c, lt_of_lt_of_le hpos hle⟩

private lemma sdmq_duhamelIntMean_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hg_bd : ∀ u_in, |g u_in| ≤ Mg) :
    |duhamelIntMean G s β M D W₀ W₁ t g| ≤ Mg := by
  obtain ⟨hw_c, hZ_pos⟩ := sdmq_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t
  have _ := hMg0
  have hw_nn : ∀ u_in, 0 ≤ duhamelDomBoltzmann s β M D W₀ W₁ t u_in := fun _ ↦ by
    unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hi_w := sdmq_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in) hw_c
  have hi_wg := sdmq_integrable_domLinkHaar4D M D
    (fun u_in ↦ duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in) (hw_c.mul hg)
  unfold duhamelIntMean
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos, mul_comm Mg _]
  calc |∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in ∂(domLinkHaar4D G M D)|
      ≤ ∫ u_in, |duhamelDomBoltzmann s β M D W₀ W₁ t u_in * g u_in|
          ∂(domLinkHaar4D G M D) := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in * Mg
          ∂(domLinkHaar4D G M D) := by
        refine MeasureTheory.integral_mono hi_wg.abs (hi_w.mul_const Mg) fun u_in ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn u_in)]
        exact mul_le_mul_of_nonneg_left (hg_bd u_in) (hw_nn u_in)
    _ = (∫ u_in, duhamelDomBoltzmann s β M D W₀ W₁ t u_in ∂(domLinkHaar4D G M D)) * Mg :=
        MeasureTheory.integral_mul_const Mg _

private lemma sdmq_duhamelIntMean_step_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t₁ δ : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg M_bdry : ℝ} (hMg0 : 0 ≤ Mg) (hMb0 : 0 ≤ M_bdry)
    (hg_bd : ∀ u_in, |g u_in| ≤ Mg)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelIntMean G s β M D W₀ W₁ (t₁ + δ) g -
      duhamelIntMean G s β M D W₀ W₁ t₁ g| ≤
      2 * |δ| * |β| * Mg * M_bdry * Real.exp (|δ| * |β| * M_bdry) := by
  set μD := domLinkHaar4D G M D
  set w₁ := duhamelDomBoltzmann s β M D W₀ W₁ t₁
  set w₂ := duhamelDomBoltzmann s β M D W₀ W₁ (t₁ + δ)
  set c₁ := duhamelIntMean G s β M D W₀ W₁ t₁ g
  obtain ⟨hw₁_c, hZ₁_pos⟩ := sdmq_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ t₁
  obtain ⟨hw₂_c, hZ₂_pos⟩ :=
    sdmq_duhamelBoltzmann_cont_pos G hs β M D W₀ W₁ (t₁ + δ)
  have hc₁_bd : |c₁| ≤ Mg :=
    sdmq_duhamelIntMean_abs_le G hs β M D W₀ W₁ t₁ hg hMg0 hg_bd
  have hw₂_nn : ∀ u_in, 0 ≤ w₂ u_in := fun _ ↦ by
    dsimp [w₂]; unfold duhamelDomBoltzmann wilsonBoltzmann4D
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hw₁_rel : ∀ u_in, w₁ u_in =
      w₂ u_in * Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in)) := by
    intro u_in
    dsimp [w₁, w₂]
    unfold duhamelDomBoltzmann
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hi_w₁ : Integrable w₁ μD := sdmq_integrable_domLinkHaar4D M D w₁ hw₁_c
  have hi_w₂ : Integrable w₂ μD := sdmq_integrable_domLinkHaar4D M D w₂ hw₂_c
  have hi_w₁g : Integrable (fun u_in ↦ w₁ u_in * g u_in) μD :=
    sdmq_integrable_domLinkHaar4D M D (fun u_in ↦ w₁ u_in * g u_in) (hw₁_c.mul hg)
  have hi_w₂g : Integrable (fun u_in ↦ w₂ u_in * g u_in) μD :=
    sdmq_integrable_domLinkHaar4D M D (fun u_in ↦ w₂ u_in * g u_in) (hw₂_c.mul hg)
  have hdiff_c : Continuous (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) :=
    (hw₂_c.sub hw₁_c).mul (hg.sub continuous_const)
  have hi_diff : Integrable (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) μD :=
    sdmq_integrable_domLinkHaar4D M D _ hdiff_c
  have hzero₁ : ∫ u_in, w₁ u_in * (g u_in - c₁) ∂μD = 0 := by
    have hpt : (fun u_in ↦ w₁ u_in * (g u_in - c₁)) =
        fun u_in ↦ w₁ u_in * g u_in - w₁ u_in * c₁ := by funext u_in; ring
    rw [hpt, MeasureTheory.integral_sub hi_w₁g (hi_w₁.mul_const c₁),
      MeasureTheory.integral_mul_const]
    dsimp [c₁, duhamelIntMean, w₁, μD]
    rw [mul_div_cancel₀ _ hZ₁_pos.ne', sub_self]
  have hident : duhamelIntMean G s β M D W₀ W₁ (t₁ + δ) g - c₁ =
      (∫ u_in, (w₂ u_in - w₁ u_in) * (g u_in - c₁) ∂μD) /
        (∫ u_in, w₂ u_in ∂μD) := by
    have hpt : (fun u_in ↦ (w₂ u_in - w₁ u_in) * (g u_in - c₁)) =
        fun u_in ↦ (w₂ u_in * g u_in - w₂ u_in * c₁) - w₁ u_in * (g u_in - c₁) := by
      funext u_in; ring
    have hi_sub2 : Integrable (fun u_in ↦ w₂ u_in * g u_in - w₂ u_in * c₁) μD :=
      hi_w₂g.sub (hi_w₂.mul_const c₁)
    have hi_sub1 : Integrable (fun u_in ↦ w₁ u_in * (g u_in - c₁)) μD := by
      have hp1 : (fun u_in ↦ w₁ u_in * (g u_in - c₁)) =
          fun u_in ↦ w₁ u_in * g u_in - w₁ u_in * c₁ := by funext u_in; ring
      rw [hp1]; exact hi_w₁g.sub (hi_w₁.mul_const c₁)
    rw [hpt, MeasureTheory.integral_sub hi_sub2 hi_sub1, hzero₁, sub_zero,
      MeasureTheory.integral_sub hi_w₂g (hi_w₂.mul_const c₁),
      MeasureTheory.integral_mul_const]
    dsimp [duhamelIntMean, w₂, μD]
    field_simp [hZ₂_pos.ne']
  set K : ℝ := 2 * |δ| * |β| * Mg * M_bdry * Real.exp (|δ| * |β| * M_bdry)
  rw [hident, abs_div, abs_of_pos hZ₂_pos, div_le_iff₀ hZ₂_pos]
  calc |∫ u_in, (w₂ u_in - w₁ u_in) * (g u_in - c₁) ∂μD|
      ≤ ∫ u_in, |(w₂ u_in - w₁ u_in) * (g u_in - c₁)| ∂μD :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u_in, w₂ u_in * K ∂μD := by
        refine MeasureTheory.integral_mono hi_diff.abs (hi_w₂.mul_const K) fun u_in ↦ ?_
        have hrew : w₂ u_in - w₁ u_in =
            w₂ u_in * (1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))) := by
          rw [hw₁_rel u_in]; ring
        rw [hrew, abs_mul, abs_mul, abs_of_nonneg (hw₂_nn u_in)]
        have hx_le : |δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in| ≤
            |δ| * |β| * M_bdry := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hbd_bd u_in) (mul_nonneg (abs_nonneg δ) (abs_nonneg β))
        have hexp_step : |1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))| ≤
            (|δ| * |β| * M_bdry) * Real.exp (|δ| * |β| * M_bdry) :=
          (sdmq_abs_one_sub_exp_neg_le _).trans
            (mul_le_mul hx_le (Real.exp_le_exp.mpr hx_le) (Real.exp_pos _).le (by positivity))
        have hg_step : |g u_in - c₁| ≤ 2 * Mg :=
          (abs_sub _ _).trans (by linarith [hg_bd u_in, hc₁_bd])
        have hprod : |1 - Real.exp (-(δ * β * domBdryActionDiff4D s M D W₀ W₁ u_in))| *
            |g u_in - c₁| ≤ K := by
          calc _ ≤ ((|δ| * |β| * M_bdry) * Real.exp (|δ| * |β| * M_bdry)) * (2 * Mg) :=
                mul_le_mul hexp_step hg_step (abs_nonneg _) (by positivity)
            _ = K := by dsimp [K]; ring
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (hw₂_nn u_in)
    _ = K * ∫ u_in, w₂ u_in ∂μD := by rw [MeasureTheory.integral_mul_const, mul_comm]

/-- **`SDMQ1a` (`duhamelIntMean_sub_zero_abs_le`):**
    **Exponential-Free Duhamel Interior-Mean Lipschitz Theorem (`0` open hypotheses!):**
    for every `t, beta : ℝ` and bounded continuous `g : (Subtype (domIntLinkPred M D) → G) →
    ℝ`,
    `|duhamelIntMean ... t g - duhamelIntMean ... 0 g| <= 2 * |t| * |beta| * Mg * M_bdry`. -/
theorem duhamelIntMean_sub_zero_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {g : (Subtype (domIntLinkPred M D) → G) → ℝ} (hg : Continuous g)
    {Mg M_bdry : ℝ} (hMg0 : 0 ≤ Mg) (hMb0 : 0 ≤ M_bdry)
    (hg_bd : ∀ u_in, |g u_in| ≤ Mg)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelIntMean G s β M D W₀ W₁ t g -
      duhamelIntMean G s β M D W₀ W₁ 0 g| ≤
      2 * |t| * |β| * Mg * M_bdry := by
  have hn_bound : ∀ n : ℕ,
      |duhamelIntMean G s β M D W₀ W₁ t g -
        duhamelIntMean G s β M D W₀ W₁ 0 g| ≤
      2 * |t| * |β| * Mg * M_bdry *
        Real.exp (|t| * |β| * M_bdry / ((n : ℝ) + 1)) := by
    intro n
    set N_r : ℝ := (n : ℝ) + 1
    have hNr_pos : 0 < N_r := by dsimp [N_r]; positivity
    let f : ℕ → ℝ := fun k ↦
      duhamelIntMean G s β M D W₀ W₁ (((k : ℝ) / N_r) * t) g
    have hf0 : f 0 = duhamelIntMean G s β M D W₀ W₁ 0 g := by simp [f]
    have hfn : f (n + 1) = duhamelIntMean G s β M D W₀ W₁ t g := by
      dsimp [f]
      have h1 : ((n + 1 : ℕ) : ℝ) / N_r * t = t := by
        dsimp [N_r]; push_cast; field_simp [hNr_pos.ne']
      rw [h1]
    have htele : f (n + 1) - f 0 = ∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k) :=
      (Finset.sum_range_sub f (n + 1)).symm
    rw [← hfn, ← hf0, htele]
    have hstep_k : ∀ k : ℕ,
        |f (k + 1) - f k| ≤
          (2 * |t| * |β| * Mg * M_bdry * Real.exp (|t| * |β| * M_bdry / N_r)) / N_r := by
      intro k
      have harg : (((k + 1 : ℕ) : ℝ) / N_r) * t =
          (((k : ℝ) / N_r) * t) + (t / N_r) := by push_cast; ring
      dsimp [f]; rw [harg]
      have hs_k := sdmq_duhamelIntMean_step_abs_le G hs β M D W₀ W₁
        (((k : ℝ) / N_r) * t) (t / N_r) hg hMg0 hMb0 hg_bd hbd_bd
      have habs_d : |t / N_r| = |t| / N_r := by rw [abs_div, abs_of_pos hNr_pos]
      rw [habs_d] at hs_k
      have heq1 : |t| / N_r * |β| * M_bdry = |t| * |β| * M_bdry / N_r := by ring
      have heq2 : 2 * (|t| / N_r) * |β| * Mg * M_bdry *
          Real.exp (|t| * |β| * M_bdry / N_r) =
          (2 * |t| * |β| * Mg * M_bdry *
            Real.exp (|t| * |β| * M_bdry / N_r)) / N_r := by ring
      rw [heq1, heq2] at hs_k
      exact hs_k
    calc |∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k)|
        ≤ ∑ k ∈ Finset.range (n + 1), |f (k + 1) - f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1),
            ((2 * |t| * |β| * Mg * M_bdry *
              Real.exp (|t| * |β| * M_bdry / N_r)) / N_r) :=
          Finset.sum_le_sum fun k _ ↦ hstep_k k
      _ = 2 * |t| * |β| * Mg * M_bdry * Real.exp (|t| * |β| * M_bdry / N_r) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [N_r]; push_cast; field_simp [hNr_pos.ne']
  have hdiv_zero :
      Tendsto (fun n : ℕ ↦ (|t| * |β| * M_bdry) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hexp_one : Tendsto
      (fun n : ℕ ↦ 2 * |t| * |β| * Mg * M_bdry *
        Real.exp ((|t| * |β| * M_bdry) / ((n : ℝ) + 1)))
      atTop (𝓝 (2 * |t| * |β| * Mg * M_bdry * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp hdiv_zero).const_mul _
  rw [Real.exp_zero, mul_one] at hexp_one
  exact ge_of_tendsto hexp_one (Eventually.of_forall hn_bound)

/-- **`SDMQ1b` (`duhamelDomCov_sub_zero_abs_le`):**
    **Exponential-Free Duhamel Covariance Variation Bound (`0` open hypotheses!):**
    `|duhamelDomCov ... t Phi psi - duhamelDomCov ... 0 Phi psi| <=
      6 * |t| * |beta| * M_Phi * M_psi * M_bdry`. -/
theorem duhamelDomCov_sub_zero_abs_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {ψ : (Subtype (domIntLinkPred M D) → G) → ℝ} (hψ : Continuous ψ)
    {M_Φ M_ψ M_bdry : ℝ} (hMΦ0 : 0 ≤ M_Φ) (hMψ0 : 0 ≤ M_ψ) (hMb0 : 0 ≤ M_bdry)
    (hΦ_bd : ∀ u_in, |Φ (patchDomLinks M D u_in W₀)| ≤ M_Φ)
    (hψ_bd : ∀ u_in, |ψ u_in| ≤ M_ψ)
    (hbd_bd : ∀ u_in, |domBdryActionDiff4D s M D W₀ W₁ u_in| ≤ M_bdry) :
    |duhamelDomCov G s β M D W₀ W₁ t Φ ψ -
      duhamelDomCov G s β M D W₀ W₁ 0 Φ ψ| ≤
      6 * |t| * |β| * M_Φ * M_ψ * M_bdry :=
  duhamelDomCov_sub_zero_abs_le_sbag G hs β M D W₀ W₁ t hΦ hψ hMΦ0 hMψ0 hMb0 hΦ_bd
    hψ_bd hbd_bd

/-! ## Section 2 (`SDMQ2`). Scale-Consistent `3 * |beta| * M_psi * M_bdry` Remainder, Deficit-Sum
    Sup Obstruction, and Exact Comb-Gauge-Fixed Cold-Wall Tower Identity -/

/-- Open `l_∞` torus ball `{u | torusInfDist M 0 u < r}` around `0`. -/
abbrev ballSites4D (M r : ℕ) [NeZero M] : Finset (Site4D (cube4 M)) :=
  torusInfBall4D M 0 r

/-- Single-plaquette boundary Duhamel integral on `ballSites4D M r` for `plaqCubeCellField s 0`. -/
def ballSurfacePlaqDuhamelInt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (p : Plaquette4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  plaqBdryDuhamelInt G s β M (ballSites4D M r) 1 U (plaqCubeCellField s 0) p

/-- Cold-interior `t = 0` endpoint of `ballSurfacePlaqDuhamelInt`. -/
def ballSurfacePlaqZeroEndpoint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (p : Plaquette4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  duhamelDomCov G s β M (ballSites4D M r) 1 U 0 (plaqCubeCellField s 0)
    (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M (ballSites4D M r) u_in U) p) -
      s (plaquetteHolonomy4D (patchDomLinks M (ballSites4D M r) u_in 1) p))

/-- Second-order Duhamel remainder `ballSurfacePlaqDuhamelInt - ballSurfacePlaqZeroEndpoint`. -/
def ballSurfacePlaqSecondOrderRem
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (p : Plaquette4D (cube4 M))
    (U : Link4D (cube4 M) → G) : ℝ :=
  ballSurfacePlaqDuhamelInt G s β M r p U - ballSurfacePlaqZeroEndpoint G s β M r p U

/-- **`SDMQ2a` (`abs_ballSurfacePlaqSecondOrderRem_le_quadratic`):**
    **Scale-Consistent Manifestly Quadratic Second-Order Duhamel Remainder (`§9CR.3`--`§9CR.4`,
    `0` open hypotheses, `0` `s 1` factor!):**
    uses `abs_plaqCubeCellField_le` (`<= 1`) and exact integration of `6 * t * |beta|` on `[0, 1]`
    to prove **both** `<= 3 * |beta| * M_psi * M_bdry` and `<= 6 * |beta| * M_psi * M_bdry`! -/
theorem abs_ballSurfacePlaqSecondOrderRem_le_quadratic
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) (M r : ℕ) [NeZero M] (p : Plaquette4D (cube4 M))
    (U : Link4D (cube4 M) → G)
    {M_ψ M_bdry : ℝ} (hMψ0 : 0 ≤ M_ψ) (hMb0 : 0 ≤ M_bdry)
    (hψ_bd : ∀ u_in : Subtype (domIntLinkPred M (ballSites4D M r)) → G,
      |s (plaquetteHolonomy4D (patchDomLinks M (ballSites4D M r) u_in U) p) -
        s (plaquetteHolonomy4D (patchDomLinks M (ballSites4D M r) u_in 1) p)| ≤ M_ψ)
    (hbd_bd : ∀ u_in : Subtype (domIntLinkPred M (ballSites4D M r)) → G,
      |domBdryActionDiff4D s M (ballSites4D M r) 1 U u_in| ≤ M_bdry) :
    |ballSurfacePlaqSecondOrderRem G s β M r p U| ≤ 3 * |β| * M_ψ * M_bdry ∧
    |ballSurfacePlaqSecondOrderRem G s β M r p U| ≤ 6 * |β| * M_ψ * M_bdry := by
  set D := ballSites4D M r
  have : IsProbabilityMeasure (domLinkHaar4D G M D) := by unfold domLinkHaar4D; infer_instance
  let ψ : (Subtype (domIntLinkPred M D) → G) → ℝ := fun u_in ↦
    s (plaquetteHolonomy4D (patchDomLinks M D u_in U) p) -
      s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p)
  let f_cov : ℝ → ℝ := fun t ↦
    duhamelDomCov G s β M D 1 U t (plaqCubeCellField s 0) ψ
  have hp_u := sdmq_continuous_patch_uin M D U
  have hp_1 := sdmq_continuous_patch_uin M D (1 : Link4D (cube4 M) → G)
  have hψ_c : Continuous ψ :=
    (hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_u)).sub
      (hs.comp ((continuous_plaquetteHolonomy4D G p).comp hp_1))
  have hbd_c : Continuous (domBdryActionDiff4D s M D 1 U) := by
    unfold domBdryActionDiff4D
    refine continuous_finsetSum _ fun p' _ ↦ ?_
    exact (hs.comp ((continuous_plaquetteHolonomy4D G p').comp hp_u)).sub
      (hs.comp ((continuous_plaquetteHolonomy4D G p').comp hp_1))
  have hwt_j : Continuous (fun q : ℝ × (Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D 1 U q.1 q.2) := by
    unfold duhamelDomBoltzmann
    exact (((continuous_wilsonBoltzmann4D G hs β).comp hp_1).comp continuous_snd).mul
      (Real.continuous_exp.comp
        (continuous_fst.mul (continuous_const.mul (hbd_c.comp continuous_snd))))
  have hΦ_c := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M))
  have hZ_c := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D 1 U t u_in) hwt_j isCompact_univ
  simp only [Measure.restrict_univ] at hZ_c
  have hc1 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D 1 U t u_in *
        (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in))
    (hwt_j.mul (((hΦ_c.comp hp_1).comp continuous_snd).mul (hψ_c.comp continuous_snd)))
    isCompact_univ
  simp only [Measure.restrict_univ] at hc1
  have hc2 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D 1 U t u_in *
        plaqCubeCellField s 0 (patchDomLinks M D u_in 1))
    (hwt_j.mul ((hΦ_c.comp hp_1).comp continuous_snd)) isCompact_univ
  simp only [Measure.restrict_univ] at hc2
  have hc3 := continuous_parametric_integral_of_continuous (μ := domLinkHaar4D G M D)
    (f := fun (t : ℝ) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      duhamelDomBoltzmann s β M D 1 U t u_in * ψ u_in)
    (hwt_j.mul (hψ_c.comp continuous_snd)) isCompact_univ
  simp only [Measure.restrict_univ] at hc3
  have hZ_ne : ∀ t : ℝ,
      (∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in ∂(domLinkHaar4D G M D)) ≠ 0 :=
    fun t ↦ (sdmq_duhamelBoltzmann_cont_pos G hs β M D 1 U t).2.ne'
  have hf_cont : Continuous f_cov := by
    have hrew : f_cov = fun t ↦
        (∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in *
            (plaqCubeCellField s 0 (patchDomLinks M D u_in 1) * ψ u_in)
          ∂(domLinkHaar4D G M D)) /
          (∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in ∂(domLinkHaar4D G M D)) -
        ((∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in *
            plaqCubeCellField s 0 (patchDomLinks M D u_in 1) ∂(domLinkHaar4D G M D)) /
          (∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in ∂(domLinkHaar4D G M D))) *
        ((∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in * ψ u_in
            ∂(domLinkHaar4D G M D)) /
          (∫ u_in, duhamelDomBoltzmann s β M D 1 U t u_in ∂(domLinkHaar4D G M D))) :=
      rfl
    rw [hrew]
    exact (hc1.div hZ_c hZ_ne).sub ((hc2.div hZ_c hZ_ne).mul (hc3.div hZ_c hZ_ne))
  have hΦ_bd : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      |plaqCubeCellField s 0 (patchDomLinks M D u_in 1)| ≤ 1 :=
    fun u_in ↦ abs_plaqCubeCellField_le s habs hs1 0 (patchDomLinks M D u_in 1)
  have hrem_int : ballSurfacePlaqSecondOrderRem G s β M r p U =
      ∫ t in (0 : ℝ)..1, (f_cov t - f_cov 0) := by
    unfold ballSurfacePlaqSecondOrderRem ballSurfacePlaqDuhamelInt
      plaqBdryDuhamelInt ballSurfacePlaqZeroEndpoint
    change (∫ t in (0 : ℝ)..1, f_cov t) - f_cov 0 = _
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := f_cov 0)), intervalIntegral.integral_const]
    simp
  set C_lip : ℝ := 6 * |β| * M_ψ * M_bdry
  have hint_diff : IntervalIntegrable (fun t : ℝ ↦ |f_cov t - f_cov 0|) volume 0 1 :=
    (hf_cont.sub continuous_const).abs.intervalIntegrable 0 1
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ C_lip * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..1, |f_cov t - f_cov 0|) ≤
      ∫ t in (0 : ℝ)..1, C_lip * t := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_diff hint_lin fun t ht ↦ ?_
    have hcov_t := duhamelDomCov_sub_zero_abs_le G hs β M D 1 U t hΦ_c hψ_c
      zero_le_one hMψ0 hMb0 hΦ_bd hψ_bd hbd_bd
    rw [abs_of_nonneg ht.1] at hcov_t
    calc |f_cov t - f_cov 0|
        ≤ 6 * t * |β| * 1 * M_ψ * M_bdry := hcov_t
      _ = C_lip * t := by dsimp [C_lip]; ring
  have habs_int : |∫ t in (0 : ℝ)..1, (f_cov t - f_cov 0)| ≤
      ∫ t in (0 : ℝ)..1, |f_cov t - f_cov 0| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hlin_eval : (∫ t in (0 : ℝ)..1, C_lip * t) = 3 * |β| * M_ψ * M_bdry := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    dsimp [C_lip]; ring
  have h3 : |ballSurfacePlaqSecondOrderRem G s β M r p U| ≤ 3 * |β| * M_ψ * M_bdry := by
    rw [hrem_int]
    exact (habs_int.trans hmono).trans_eq hlin_eval
  have h6 : |ballSurfacePlaqSecondOrderRem G s β M r p U| ≤ 6 * |β| * M_ψ * M_bdry := by
    have hnn : 0 ≤ |β| * M_ψ * M_bdry :=
      mul_nonneg (mul_nonneg (abs_nonneg β) hMψ0) hMb0
    linarith
  exact ⟨h3, h6⟩

/-- **`SDMQ2b` (`sum_coldInt_plaqDeficit_le_sup_bdryActionDiff`):**
    **Exact Cold-Interior Boundary Deficit Sum Obstruction (`§9CR.5`, `0` open hypotheses!):**
    at `u_in = 1`, `domBdryActionDiff4D s M D 1 U 1 = - ∑_{q ∈ ∂D} (s 1 - s(K_q U))`, so any
    uniform-in-`u_in` bound `M_bdry` obeys `∑_{q ∈ ∂D} (s 1 - s(K_q U)) <= M_bdry`. -/
theorem sum_coldInt_plaqDeficit_le_sup_bdryActionDiff
    {G : Type*} [Group G] {s : G → ℝ} (h_le : ∀ g : G, s g ≤ s 1)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (U : Link4D (cube4 M) → G)
    {M_bdry : ℝ}
    (hbd_bd : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      |domBdryActionDiff4D s M D 1 U u_in| ≤ M_bdry) :
    domBdryActionDiff4D s M D 1 U 1 =
      -(∑ q ∈ domBdryPlaqs M D,
          (s 1 - s (plaquetteHolonomy4D (patchDomLinks M D 1 U) q))) ∧
    (∑ q ∈ domBdryPlaqs M D,
        (s 1 - s (plaquetteHolonomy4D (patchDomLinks M D 1 U) q))) ≤ M_bdry := by
  have hp11 : patchDomLinks M D (1 : Subtype (domIntLinkPred M D) → G)
      (1 : Link4D (cube4 M) → G) = 1 := by
    funext e; unfold patchDomLinks
    by_cases he : domIntLinkPred M D e <;> simp [he]
  have hhol1 : ∀ q, plaquetteHolonomy4D (1 : Link4D (cube4 M) → G) q = 1 := fun q ↦ by
    unfold plaquetteHolonomy4D; simp
  have hid : domBdryActionDiff4D s M D 1 U 1 =
      -(∑ q ∈ domBdryPlaqs M D,
          (s 1 - s (plaquetteHolonomy4D (patchDomLinks M D 1 U) q))) := by
    unfold domBdryActionDiff4D
    rw [hp11, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hhol1 q]; ring
  have hsum_nn : 0 ≤ ∑ q ∈ domBdryPlaqs M D,
      (s 1 - s (plaquetteHolonomy4D (patchDomLinks M D 1 U) q)) :=
    Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr (h_le _)
  have h1 := hbd_bd 1
  rw [hid, abs_neg, abs_of_nonneg hsum_nn] at h1
  exact ⟨hid, h1⟩

/-- **`SDMQ2c` (`coldWall_shift_eq_ymExpect4D_combFixed_diff`):**
    **Exact Concentric-Ball-Free Comb-Gauge-Fixed Cold-Wall Tower Identity (`§9CR.10(c)`,
    `0` open hypotheses!):**
    combines `ymExpect4D_domCondExpect_tower` (`RoughStoppingDomainStrongMarkov4D`) with `SBAG1c`
    (`domCondExpect_gaugeTransform4D`) to express the cold-wall shift `fieldMean - domCondExpect
    ... D Φ_0 1` **identically** as the full-torus expectation of `domCondExpect ... D Φ_0
    (combFixedConfig4D M U) - domCondExpect ... D Φ_0 1`! -/
theorem coldWall_shift_eq_ymExpect4D_combFixed_diff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M))) :
    fieldMean s β (cube4 M) (plaqCubeCellField s) -
        domCondExpect G s β M D (plaqCubeCellField s 0) 1 =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ domCondExpect G s β M D (plaqCubeCellField s 0) (combFixedConfig4D M U) -
          domCondExpect G s β M D (plaqCubeCellField s 0) 1) := by
  have hΦ_c := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M))
  have hΦ_gi : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField s 0 (gaugeTransform4D γ U) = plaqCubeCellField s 0 U := fun γ U ↦ by
    unfold plaqCubeCellField
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have htow := ymExpect4D_domCondExpect_tower (G := G) hs β D
    (g := fun _ ↦ (1 : ℝ)) measurable_const (Mg := 1) (fun _ ↦ by norm_num) hΦ_c
    (fun _ _ _ ↦ rfl)
  simp only [one_mul] at htow
  have hcomb_eq : ∀ U : Link4D (cube4 M) → G,
      domCondExpect G s β M D (plaqCubeCellField s 0) U =
        domCondExpect G s β M D (plaqCubeCellField s 0) (combFixedConfig4D M U) := fun U ↦
    ((domCondExpect_gaugeTransform4D hs hs_conj β D hΦ_c
      (torusSignedCombHolonomy4D M U) U).2 (hΦ_gi _)).symm
  have hdce_c : Continuous (domCondExpect G s β M D (plaqCubeCellField s 0)) := by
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
        plaqCubeCellField s 0 (patchDomLinks M D u_in W))
      (hB.mul (hΦ_c.comp hpatch)) isCompact_univ
    simp only [Measure.restrict_univ] at hn
    have hZ_ne : ∀ W, (∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W)
        ∂(domLinkHaar4D G M D)) ≠ 0 := fun W ↦ by
      have h0 := (sdmq_duhamelBoltzmann_cont_pos G hs β M D W W 0).2
      unfold duhamelDomBoltzmann at h0
      simpa only [zero_mul, Real.exp_zero, mul_one] using h0.ne'
    exact hn.div hp hZ_ne
  set c₁ := domCondExpect G s β M D (plaqCubeCellField s 0) 1
  have hfm : fieldMean s β (cube4 M) (plaqCubeCellField s) =
      ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0) := rfl
  rw [hfm, htow]
  have hsub : ymExpect4D G s β (cube4 M) (domCondExpect G s β M D (plaqCubeCellField s 0)) -
    c₁ =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ domCondExpect G s β M D (plaqCubeCellField s 0) U - c₁) := by
    rw [WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hdce_c continuous_const,
      WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) c₁]
  rw [hsub]
  congr 1
  funext U
  rw [hcomb_eq U]

/-! ## Section 3 (`SDMQ3`). `§9CR`-Reconciled Comb-Gauge-Fixed Cold-Wall Tower + Duhamel `hoffB` -/

/-- **`SDMQ3` (`hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel`):**
    **`§9CR.2` & `§9CR.7`--`§9CR.10(c)`-Reconciled All-20-Families `hoffB` Weld (`0` raw-`U` Haar
    frames, `0` `sup_{u_in}` envelopes!):**
    welds `SDMQ2c` (`coldWall_shift_eq_ymExpect4D_combFixed_diff`) directly into `SBAG3b`, reducing
    **both** the boundary Duhamel term and the cold-wall shift to the comb-gauge-fixed configuration
    `combFixedConfig4D M_m ·`! -/
theorem hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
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
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (htorus_comb_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
              (plaqCubeCellField F_sc.wilsonPlaq 0)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) U) -
            domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
              (plaqCubeCellField F_sc.wilsonPlaq 0) 1)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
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
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs_conj : ∀ h u : G_sc, F_sc.wilsonPlaq (h * u * h⁻¹) = F_sc.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G_sc F_sc.rep h u
  have hcw : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField F_sc.wilsonPlaq 0) 1 -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F_sc.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4) := by
    filter_upwards [htorus_comb_shift] with m htm R hR_gt hRa W hW
    have htow := coldWall_shift_eq_ymExpect4D_combFixed_diff hs_cont hs_conj (β_sc m)
      (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
    rw [abs_sub_comm, htow]
    exact htm R hR_gt hRa W hW
  exact hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    F_sc R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1 hK_top hβ_top
    (fun m _ W ↦ torusSignedCombHolonomy4D (twoLoopTorusSide M₁ K m) W)
    Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw

/-! ## Section 4 (`SDMQ4`). `SU(2)` / `SU(3)` Checks: `beta = 0`, Pure-Gauge `1^g` Vanishing, &
    Scale-Consistent `3 * |beta|` Bound -/

/-- **`SDMQ4` (`sdmq_su2_su3_checks_beta_zero_and_pureGauge_vanishing`):**
    Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. Exact `beta = 0` vanishing of `ballSurfacePlaqSecondOrderRem` on `SU2Group` and `SUNGroup 3`
       at **any** configuration `U` (directly from `SDMQ2a`);
    2. Exact pure-gauge vanishing `ballSurfacePlaqSecondOrderRem ... beta ... (combFixedConfig4D 16
       (gaugeTransform4D g 1)) = 0` at **every** `beta : ℝ` and **every** site function `g` on
       `SU2Group`!
    3. Scale-consistent `3 * |beta| * M_psi * M_bdry` bound without `s 1` (`§9CR.3`--`§9CR.4`). -/
theorem sdmq_su2_su3_checks_beta_zero_and_pureGauge_vanishing
    (β : ℝ) (g : Site4D (cube4 16) → SU2Group)
    (p : Plaquette4D (cube4 16))
    (U₂ : Link4D (cube4 16) → SU2Group)
    (U₃ : Link4D (cube4 16) → SUNGroup 3) :
    ballSurfacePlaqSecondOrderRem SU2Group sbagSu2Plaq 0 16 2 p U₂ = 0 ∧
    ballSurfacePlaqSecondOrderRem (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 2 p U₃ = 0 ∧
    ballSurfacePlaqSecondOrderRem SU2Group sbagSu2Plaq β 16 2 p
      (combFixedConfig4D 16 (gaugeTransform4D g 1)) = 0 ∧
    |ballSurfacePlaqSecondOrderRem SU2Group sbagSu2Plaq β 16 2 p U₂| ≤
      3 * |β| * (2 * sbagSu2Plaq 1) *
        (2 * sbagSu2Plaq 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card) := by
  have hs2_c : Continuous sbagSu2Plaq :=
    continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs2_conj : ∀ h u : SU2Group, sbagSu2Plaq (h * u * h⁻¹) = sbagSu2Plaq u :=
    fun h u ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep h u
  have hs2_pos : 0 < sbagSu2Plaq 1 := by
    change 0 < charPlaq SU2Group su2FaithfulCarrierRSGT.rep 1
    rw [charPlaq_one_dim]; norm_num
  have hs2_abs : ∀ u : SU2Group, |sbagSu2Plaq u| ≤ sbagSu2Plaq 1 := fun u ↦ by
    change |charPlaq SU2Group su2FaithfulCarrierRSGT.rep u| ≤
      charPlaq SU2Group su2FaithfulCarrierRSGT.rep 1
    rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim SU2Group su2FaithfulCarrierRSGT.rep u
  have hs3_c : Continuous sbagSu3Carrier.wilsonPlaq :=
    continuous_charPlaq (SUNGroup 3) sbagSu3Carrier.rep
  have hs3_pos : 0 < sbagSu3Carrier.wilsonPlaq 1 := by
    change 0 < charPlaq (SUNGroup 3) sbagSu3Carrier.rep 1
    rw [charPlaq_one_dim]; norm_num
  have hs3_abs : ∀ u : SUNGroup 3, |sbagSu3Carrier.wilsonPlaq u| ≤ sbagSu3Carrier.wilsonPlaq 1
    :=
    fun u ↦ by
      change |charPlaq (SUNGroup 3) sbagSu3Carrier.rep u| ≤
        charPlaq (SUNGroup 3) sbagSu3Carrier.rep 1
      rw [charPlaq_one_dim]; exact abs_charPlaq_le_dim (SUNGroup 3) sbagSu3Carrier.rep u
  have hcrude_ψ : ∀ {G : Type} [Group G] {s : G → ℝ} (habs : ∀ u, |s u| ≤ s 1)
      (U : Link4D (cube4 16) → G)
      (u_in : Subtype (domIntLinkPred 16 (ballSites4D 16 2)) → G),
      |s (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in U) p) -
        s (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in 1) p)| ≤
        2 * s 1 := fun habs U u_in ↦
    (abs_sub _ _).trans (by linarith [habs (plaquetteHolonomy4D
      (patchDomLinks 16 (ballSites4D 16 2) u_in U) p), habs (plaquetteHolonomy4D
      (patchDomLinks 16 (ballSites4D 16 2) u_in 1) p)])
  have hcrude_bd : ∀ {G : Type} [Group G] {s : G → ℝ} (habs : ∀ u, |s u| ≤ s 1)
      (U : Link4D (cube4 16) → G)
      (u_in : Subtype (domIntLinkPred 16 (ballSites4D 16 2)) → G),
      |domBdryActionDiff4D s 16 (ballSites4D 16 2) 1 U u_in| ≤
        2 * s 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card := by
    intro G _ s habs U u_in
    unfold domBdryActionDiff4D
    calc |∑ q ∈ domBdryPlaqs 16 (ballSites4D 16 2), _|
        ≤ ∑ q ∈ domBdryPlaqs 16 (ballSites4D 16 2),
            |s (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in U) q) -
              s (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in 1) q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ domBdryPlaqs 16 (ballSites4D 16 2), (2 * s 1) :=
          Finset.sum_le_sum fun q _ ↦ (abs_sub _ _).trans (by
            linarith [habs (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in U) q),
              habs (plaquetteHolonomy4D (patchDomLinks 16 (ballSites4D 16 2) u_in 1) q)])
      _ = 2 * s 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h0_2 := (abs_ballSurfacePlaqSecondOrderRem_le_quadratic SU2Group hs2_c hs2_abs hs2_pos
    0 16 2 p U₂ (M_ψ := 2 * sbagSu2Plaq 1)
    (M_bdry := 2 * sbagSu2Plaq 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card)
    (by positivity) (by positivity)
    (hcrude_ψ (G := SU2Group) (s := sbagSu2Plaq) hs2_abs U₂)
    (hcrude_bd (G := SU2Group) (s := sbagSu2Plaq) hs2_abs U₂)).1
  have h0_3 := (abs_ballSurfacePlaqSecondOrderRem_le_quadratic (SUNGroup 3) hs3_c hs3_abs hs3_pos
    0 16 2 p U₃ (M_ψ := 2 * sbagSu3Carrier.wilsonPlaq 1)
    (M_bdry := 2 * sbagSu3Carrier.wilsonPlaq 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card)
    (by positivity) (by positivity)
    (hcrude_ψ (G := SUNGroup 3) (s := sbagSu3Carrier.wilsonPlaq) hs3_abs U₃)
    (hcrude_bd (G := SUNGroup 3) (s := sbagSu3Carrier.wilsonPlaq) hs3_abs U₃)).1
  simp only [abs_zero, mul_zero, zero_mul, abs_nonpos_iff] at h0_2 h0_3
  have hΦ2_gi : ∀ (h : Site4D (cube4 16) → SU2Group) (U : Link4D (cube4 16) → SU2Group),
      plaqCubeCellField sbagSu2Plaq 0 (gaugeTransform4D h U) =
        plaqCubeCellField sbagSu2Plaq 0 U := fun h U ↦ by
    simp only [plaqCubeCellField, plaquetteHolonomy4D_gaugeTransform, hs2_conj]
  have hpure1 := (combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
    hs2_c hs2_conj β (ballSites4D 16 2) (continuous_plaqCubeCellField hs2_c 0) hΦ2_gi).2.2.2.1 g
  have hpure_rem := (abs_ballSurfacePlaqSecondOrderRem_le_quadratic SU2Group hs2_c hs2_abs hs2_pos
    β 16 2 p (combFixedConfig4D 16 (gaugeTransform4D g 1))
    (M_ψ := 0) (M_bdry := 0) le_rfl le_rfl
    (fun u_in ↦ by rw [hpure1, sub_self, abs_zero])
    (fun u_in ↦ by
      rw [hpure1]; unfold domBdryActionDiff4D
      rw [Finset.sum_eq_zero fun _ _ ↦ sub_self _, abs_zero])).1
  simp only [mul_zero, abs_nonpos_iff] at hpure_rem
  exact ⟨h0_2, h0_3, hpure_rem,
    (abs_ballSurfacePlaqSecondOrderRem_le_quadratic SU2Group hs2_c hs2_abs hs2_pos
      β 16 2 p U₂ (M_ψ := 2 * sbagSu2Plaq 1)
      (M_bdry := 2 * sbagSu2Plaq 1 * (domBdryPlaqs 16 (ballSites4D 16 2)).card)
      (by positivity) (by positivity)
      (hcrude_ψ (G := SU2Group) (s := sbagSu2Plaq) hs2_abs U₂)
      (hcrude_bd (G := SU2Group) (s := sbagSu2Plaq) hs2_abs U₂)).1⟩

end

end Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D
