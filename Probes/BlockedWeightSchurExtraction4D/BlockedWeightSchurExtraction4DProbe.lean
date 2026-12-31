/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# Known answers `K1`–`K7` for `Aperanton.BlockedWeightSchurExtraction4D`

Staked on `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 29.2, before this file was written:

1. `K1` (`k1_complete_square_and_gaussian_pushforward`): exact square completion around
   `schurSaddle` and multi-dimensional Gaussian integral pushforward at `aBlockUV`.
2. `K2` (`k2_ct_decay_checkerboard_deficit_and_step_sandwich`): Combes–Thomas off-diagonal
   decay, `≤ (2 / 3)` symbolic checkerboard deficit at `aBlockUV`, and general-`Q_f`
   linearized gauge kernel + plaquette sandwich.
3. `K3` (`k3_variational_iter_gauge_osc_and_treeEmbed`): `k`-step `S_cl_iter` non-abelian
   gauge invariance, pure-gauge vanishing, wire ceiling, `Measure.OscBound`, and
   `treeEmbedCoarseConfig` wire vanishing.
4. `K4` (`k4_mobius_log_ratio_reblock_and_gaussian_banach`): exact Möbius `log (W V / W 1)`
   identity, `SPLR4` patch/polymer/wrap decomposition, general `(κ, r₀)` Banach contraction,
   and `gaussianSchurGroupWeight` Banach + wrapping bounds.
5. `K5` (`k5_stepLargeField_fubini_mayer_and_cutoff`): `stepLargeFieldWeight` `linkHaar4D`
   Fubini identity, coarse-cell Mayer partition + `wilsonProb4D` bound, and continuous
   `[0, 1]` `coarseSmallFieldCutoff` additive decomposition.
6. `K6` (`k6_schurDressedTube_defect_bridge_and_ball_ceiling`): exact `dressedSwapDefect4D`
   bridge on `InSchurDressedUVTube` and uniform `theoryDefect` ceiling on `SchurUVTargetBall`.
7. `K7` (`k7_two_sided_schurUVTargetBall_wilson_guard`): two-sided `SchurUVTargetBall`
   bare-Wilson admission (`betaUVFloor G L ≤ β ≤ β_target`) vs hot-Wilson exclusion.
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D

local instance instNeZeroBoxFull4D_prb (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-- **K1:** exact square completion around `schurSaddle` and multi-dimensional Gaussian integral
    pushforward on `boxFull4D L_c` at `aBlockUV` (`8 > 0`). -/
theorem k1_complete_square_and_gaussian_pushforward
    (L_c : ℕ) [NeZero L_c] {β : ℝ} (hβ : 0 < β)
    (φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ)
    (B : Link4D (boxFull4D L_c) → ℝ) :
    let N := boxFull4D L_c
    jointIntraBlockQuad N aBlockUV φ B =
      quadFormMat (nonTreeHessMat N aBlockUV) (φ - schurSaddle N aBlockUV B) +
        quadFormMat (schurCoarseMat N aBlockUV) B ∧
    0 < multidimGaussZ (β • nonTreeHessMat N aBlockUV) ∧
    (∫ ψ : Site4D N × CellNonTreeIdx → ℝ,
        Real.exp (-(β / 2) * jointIntraBlockQuad N aBlockUV ψ B)) =
      multidimGaussZ (β • nonTreeHessMat N aBlockUV) *
        Real.exp (-(β / 2) * quadFormMat (schurCoarseMat N aBlockUV) B) := by
  intro N
  have ha : (0 : ℝ) < aBlockUV := by unfold aBlockUV; norm_num
  obtain ⟨_, hsq, _, _⟩ := jointIntraBlockQuad_complete_square_and_min (Nc := N) ha
  obtain ⟨hZ, hint, _⟩ := schurCoarseMat_gaussian_integral_pushforward (Nc := N) ha hβ B
  exact ⟨hsq φ B, hZ, hint⟩

/-- **K2:** Combes–Thomas off-diagonal decay of `schurCoarseMat`, symbolic `≤ (2 / 3)`
    checkerboard deficit at `aBlockUV`, and general-`Q_f` `schurStepMat` gauge-gradient
    annihilation + plaquette sandwich. -/
theorem k2_ct_decay_checkerboard_deficit_and_step_sandwich
    (L_c : ℕ) [NeZero L_c]
    {ℓ₁ ℓ₂ : Link4D (boxFull4D L_c)} (hne : ℓ₁ ≠ ℓ₂)
    {Q_f : Matrix (Link4D (boxFull4D (2 * L_c))) (Link4D (boxFull4D (2 * L_c))) ℝ}
    (hQf : Q_f.IsHermitian)
    (hQ_lo : ∀ A, (1 : ℝ) * coarsePlaqQuad (boxFull4D (2 * L_c)) A ≤ quadFormMat Q_f A)
    (hQ_hi : ∀ A, quadFormMat Q_f A ≤ (2 : ℝ) * coarsePlaqQuad (boxFull4D (2 * L_c)) A)
    (hQ_grad : ∀ χ_f, Q_f.mulVec (linGrad (boxFull4D (2 * L_c)) χ_f) = 0)
    (χ : Site4D (boxFull4D L_c) → ℝ) :
    let N := boxFull4D L_c
    |schurCoarseMat N aBlockUV ℓ₁ ℓ₂| ≤
      (200 * aBlockUV ^ 2 * Real.exp (2 * nonTreeCTRate aBlockUV) /
          nonTreeCoercivityConst aBlockUV) *
        Real.exp (-nonTreeCTRate aBlockUV * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ)) ∧
    0 < coarsePlaqQuad N (checkerboardMode4D L_c) ∧
    quadFormMat (schurCoarseMat N aBlockUV) (checkerboardMode4D L_c) ≤
      (2 / 3 : ℝ) * coarsePlaqQuad N (checkerboardMode4D L_c) ∧
    (schurStepMat (boxFull4D_double_eq L_c) aBlockUV Q_f).mulVec (linGrad N χ) = 0 ∧
    0 < schurStepLoConst 1 aBlockUV := by
  intro N
  have ha : (0 : ℝ) < aBlockUV := by unfold aBlockUV; norm_num
  have hdec := schurCoarseMat_offDiag_exp_decay ha hne
  obtain ⟨hp_pos, hp_le, _⟩ := checkerboardMode4D_schur_le_two_thirds_plaq L_c
  have hgrad := schurStepMat_mulVec_linGrad_eq_zero (boxFull4D_double_eq L_c)
    ha one_pos hQf hQ_lo hQ_grad χ
  have hsand := (schurStepMat_plaquette_sandwich (boxFull4D_double_eq L_c)
    ha one_pos hQf hQ_lo hQ_hi).1
  exact ⟨hdec, hp_pos, hp_le, hgrad, hsand⟩

/-- **K3:** `S_cl_iter` non-abelian gauge invariance, pure-gauge vanishing, wire ceiling,
    single-link `Measure.OscBound`, and `treeEmbedCoarseConfig` wire vanishing on `(G, L)`. -/
theorem k3_variational_iter_gauge_osc_and_treeEmbed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (L_c : ℕ) [NeZero L_c] (k : ℕ) (a_seq : Fin k → ℝ)
    (ha_seq : ∀ j, 0 ≤ a_seq j ∧ a_seq j ≤ aBlockUV)
    (g_c : Site4D (boxFull4D L_c) → G) (V : Link4D (boxFull4D L_c) → G) :
    let s := L.carrier.wilsonPlaq
    let N := boxFull4D L_c
    S_cl_iter (Nc := N) s k a_seq (gaugeTransform4D g_c V) =
      S_cl_iter (Nc := N) s k a_seq V ∧
    S_cl_iter (Nc := N) s k a_seq (gaugeTransform4D g_c (fun _ ↦ 1)) = 0 ∧
    Aperanton.Measure.OscBound (S_cl_iter (Nc := N) s k a_seq) (fun _ ↦ 16 * s 1) ∧
    stapledWireDeficit s (treeEmbedCoarseConfig (boxFull4D_double_eq L_c) V) V = 0 := by
  intro s N
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u := charPlaq_conj G L.carrier.rep
  have hs1 : s 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
  have hs1_nn : 0 ≤ s 1 := by rw [hs1]; exact Nat.cast_nonneg _
  have hs_abs : ∀ u : G, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]; exact abs_charPlaq_le_dim G L.carrier.rep u
  have hs_max : ∀ u : G, s u ≤ s 1 := fun u ↦ (le_abs_self _).trans (hs_abs u)
  have hs_min : ∀ u : G, -s 1 ≤ s u := fun u ↦ (abs_le.mp (hs_abs u)).1
  obtain ⟨hmain, _⟩ := S_cl_iter_props hs_cont hs_conj hs1_nn hs_max hs_min
  obtain ⟨_, _, _, hgauge, hpure, _, _, hosc⟩ := hmain (Nc := N) k a_seq ha_seq
  have htree := (S_cl_step_treeEmbed_plaq_le (boxFull4D_double_eq L_c) hs_cont
    (a₀ := aBlockUV) V).1
  exact ⟨hgauge g_c V, hpure g_c, hosc, htree⟩

/-- **K4:** exact Möbius `log (W V / W 1)` sum, `SPLR4` decomposition, general `(κ, r₀)` Banach
    reblocking contraction, and `gaussianSchurGroupWeight` Banach + wrapping bounds. -/
theorem k4_mobius_log_ratio_reblock_and_gaussian_banach
    (L_c : ℕ) [NeZero L_c] (hLc : 4 ≤ L_c) {β r_c : ℝ} (hβ : 0 < β) (hrc : 0 ≤ r_c)
    {L_wrap : ℕ} (hLw : 3 ≤ L_wrap)
    {V : Link4D (boxFull4D L_c) → Multiplicative ℝ}
    (hV : ∀ ℓ, |(V ℓ).toAdd| ≤ r_c)
    (K_old : Finset (Site4D (boxFull4D (2 * L_c))) → ℝ) :
    let N := boxFull4D L_c
    let W_g := gaussianSchurGroupWeight N aBlockUV β
    (∑ Γ : Finset (Site4D N), mobiusClusterActivity W_g Γ V) =
      Real.log (W_g V / W_g (fun _ ↦ 1)) ∧
    polymerBanachNorm (nonTreeCTRate aBlockUV / 2) (torusSpan4D N)
        (reblockPolymerActivity (boxFull4D_double_eq L_c) 3 K_old) ≤
      Real.exp (-(2 : ℝ) * (nonTreeCTRate aBlockUV / 2)) *
        polymerBanachNorm (nonTreeCTRate aBlockUV / 2)
          (torusSpan4D (boxFull4D (2 * L_c))) K_old ∧
    (∀ Γ : Finset (Site4D N), 3 ≤ Γ.card → mobiusClusterActivity W_g Γ V = 0) ∧
    polymerBanachNorm (nonTreeCTRate aBlockUV / 2) (torusSpan4D N)
        (fun γ ↦ pinnedMobiusActivity W_g L_wrap γ V) ≤
      gaussianSchurBanachConst aBlockUV * β * r_c ^ 2 ∧
    |extractedWrapRemainder W_g L_wrap V| ≤
      2 * gaussianSchurBanachConst aBlockUV * (Fintype.card (Site4D N) : ℝ) * β * r_c ^ 2 *
        Real.exp (-(nonTreeCTRate aBlockUV / 2) * (L_wrap : ℝ)) := by
  intro N W_g
  have _ : 4 ≤ L_c := hLc
  have ha : (0 : ℝ) < aBlockUV := by unfold aBlockUV; norm_num
  have hκ_nn : 0 ≤ nonTreeCTRate aBlockUV / 2 := (half_pos (nonTreeCTRate_pos ha)).le
  have hlog := (mobiusCluster_sum_eq_log_ratio W_g V).2
  have hreb := (reblockPolymerActivity_banach_contract_general
    (boxFull4D_double_eq L_c) hκ_nn 2 K_old).1
  obtain ⟨hcard3, hban, hwrap⟩ :=
    gaussianSchur_pinned_banach_and_wrap_bounds (Nc := N) ha hβ hrc hV
  exact ⟨hlog, hreb, hcard3, hban L_wrap, hwrap (by omega)⟩

/-- **K5:** `stepLargeFieldWeight` `linkHaar4D` Fubini conservation, coarse-cell Mayer
    partition + `wilsonProb4D` bound, and continuous `[0, 1]` `coarseSmallFieldCutoff`. -/
theorem k5_stepLargeField_fubini_mayer_and_cutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (L_c : ℕ) [NeZero L_c] {β : ℝ} (hβ1 : 1 ≤ β) (x₀ : Site4D (boxFull4D L_c)) :
    let Nf := boxFull4D (2 * L_c)
    let Nc := boxFull4D L_c
    let s := L.carrier.wilsonPlaq
    let w_β := wilsonBoltzmann4D s β
    (∫ V : Link4D Nc → G, stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s aBlockUV w_β V
        ∂(linkHaar4D G Nc)) =
      (∫ U in (smallFieldSet4D s Nf)ᶜ, w_β U ∂(linkHaar4D G Nf)) ∧
    ((∫ V : Link4D Nc → G,
        cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s aBlockUV w_β {x₀} V
        ∂(linkHaar4D G Nc)) / wilsonPartition4D G s β Nf ≤
      cPeierlsUV G L * Real.exp (-(cLfUV * β))) ∧
    Continuous (coarseSmallFieldCutoff (Nc := Nc) s 1) ∧
    coarseSmallFieldCutoff (Nc := Nc) s 1 (fun _ ↦ 1) = 1 := by
  intro Nf Nc s w_β
  have hs : Continuous s := L.carrier.continuous_wilsonPlaq
  have hw : Continuous w_β := continuous_wilsonBoltzmann4D G hs β
  have hfub := (integral_stepSmallLarge_eq G (Nf := Nf) (Nc := Nc) hs aBlockUV hw).2
  have hmayer := ((cellPolymerBlockWeight_partition_and_wilsonProb_le G L
    (boxFull4D_double_eq L_c) aBlockUV).2 β {x₀} (Finset.mem_singleton_self x₀)).2 hβ1
  have hcut := coarseCutoff_additive_decomposition (Nc := Nc) hs one_pos 1 0
    (base := fun _ ↦ 0) (W_sf := fun _ ↦ 0) (R_raw := fun _ ↦ 0) (E_lf_fine := fun _ ↦ 0)
    continuous_const continuous_const continuous_const continuous_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have h1_one : coarseSmallFieldCutoff (Nc := Nc) s 1 (fun _ ↦ (1 : G)) = 1 :=
    hcut.2.2.1 (fun _ ↦ 1) fun p ↦ by
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, sub_self]; exact zero_le_one
  exact ⟨hfub, hmayer, hcut.1, h1_one⟩

/-- **K6:** exact `dressedSwapDefect4D` bridge on `InSchurDressedUVTube` and uniform
    `theoryDefect` ceiling across `SchurUVTargetBall`. -/
theorem k6_schurDressedTube_defect_bridge_and_ball_ceiling
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] (T : SchurDressedUVTheory G M₀)
    (htube : InSchurDressedUVTube G L β_target T) :
    (∃ (R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ)
      (R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ),
      Continuous R_tot_h ∧ Continuous R_tot_f ∧
      (∀ U, |R_tot_h U| ≤ 1 / 1280) ∧
      (∀ V, |R_tot_f V| ≤ 1 / 640) ∧
      GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
        dressedSwapDefect4D G T.s_plaq 0 T.c_rect M₀
          (fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
            pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U)
          (fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
            pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V)) ∧
    (∃ M_ceil : ℝ, ∀ S ∈ SchurUVTargetBall G L β_target M₀,
      GradedBridgeReduction4D.theoryDefect G S M₀ ≤ M_ceil) := by
  obtain ⟨hbr, hceil⟩ := schurDressedTube_defect_eq_and_ball_le G L hβt M₀
  exact ⟨hbr T htube, hceil⟩

/-- **K7:** two-sided `SchurUVTargetBall` verification: bare Wilson at `β_target` belongs to
    `SchurUVTargetBall G L β_target M₀`, while every coupling above a finite hot threshold is
    excluded (so unbounded bare-Wilson membership is impossible). -/
theorem k7_two_sided_schurUVTargetBall_wilson_guard
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_target ∈
      SchurUVTargetBall G L β_target M₀ ∧
    (∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉
        SchurUVTargetBall G L β_target M₀) ∧
    ¬ (∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
        GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
          SchurUVTargetBall G L β_target M₀) :=
  ⟨bareWilson_mem_schurUVTargetBall G L M₀ hβt le_rfl,
    exists_hot_wilsonTheory_notMem_schurUVTargetBall G L hβt M₀,
    (not_unbounded_wilsonTheory_mem_schurUVTargetBall G L hβt M₀).1⟩

end Aperanton.BlockedWeightSchurExtraction4DProbe
