/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# Probe for `Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`

Exercises `PTVS1`–`PTVS4` (`K1`–`K4`) and compiles concrete countermodels (`K5a`–`K5d`) for all
four forged controls (`Forged1`–`Forged4`), with zero `: True` theorems and zero `let`/`have` in
any `Prop` signature.

## What this file does not prove

- `(UNB)` is not proved. `hoffB` is not proved. `hseq`, `hmgf`, and cold boxes are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.Psychrotes
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

noncomputable section

/-- `K1`: Exercises `PTVS1a` (`centeredSublistMix_abs_prod_eq` &
    `centeredSublistMix_abs_sum_le_two_mul_pow`), `PTVS1c`
    (`polyPerturbRenormTower4D_laws_and_subExp`), and `PTVS1d`
    (`polyClampedRenormTower4D_isPoly_unconditional`). -/
theorem k1_polyPerturb_and_clamped_subExp_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf c : ℝ} (hℓ : 0 < ℓ_conf) (hc : 0 < c)
    (M₁ : ℕ) [NeZero M₁] (β_cross z_tr : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (p_uv d_poly : FullChannelIdx4D → ℕ) (base : CurvatureRenormTower4D)
    (α : FullChannelIdx4D) :
    ((2 : ℝ) ^ [0, 1].length +
        ((centeredSublistMix (fun _ : ℕ ↦ (1 : ℝ)) [0, 1]).map
          fun q ↦ |q.1| * (2 : ℝ) ^ q.2.length).sum +
        |centeredEmptyConst (fun _ : ℕ ↦ (1 : ℝ)) [0, 1]| = 9) ∧
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (polyPerturbRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule G L β_cross δβ) z_tr 1 1 1 1
            (fun _ _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ 1)
            (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    IsPolyRenormTower4D (L.carrier.wilsonPlaq 1) (L.repDim : ℝ) (d_F : ℝ) ℓ_conf M₁
      (polyClampedRenormTower4D (L.carrier.wilsonPlaq 1) L.repDim d_F ℓ_conf M₁ d_poly base) := by
  have hs1 : 0 ≤ L.carrier.wilsonPlaq 1 := (Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier).le
  refine ⟨?_, ?_, (polyClampedRenormTower4D_isPoly_unconditional hs1 hℓ
    L.repDim d_F M₁ d_poly base).1⟩
  · rw [centeredSublistMix_abs_prod_eq]
    norm_num
  · exact (polyPerturbRenormTower4D_laws_and_subExp L F_faith hℓ M₁ β_cross δβ K p_uv
      z_tr 1 1 1 1 (fun _ _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)).2.2.1 α hc

/-- `K2`: Exercises `PTVS2a` (`ballCondGibbsMeasure`, `ballCondExpect_eq_integral_gibbs`,
    `ballCondExpect_linkVar_schwingerDyson_eq_zero`) and `PTVS2b`
    (`deepInterior_staple_in_ball_and_vacuumSD_eq`). -/
theorem k2_ballCondGibbs_and_deepInterior_sd_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r)
    (z : Site4D (cube4 M)) {e₀ : Link4D (cube4 M)} (he₀ : ballLinkPred M (r - 1) z e₀)
    (g : G) (W : Link4D (cube4 M) → G) :
    IsProbabilityMeasure (ballCondGibbsMeasure G s β M r z 1) ∧
    (∀ p ∈ linkStaplePlaquettes (cube4 M) e₀, p ∈ strictlyInsidePlaqs M r z) ∧
    (∀ u_in : Subtype (ballLinkPred M r z) → G,
      linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in W) =
        linkMulDeltaAction s β e₀ g (patchBallLinks M r z u_in 1)) ∧
    ballCondExpect G s β M r z
      (localFiniteStepSDOp s β (fun (_ : Unit) _ ↦ e₀) (fun _ ↦ g)
        (fun _ x ↦ plaqCubeCellField s x) z) 1 = 0 ∧
    ymExpect4D G s β (cube4 M)
      (localFiniteStepSDOp s β (fun (_ : Unit) _ ↦ e₀) (fun _ ↦ g)
        (fun _ x ↦ plaqCubeCellField s x) z) = 0 := by
  have hd := deepInterior_staple_in_ball_and_vacuumSD_eq hs β hr1 z
  have hsd := hd.2.2 (fun (_ : Unit) _ ↦ e₀) (fun _ ↦ g)
    (fun _ x ↦ plaqCubeCellField s x) z (fun _ ↦ he₀)
    (fun _ ↦ continuous_plaqCubeCellField hs z)
  exact ⟨(ballCondExpect_eq_integral_gibbs G hs β M r z 1).1,
    hd.1 he₀, fun u_in ↦ hd.2.1 he₀ g u_in W, hsd.1, hsd.2⟩

/-- `K3`: Exercises `PTVS3a` (`annulusCondCentred_eq_collarDiff_add_coldVacuum`), `PTVS3b`
    (`ballCondExpect_sub_coldVacuum_le_sum_collarCov` & `idcRawField_local_at_switchLevel`), and
    `PTVS3f` (`spanningCutSet_clayComplete4D_of_simplyConnected_polyTowerReduced`). -/
theorem k3_collarSplit_duhamel_and_crown_probe
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_pt : Layer3BIdentityCoverPolyTowerReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_polyTowerReduced L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B_pt

/-- `K4`: Exercises `PTVS4` (`su2_and_su3_polyPerturb_and_collarVacuum_concrete`), `PTVS3b-1`
    (`ballCondExpect_sub_coldVacuum_le_sum_collarCov`), and `PTVS3b-2`
    (`idcRawField_local_at_switchLevel`) on `SUNGroup 2` and `SU3Group`. -/
theorem k4_su2_and_su3_concrete_probe
    (g₂ : SUNGroup 2) (g₃ : SU3Group) (α : FullChannelIdx4D)
    (W₃ : Link4D (cube4 4) → SU3Group) :
    (∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm
        (idcRawField (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
          (sunFaithfulGaugeCarrier 2 (by decide)) 1 4 8 (fun _ ↦ 0) id
          (polyPerturbRenormTower4D
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier
            (sunFaithfulGaugeCarrier 2 (by decide)).rep
            (twoLoopTorusSide 4 id)
            (twoLoopBetaSchedule (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) 8 (fun _ ↦ 0))
            1 0 0 0 0 (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ _ ↦ 0)
            (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) (fun _ ↦ 4) α m) ≤
        Real.exp (1 / twoLoopSpacing 1 4 m)) ∧
    annulusCollarDiff SU3Group su3GaugeCarrier.wilsonPlaq
      8 4 2 (plaqCubeCellField su3GaugeCarrier.wilsonPlaq) 0 1 = 0 ∧
    ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq 8 4 2 0
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) W₃ -
      ballCondExpect SU3Group su3GaugeCarrier.wilsonPlaq 8 4 2 0
        (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) 1 =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs 4 2 0,
        duhamelSinglePlaqCollarCov SU3Group su3GaugeCarrier.wilsonPlaq 8 4 2 0
          (plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0) 1 W₃ p t := by
  have hc := su2_and_su3_polyPerturb_and_collarVacuum_concrete
    (M := 4) (r := 2) (R := 2) one_pos one_pos 4 8 (fun _ ↦ 0) id (fun _ ↦ 4) α g₂ g₃
  have hloc : ∀ U V : Link4D (cube4 4) → SU3Group,
      (∀ e : Link4D (cube4 4), ballLinkPred 4 2 0 e → U e = V e) →
      plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 U =
        plaqCubeCellField su3GaugeCarrier.wilsonPlaq 0 V :=
    fun U V hUV ↦ plaqCubeCellField_local su3GaugeCarrier.wilsonPlaq 0 U V fun e he ↦
      hUV e ((siteNear4D_imp_torusInfDist_le he).trans (by decide : 1 ≤ 2))
  exact ⟨hc.1, hc.2.2.2.1,
    (ballCondExpect_sub_coldVacuum_le_sum_collarCov SU3Group
      su3GaugeCarrier.continuous_wilsonPlaq 8 4 2 0
      (continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq 0) hloc W₃).1⟩

/-- Unit step site `(1, 0, 0, 0)` on `cube4 M`. -/
def step0Site (M : ℕ) [NeZero M] : Site4D (cube4 M) :=
  Pi.single 0 1

/-- Helper observable on `cube4 8` reading exterior link `(step0Site 8, 0)` in `SUNGroup 2`. -/
def extLinkMatrixDistSq (U : Link4D (cube4 8) → SUNGroup 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    Complex.normSq
      (((sunFaithfulGaugeCarrier 2 (by decide)).rep.ρ (U (step0Site 8, 0)) i j) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)

/-- Helper site field on `cube4 2` vanishing at `0` and equal to `1` elsewhere. -/
def nonOriginUnitField : Site4D (cube4 2) → (Link4D (cube4 2) → SUNGroup 2) → ℝ :=
  fun x _ ↦ if x = 0 then 0 else 1

private lemma torusInfDist_step0Site_eight :
    torusInfDist 8 0 (step0Site 8) = 1 := by
  apply le_antisymm
  · unfold torusInfDist
    refine Finset.sup_le fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ
      have hs : step0Site 8 0 = (1 : ZMod 8) := Pi.single_eq_same 0 1
      change torusCoordDist 8 0 (step0Site 8 0) ≤ 1
      rw [hs]
      decide
    · have hs : step0Site 8 μ = (0 : ZMod 8) := Pi.single_eq_of_ne hμ 1
      change torusCoordDist 8 0 (step0Site 8 μ) ≤ 1
      rw [hs, torusCoordDist_self]
      exact Nat.zero_le 1
  · unfold torusInfDist
    have h0 := Finset.le_sup
      (f := fun μ : Fin 4 ↦ torusCoordDist 8 0 (step0Site 8 μ)) (Finset.mem_univ 0)
    have hs : step0Site 8 0 = (1 : ZMod 8) := Pi.single_eq_same 0 1
    change torusCoordDist 8 0 (step0Site 8 0) ≤ _ at h0
    rw [hs] at h0
    have hc1 : torusCoordDist 8 0 (1 : ZMod 8) = 1 := by decide
    exact hc1.symm.le.trans h0

/-- `K5a`: Compiled countermodel for `Forged1` (exterior link `(step0Site 8, 0)` lies in
    `ballLinkPred 8 (0 + 1) 0` but outside `ballLinkPred 8 0 0`, so at `β = 0` and `W = 1` the
    `ballCondExpect` single-link SD expression is strictly positive for non-identity `g`). -/
theorem k5a_forged1_countermodel :
    ballLinkPred 8 (0 + 1) 0 ((step0Site 8, 0) : Link4D (cube4 8)) ∧
    Continuous extLinkMatrixDistSq ∧
    ∃ g : SUNGroup 2,
      ballCondExpect (SUNGroup 2)
        (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 8 0 0
        (fun U ↦ extLinkMatrixDistSq (linkMul (step0Site 8, 0) g U) *
            (Real.exp (linkMulDeltaAction (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
              0 (step0Site 8, 0) g U) - 1) +
          (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g U) - extLinkMatrixDistSq U))
        1 ≠ 0 := by
  have he1 : ballLinkPred 8 (0 + 1) 0 ((step0Site 8, 0) : Link4D (cube4 8)) := by
    change torusInfDist 8 0 (step0Site 8) ≤ 1
    rw [torusInfDist_step0Site_eight]
  have hnot0 : ¬ ballLinkPred 8 0 0 ((step0Site 8, 0) : Link4D (cube4 8)) := by
    change ¬ torusInfDist 8 0 (step0Site 8) ≤ 0
    rw [torusInfDist_step0Site_eight]
    omega
  let F_sc := sunFaithfulGaugeCarrier 2 (by decide)
  have hcont : Continuous extLinkMatrixDistSq := by
    unfold extLinkMatrixDistSq
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact Complex.continuous_normSq.comp
      (((F_sc.rep.ρ_cont i j).comp (continuous_apply ((step0Site 8, 0) : Link4D (cube4 8)))).sub
        continuous_const)
  have hex_g : ∃ g : SUNGroup 2, g ≠ 1 := by
    by_contra hno
    exact F_sc.not_mul_comm fun g h ↦ by
      have hg : g = 1 := by
        by_contra hg1
        exact hno ⟨g, hg1⟩
      have hh : h = 1 := by
        by_contra hh1
        exact hno ⟨h, hh1⟩
      rw [hg, hh]
  obtain ⟨g, hg_ne⟩ := hex_g
  refine ⟨he1, hcont, g, ?_⟩
  set c_g := ∑ i : Fin 2, ∑ j : Fin 2,
    Complex.normSq (F_sc.rep.ρ g i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hpos_g : 0 < c_g := by
    refine lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) ?_
    intro hzero
    have hmat_eq : F_sc.rep.ρ g = F_sc.rep.ρ 1 := by
      rw [F_sc.rep.ρ_one]
      ext i j
      have hi : ∑ j' : Fin 2,
          Complex.normSq (F_sc.rep.ρ g i j' - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j') = 0 :=
        le_antisymm
          ((Finset.single_le_sum
            (f := fun i' : Fin 2 ↦ ∑ j' : Fin 2,
              Complex.normSq (F_sc.rep.ρ g i' j' - (1 : Matrix (Fin 2) (Fin 2) ℂ) i' j'))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
            (Finset.mem_univ i)).trans hzero.symm.le)
          (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      have hj : Complex.normSq (F_sc.rep.ρ g i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = 0 :=
        le_antisymm
          ((Finset.single_le_sum
            (f := fun j' : Fin 2 ↦
              Complex.normSq (F_sc.rep.ρ g i j' - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j'))
            (fun _ _ ↦ Complex.normSq_nonneg _)
            (Finset.mem_univ j)).trans hi.le)
          (Complex.normSq_nonneg _)
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hj)
    exact hg_ne (F_sc.faithful hmat_eq)
  have hpt : ∀ u_in : Subtype (ballLinkPred 8 0 0) → SUNGroup 2,
      (let U := patchBallLinks 8 0 0 u_in 1
       extLinkMatrixDistSq (linkMul (step0Site 8, 0) g U) *
         (Real.exp (linkMulDeltaAction F_sc.wilsonPlaq 0 (step0Site 8, 0) g U) - 1) +
       (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g U) - extLinkMatrixDistSq U)) = c_g := by
    intro u_in
    dsimp only
    have hda : linkMulDeltaAction F_sc.wilsonPlaq 0 (step0Site 8, 0) g
        (patchBallLinks 8 0 0 u_in 1) = 0 := by
      unfold linkMulDeltaAction; simp
    have hu1 : patchBallLinks 8 0 0 u_in (1 : Link4D (cube4 8) → SUNGroup 2)
        (step0Site 8, 0) = 1 := by
      unfold patchBallLinks
      simp only [hnot0, ↓reduceDIte, Pi.one_apply]
    have hmul_g : linkMul ((step0Site 8, 0) : Link4D (cube4 8)) g
        (patchBallLinks 8 0 0 u_in 1) (step0Site 8, 0) = g := by
      simp only [linkMul, ↓reduceIte, hu1, mul_one]
    have hext0 : extLinkMatrixDistSq (patchBallLinks 8 0 0 u_in 1) = 0 := by
      unfold extLinkMatrixDistSq
      rw [hu1, F_sc.rep.ρ_one]
      simp
    have hextg : extLinkMatrixDistSq
        (linkMul (step0Site 8, 0) g (patchBallLinks 8 0 0 u_in 1)) = c_g := by
      unfold extLinkMatrixDistSq
      rw [hmul_g]
    rw [hda, Real.exp_zero, sub_self, mul_zero, zero_add, hextg, hext0, sub_zero]
  have hZ_pos := ballCondPartition_pos (SUNGroup 2) F_sc.continuous_wilsonPlaq 0 8 0 0 1
  unfold ballCondExpect
  have hnum : (∫ u_in, wilsonBoltzmann4D F_sc.wilsonPlaq 0 (patchBallLinks 8 0 0 u_in 1) *
      (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g (patchBallLinks 8 0 0 u_in 1)) *
        (Real.exp (linkMulDeltaAction F_sc.wilsonPlaq 0 (step0Site 8, 0) g
          (patchBallLinks 8 0 0 u_in 1)) - 1) +
      (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g (patchBallLinks 8 0 0 u_in 1)) -
        extLinkMatrixDistSq (patchBallLinks 8 0 0 u_in 1)))
      ∂(ballLinkHaar (SUNGroup 2) 8 0 0)) =
      c_g * ballCondPartition (SUNGroup 2) F_sc.wilsonPlaq 0 8 0 0 1 := by
    have hcongr : (fun u_in ↦ wilsonBoltzmann4D F_sc.wilsonPlaq 0 (patchBallLinks 8 0 0 u_in 1) *
        (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g (patchBallLinks 8 0 0 u_in 1)) *
          (Real.exp (linkMulDeltaAction F_sc.wilsonPlaq 0 (step0Site 8, 0) g
            (patchBallLinks 8 0 0 u_in 1)) - 1) +
        (extLinkMatrixDistSq (linkMul (step0Site 8, 0) g (patchBallLinks 8 0 0 u_in 1)) -
          extLinkMatrixDistSq (patchBallLinks 8 0 0 u_in 1)))) =
        fun u_in ↦ c_g * wilsonBoltzmann4D F_sc.wilsonPlaq 0 (patchBallLinks 8 0 0 u_in 1) := by
      funext u_in
      rw [hpt u_in, mul_comm]
    rw [hcongr, integral_const_mul]
    rfl
  rw [hnum, mul_div_cancel_right₀ c_g hZ_pos.ne']
  exact hpos_g.ne'

private lemma fourth_staple_mem {M : ℕ} [NeZero M] (x : Site4D (cube4 M)) :
    ((x, ⟨(0, 1), by decide⟩) : Plaquette4D (cube4 M)) ∈
      linkStaplePlaquettes (cube4 M) (x, 1) := by
  unfold linkStaplePlaquettes
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr rfl))⟩

/-- `K5b`: Compiled countermodel for `Forged2` (for every `4 ≤ M`, boundary link `(step0Site M, 1)`
    lies in `ballLinkPred M 1 0` at `r = 1`, yet its forward staple plaquette
    `(step0Site M, (0, 1))` reaches `shiftSite4D (step0Site M) 0` outside
    `strictlyInsidePlaqs M 1 0`). -/
theorem k5b_forged2_countermodel {M : ℕ} [NeZero M] (hM : 4 ≤ M) :
    ballLinkPred M 1 0 ((step0Site M, 1) : Link4D (cube4 M)) ∧
    ((step0Site M, ⟨(0, 1), by decide⟩) : Plaquette4D (cube4 M)) ∈
      linkStaplePlaquettes (cube4 M) ((step0Site M, 1) : Link4D (cube4 M)) ∧
    ((step0Site M, ⟨(0, 1), by decide⟩) : Plaquette4D (cube4 M)) ∉
      strictlyInsidePlaqs M 1 0 := by
  refine ⟨?_, fourth_staple_mem (step0Site M), ?_⟩
  · change torusInfDist M 0 (step0Site M) ≤ 1
    unfold torusInfDist
    refine Finset.sup_le fun μ _ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ
      have hs1 : step0Site M 0 = (1 : ZMod M) := Pi.single_eq_same 0 1
      have hs : step0Site M 0 = ((1 : ℕ) : ZMod M) := by rw [hs1, Nat.cast_one]
      change torusCoordDist M 0 (step0Site M 0) ≤ 1
      rw [hs]
      unfold torusCoordDist
      refine (min_le_right _ _).trans ?_
      have hsub : ((1 : ℕ) : ZMod M) - 0 = ((1 : ℕ) : ZMod M) := sub_zero _
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    · have hs : step0Site M μ = (0 : ZMod M) := Pi.single_eq_of_ne hμ 1
      change torusCoordDist M 0 (step0Site M μ) ≤ 1
      rw [hs, torusCoordDist_self]
      exact Nat.zero_le 1
  · rw [strictlyInsidePlaqs, Finset.mem_filter]
    intro h
    have hp := h.2
    unfold plaqStrictlyInsideBall at hp
    rw [decide_eq_true_eq] at hp
    have hle1 : torusInfDist M 0 (shiftSite4D (step0Site M) 0) ≤ 1 := hp.2.1
    have h0_le : torusCoordDist M 0 (shiftSite4D (step0Site M) 0 0) ≤
        torusInfDist M 0 (shiftSite4D (step0Site M) 0) :=
      Finset.le_sup (f := fun μ : Fin 4 ↦
        torusCoordDist M 0 (shiftSite4D (step0Site M) 0 μ)) (Finset.mem_univ 0)
    have hsh : shiftSite4D (step0Site M) 0 0 = ((2 : ℕ) : ZMod M) := by
      have hs : step0Site M 0 = (1 : ZMod M) := Pi.single_eq_same 0 1
      change Function.update (step0Site M) 0 (step0Site M 0 + 1) 0 = ((2 : ℕ) : ZMod M)
      rw [Function.update_self, hs]
      change (1 : ZMod M) + (1 : ZMod M) = ((2 : ℕ) : ZMod M)
      rw [← Nat.cast_one, ← Nat.cast_add]
    change torusCoordDist M 0 (shiftSite4D (step0Site M) 0 0) ≤ _ at h0_le
    rw [hsh] at h0_le
    have hc_le1 : torusCoordDist M 0 ((2 : ℕ) : ZMod M) ≤ 1 := h0_le.trans hle1
    unfold torusCoordDist at hc_le1
    have hv2 : (((2 : ℕ) : ZMod M) - 0).val = 2 := by
      rw [sub_zero, ZMod.val_natCast_of_lt (by omega)]
    have hv3 : (((3 : ℕ) : ZMod M)).val = 3 := ZMod.val_natCast_of_lt (by omega)
    set u : ZMod M := 0 - ((2 : ℕ) : ZMod M)
    have hu_le1 : u.val ≤ 1 := by
      have hm : min u.val 2 ≤ 1 := by rwa [hv2] at hc_le1
      omega
    have hu_add : u + ((2 : ℕ) : ZMod M) = 0 := sub_add_cancel 0 _
    interval_cases hval : u.val
    · have hu0 : u = 0 := by
        rw [← ZMod.natCast_zmod_val u, hval, Nat.cast_zero]
      rw [hu0, zero_add] at hu_add
      have h20 : (((2 : ℕ) : ZMod M)).val = (0 : ZMod M).val := congrArg ZMod.val hu_add
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h20
      omega
    · have hu1 : u = ((1 : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_zmod_val u, hval]
      rw [hu1] at hu_add
      have h3 : ((3 : ℕ) : ZMod M) = 0 := by
        have h12 : ((1 : ℕ) : ZMod M) + ((2 : ℕ) : ZMod M) = ((3 : ℕ) : ZMod M) := by norm_num
        rwa [h12] at hu_add
      have h30 : (((3 : ℕ) : ZMod M)).val = (0 : ZMod M).val := congrArg ZMod.val h3
      rw [hv3, ZMod.val_zero] at h30
      omega

/-- `K5c`: Compiled countermodel for `Forged3` (at `W = 1`, `annulusCollarDiff = 0` while the
    cold-vacuum shift `annulusCondCentred ... 1 = 1 > 0`, refuting the bound when `hvac` is
    dropped). -/
theorem k5c_forged3_countermodel :
    annulusCollarDiff (SUNGroup 2)
      (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 2 1
      nonOriginUnitField (step0Site 2) 1 = 0 ∧
    annulusCondCentred (SUNGroup 2)
      (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 2 1
      nonOriginUnitField (step0Site 2) 1 = 1 := by
  refine ⟨(annulusCondCentred_eq_collarDiff_add_coldVacuum (SUNGroup 2) _ 0 _ _).2.1, ?_⟩
  have hne : step0Site 2 ≠ 0 := by
    intro h
    have h0 : step0Site 2 0 = (0 : Site4D (cube4 2)) 0 := congrFun h 0
    have hs : step0Site 2 0 = (1 : ZMod 2) := Pi.single_eq_same 0 1
    rw [hs, Pi.zero_apply] at h0
    have h0' : (1 : ZMod 2) = 0 := h0
    exact Nat.one_ne_zero (congrArg ZMod.val h0')
  have hz1 : nonOriginUnitField (step0Site 2) = fun _ ↦ 1 := by
    funext _
    unfold nonOriginUnitField
    simp only [hne, ↓reduceIte]
  have hz0 : nonOriginUnitField (0 : Site4D (cube4 2)) = fun _ ↦ 0 := by
    funext _
    unfold nonOriginUnitField
    simp only [↓reduceIte]
  have hbce : ballCondExpect (SUNGroup 2)
      (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 2 (1 + 0) (step0Site 2)
      (nonOriginUnitField (step0Site 2)) 1 = 1 := by
    rw [hz1]
    unfold ballCondExpect
    simp only [mul_one]
    exact div_self (ballCondPartition_pos (SUNGroup 2)
      (sunFaithfulGaugeCarrier 2 (by decide)).continuous_wilsonPlaq 0 2 (1 + 0)
      (step0Site 2) 1).ne'
  have hfm : fieldMean (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 (cube4 2)
      nonOriginUnitField = 0 := by
    unfold fieldMean
    rw [hz0]
    unfold ymExpect4D
    simp
  unfold annulusCondCentred
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, hbce, hfm]
  norm_num

/-- `K5d`: Compiled countermodel for `Forged4` (`mu ≡ 3`, `B = 1`, `l = [0, 1]` violates
    `|mu x| ≤ B` and gives `B ^ 2 + ∑ |c| * B ^ |q| = 7 > 4 = (2 * B) ^ 2`). -/
theorem k5d_forged4_countermodel :
    (1 : ℝ) ^ [0, 1].length +
      ((centeredSublistMix (fun _ : ℕ ↦ (3 : ℝ)) [0, 1]).map
        fun q ↦ |q.1| * (1 : ℝ) ^ q.2.length).sum = 7 ∧
    (2 * (1 : ℝ)) ^ [0, 1].length < 7 := by
  refine ⟨?_, by norm_num⟩
  simp only [centeredSublistMix, centeredEmptyConst, List.length_cons, List.length_nil,
    List.map_nil, List.append_nil, List.nil_append, List.map_cons, List.sum_cons, List.sum_nil]
  norm_num

end

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DProbe
