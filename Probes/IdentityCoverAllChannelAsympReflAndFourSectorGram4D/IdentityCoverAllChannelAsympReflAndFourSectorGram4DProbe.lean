/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Positive Probe for `Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D`

Exercises `IC-R1a`–`IC-R1d`, `IC-R2`, `IC-R3`, and `IC-R4` on concrete `SU(2)`, QCD `SU(3)`
(`SU3Group`), and `SU(1)` (`SUNGroup 1`) configurations (`0` trivial-conclusion theorems).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The 4D Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

private def probePlaqLoop : ClosedLoopPoly4D :=
  [(0, [(0, true), (1, true), (0, false), (1, false)], false)]

/-- **Probe `P1` (`IC-R1a` + `IC-R1b`):** Concrete closed-loop `cellRefl0` reflection on `SU3Group`,
    6-link lollipop closed-loop electric-magnetic reflection identity on `su3FundRep`, and concrete
    `SU2Group` `cube4 4` non-zero covariant time-derivative remainder witness (`= -8 ≠ 0`). -/
theorem probe_p1_loop_and_electricMagnetic_reflection :
    (reflClosedLoopPoly0 (reflClosedLoopPoly0 probePlaqLoop) = probePlaqLoop) ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU3Group),
      closedLoopMonomial su3FundRep probePlaqLoop (cellRefl0 x) (reflLinkConfig0 U) =
        closedLoopMonomial su3FundRep (reflClosedLoopPoly0 probePlaqLoop) (shiftSite4D x 0) U) ∧
    netLoopDisp4D (lollipopSteps 2 3) = 0 ∧
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU3Group),
      tagThetaSign4D (.curvQuad 0 1 2 3) *
          latticeCurvQuadRaw su3FundRep 0 1 2 3 (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw su3FundRep 0 1 2 3 x U + curvQuadCovDerivRem su3FundRep 1 2 3 x U ∧
      |curvQuadCovDerivRem su3FundRep 1 2 3 x U| ≤ 24) ∧
    (∃ U_em : Link4D (cube4 4) → SU2Group,
      latticeCurvQuadRaw su2FundRep 0 1 2 3 (0 : Site4D (cube4 4)) U_em = 0 ∧
      curvQuadCovDerivRem su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em = -8 ∧
      curvQuadCovDerivRem su2FundRep 1 2 3 (0 : Site4D (cube4 4)) U_em ≠ 0) := by
  have hloop := closedLoopMonomial_cellRefl0 (N := cube4 4) su3FundRep probePlaqLoop
  have hem := latticeCurvQuadRaw_electricMagnetic_cellRefl0 (N := cube4 4) su3FundRep
    (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
  obtain ⟨U_em, h1, _h2, h3, hne⟩ := su2_curvQuadCovDerivRem_nonzero_witness
  refine ⟨(hloop 0 (fun _ ↦ 1)).2.1, fun x U ↦ (hloop x U).1, hem.1, fun x U ↦ ⟨?_, ?_⟩,
    ⟨U_em, h1, h3, hne⟩⟩
  · exact ((hem.2.2.1 x U).1).trans ((hem.2.2.1 x U).2)
  · have hb := (hem.2.2.2.2.2.1 x U).2
    norm_num at hb
    exact hb

private def su3BareEM : Site4D (cube4 8) → (Link4D (cube4 8) → SU3Group) → ℝ :=
  latticeCurvQuadRaw su3FundRep 0 1 2 3 (N := cube4 8)

/-- **Probe `P2` (`IC-R1c`):** Instantiates positive-half bare reflection positivity directly on
    un-symmetrized electric-magnetic `latticeCurvQuadRaw su3FundRep 0 1 2 3` on `SU3Group`
    (`cube4 8`, `n_half = 4`, `r_loc = 1`, `0` reflection-symmetry hypotheses). -/
theorem probe_p2_su3_bare_electricMagnetic_positiveHalf_rp
    (β : ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (1 / 2 : ℝ) ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → (2 : ℝ) ≤ v 0) :
    (∀ x U, cellRefl0SymPartner (-1) su3BareEM x U =
      siteShiftAvg 0 su3BareEM x U + siteShiftReflRem (-1) 0 su3BareEM x U) ∧
    0 ≤ (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 8)
            (fun U ↦ su3BareEM σ (reflLinkConfig0 U) * su3BareEM τ U) *
            ((cellCoeff (cube4 8) (1 / 2) f σ).re * (cellCoeff (cube4 8) (1 / 2) f τ).re)) +
        (∑ σ : Site4D (cube4 8), ∑ τ : Site4D (cube4 8),
          ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 8)
            (fun U ↦ su3BareEM σ (reflLinkConfig0 U) * su3BareEM τ U) *
            ((cellCoeff (cube4 8) (1 / 2) f σ).im * (cellCoeff (cube4 8) (1 / 2) f τ).im)) := by
  let φ_em := su3BareEM
  have hrp := bare_positiveHalf_reflection_positivity_and_lip_shift_bound (G := SU3Group)
  have hcont : ∀ x : Site4D (cube4 8), Continuous (φ_em x) := fun x ↦ by
    have hop : ∀ a b : Fin 4, Continuous (fun U : Link4D (cube4 8) → SU3Group ↦
        orientedPlaqHolonomy4D U x a b) := fun a b ↦ by
      unfold orientedPlaqHolonomy4D
      exact (((continuous_apply (x, a)).mul (continuous_apply (shiftSite4D x a, b))).mul
        (continuous_apply (shiftSite4D x b, a)).inv).mul (continuous_apply (x, b)).inv
    have hmat : ∀ a b : Fin 4, Continuous (fun U : Link4D (cube4 8) → SU3Group ↦
        su3FundRep.ρ (orientedPlaqHolonomy4D U x a b)) := fun a b ↦
      continuous_pi fun r ↦ continuous_pi fun c ↦ (su3FundRep.ρ_cont r c).comp (hop a b)
    have hprod := ((hmat 0 1).sub (hmat 1 0)).mul ((hmat 2 3).sub (hmat 3 2))
    dsimp only [φ_em]
    unfold su3BareEM latticeCurvQuadRaw
    exact (Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun r _ ↦
        (continuous_apply r).comp ((continuous_apply r).comp hprod))).neg
  have hloc : ∀ (x : Site4D (cube4 8)) (U V : Link4D (cube4 8) → SU3Group),
      (∀ e : Link4D (cube4 8), SiteNear4D (cube4 8) 1 x e.1 → U e = V e) →
      φ_em x U = φ_em x V := by
    intro x U V hUV
    have hnear0 : SiteNear4D (cube4 8) 1 x x :=
      ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩
    have hnear_sh : ∀ μ : Fin 4, SiteNear4D (cube4 8) 1 x (shiftSite4D x μ) := fun μ ↦
      ⟨Pi.single μ 1,
        fun ν ↦ by
          by_cases h : ν = μ
          · subst h; simp
          · simp [h],
        fun ν ↦ by
          rw [shiftSite4D_eq_add_single]
          by_cases h : ν = μ
          · subst h; simp
          · simp [h]⟩
    have hop : ∀ a b : Fin 4,
        orientedPlaqHolonomy4D U x a b = orientedPlaqHolonomy4D V x a b := fun a b ↦ by
      unfold orientedPlaqHolonomy4D
      rw [hUV (x, a) hnear0, hUV (shiftSite4D x a, b) (hnear_sh a),
        hUV (shiftSite4D x b, a) (hnear_sh b), hUV (x, b) hnear0]
    dsimp only [φ_em]
    unfold su3BareEM latticeCurvQuadRaw
    rw [hop 0 1, hop 1 0, hop 2 3, hop 3 2]
  exact ⟨fun x U ↦ hrp.1 (-1) 0 φ_em x U,
    hrp.2.1 8 4 rfl (Nat.succ_pos 3) su3GaugeCarrier.continuous_wilsonPlaq
      su3GaugeCarrier.wilsonPlaq_conj su3GaugeCarrier.wilsonPlaq_inv
      β (1 / 2) (by norm_num) φ_em 1 hcont hloc (1 / 2) 2 (by norm_num) (by norm_num)
      f hf_bdd hf_pos (by norm_num) (by norm_num)⟩

/-- **Probe `P3` (`IC-R3`):** Concrete QCD `SU3Group` (`β = 6`, `cube4 4`) and `SUNGroup 2`
    (`β = 0`, `cube4 2`) `4 × 4` strict Gram diagonal dominance, C-even charge-conjugation
    invariance, `= 16` quadrupole witness, and `SUNGroup 1` vanishing refusal. -/
theorem probe_p3_su3_and_su2_fourSector_gram_and_su1_zero :
    (∀ U : Link4D (cube4 4) → SU3Group,
      sunCurvQuadQuadrupoleObs 3 4 (fun e ↦ sunChargeConj (U e)) =
        sunCurvQuadQuadrupoleObs 3 4 U) ∧
    (∃ U₃ : Link4D (cube4 4) → SU3Group,
      sunPrimaryFourObs 3 (Nat.le_succ 2) 4 6 3 U₃ = 16) ∧
    (∀ i : Fin 4,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq 6 (cube4 4)
          (fun U ↦ sunPrimaryFourObs 3 (Nat.le_succ 2) 4 6 i U *
            sunPrimaryFourObs 3 (Nat.le_succ 2) 4 6 j U)| <
        ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq 6 (cube4 4)
          (fun U ↦ (sunPrimaryFourObs 3 (Nat.le_succ 2) 4 6 i U) ^ 2)) ∧
    (∀ i : Fin 4,
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 le_rfl).wilsonPlaq 0 (cube4 2)
          (fun U ↦ sunPrimaryFourObs 2 le_rfl 2 0 i U *
            sunPrimaryFourObs 2 le_rfl 2 0 j U)| <
        ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 le_rfl).wilsonPlaq 0 (cube4 2)
          (fun U ↦ (sunPrimaryFourObs 2 le_rfl 2 0 i U) ^ 2)) ∧
    (∀ U : Link4D (cube4 4) → SUNGroup 1, sunCurvQuadQuadrupoleObs 1 4 U = 0) := by
  have hg3 := sun_allCoupling_fourSector_strict_gram_dominance 3 (Nat.le_succ 2) 4 (by decide) 6
  have hg2 := sun_allCoupling_fourSector_strict_gram_dominance 2 le_rfl 2 le_rfl 0
  refine ⟨hg3.1, hg3.2.1, hg3.2.2.2.2.2, hg2.2.2.2.2.2, fun U ↦ ?_⟩
  have hflat : U = fun _ ↦ 1 := funext fun e ↦ sun1_eq_one (U e)
  rw [hflat]
  unfold sunCurvQuadQuadrupoleObs latticeCurvQuadRaw orientedPlaqHolonomy4D
  simp

/-- **Probe `P4a` (`IC-R1d` / `IC-R2`):** Concrete `canonicalReflShift4D` evaluation across
    Primary-18, electric-magnetic `.curvQuad`, and magnetic-magnetic `.curvQuad` channels. -/
theorem probe_p4a_canonicalReflShift4D :
    canonicalReflShift4D (embedTag4D .scalar0pp) = 0 ∧
    canonicalReflShift4D (embedTag4D (.curvQuad 0 1 2 3)) = 0 ∧
    canonicalReflShift4D (embedTag4D (.curvQuad 1 2 1 2)) = Pi.single 0 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [canonicalReflShift4D, embedTag4D]
  · simp [canonicalReflShift4D, embedTag4D]

/-- **Probe `P4b` (`IC-R4`):** Type-exact QCD `SU3Group` instantiation of
    `su3_clayComplete4D_of_allChanReflMinimal`. -/
theorem probe_p4b_su3_master_weld
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo :
      ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
              β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su3IsCompactConnectedSimpleLieGroup
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
            β_sc₁ δβ_sc₁))
    (hall : Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp
      su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf) :
    Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) := by
  obtain ⟨hg, _hf, Q, _⟩ := su3_clayComplete4D_of_allChanReflMinimal hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero
    hcold_sc hlayer2A_span hall
  exact ⟨hg, ⟨Q⟩⟩

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DProbe
