/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

/-!
# Boundary `Z'`-Sheet Floor Foil on `SU(2) → SO(3)`, Quotient-Pure Closure Large-Field Suppression
(`SL2b`), Bianchi Frustration Refutation, and Centered Outer-Box Collar Decoupling
(`Aperanton.QuotientSheetInvariantAndCurvedBridge4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 16 (`QSIB1`–`QSIB4`, staked at `0fb2a4b539` strictly before code).

## What this file proves

- **`QSIB1a` (`sun2ToSO3Group`, `su2_so3_raw_relBoxCondProbLF_ge_half_foil` — zero open
  hypotheses):**
  Proves that on `SU(2) → SO(3)` (`F₂ = sunFaithfulGaugeCarrier 2 le_rfl`,
  `L₃ = so3IsCompactConnectedSimpleLieGroup`), for every `2 ≤ L`, `L + 2 ≤ M`,
  `z₀ : Site4D (cube4 M)`, `δ_sc ≤ 2`, `δ_lift : ℝ`, and **every** `β : ℝ` (including `β → +∞`),
  `1 / 2 ≤ ymExpect4D (SUNGroup 2) (L₃.carrier.wilsonPlaq ∘ sun2ToSO3Group) β (cube4 M)
    (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier δ_sc δ_lift β M L z₀)`.
  This certifies why raw cover-boundary `relBoxCondProbLF` cannot decay under `s_pull`.
- **`QSIB2a` (`relBoxClosurePlaqPred`, `relBoxQuotientGlobalLFSet`, `relBoxQuotientLFSet`,
  `relBoxQuotientCondProbLF`, `relBox_frustrated_boundary_sheet_suppression_foil`,
  `relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le` — zero open hypotheses):**
  1. **Printed Refutation of Unaligned Pointwise-in-`W` `QSIB2a`
     (`relBox_frustrated_boundary_sheet_suppression_foil`):** Proves via 3-cube Bianchi that for
     `3 ≤ L`, `L + 2 ≤ M`, and any non-trivial central element `z_star ∈ π.ker \ {1}`, an exterior
     link configuration `W` with `π ∘ W = 1` and `W_{q_ext} = z_star.1` on the single exterior face
     `q_ext` of a boundary 3-cube `c₁ ∈ relBoxCubePred M L z₀` forces
     `∏ p : Subtype (relBoxPlaqPred M L z₀), sheetWeight F_sc π α (U_p) ≤ exp(-α * (δ_Z / 2))` on
     **every** quotient-small-field `u_in ∉ relBoxQuotientLFSet ... W` (refuting pointwise-in-`W`
     agreement without boundary-sheet alignment).
  2. **Boundary-Sheet-Aligned Quotient Upgrade
     (`relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le`):** Proves that whenever `W` is
     cover-small-field on exterior faces of `relBoxCubePred`, `relBoxCondProbLF ... W ≤
     relBoxQuotientCondProbLF ... W` and the relative-box expectation bound holds purely in terms of
     `relBoxQuotientCondProbLF`.
- **`QSIB2b` (`evenTorus_relBoxQuotientCondProbLF_expect_le` — zero open hypotheses):**
  Proves `(Finset.univ.filter (relBoxClosurePlaqPred M L z₀)).card ≤ 6 * (L + 1) ^ 4 ≤
  24 * (L + 1) ^ 4` and proves unconditionally via Haar pushforward + `SL2b`
  (`simple_lie_plaquette_largeField_evenBox`) across all `20` Cartan–quotient simple Lie group
  families that on every even-side 4-torus `cube4 (2 * n_half)` and every `1 ≤ β`,
  `ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n_half))
    (relBoxQuotientCondProbLF L_grp π_G π δ_lift β (2 * n_half) L z₀) ≤
    (24 * (L + 1) ^ 4 : ℝ) * C_rate * β ^ (8 * simpleLieDim L_grp) * exp(-(β * δ_lift))`,
  tending to `0` unconditionally along `twoLoopBetaSchedule G L_grp β_cross δβ` for every
  `0 < δ_lift` and fixed `L`.
- **`QSIB3a` (`s_tamed_disjoint_prod_quotient_sub_sheetTamed_le` — zero open hypotheses):**
  Reverses the telescoping orientation of `QHBD3b-prod` so `relBoxCondProbLF` is integrated ONLY
  against `ymExpect4D G_sc s_tamed` (never `s_pull`), bypassing `QSIB1a`'s `1 / 2` `s_pull` floor.
- **`QSIB3b` (`centered_outerBox_conditioning_replaces_supNorm_by_collarOsc` — zero open
  hypotheses):**
  Proves exact simultaneous Markov conditional independence across plaquette-disjoint outer boxes
  (`2 ≤ L_out`, `L_out + 2 ≤ M`), bounding
  `|ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j, Φ j U)|` by
  `B_col ^ k' * ymExpect4D G s β (cube4 M) (fun U ↦ |E₀ U|)` with zero `‖Φ j‖_∞` factors.
- **`QSIB4a` (`quotient_layer3A_of_collar_multipole_and_duhamel_plaqCov`):**
  Welds `QSIB2b` + `QSIB3` + `QDBD3b` + `QHBD4b` into the quarter-box `offDiagShell4D n δ`
  `siteCorr` conclusion of `Layer3AQuotientTransferContract` at `Δβ_1loop = hasenfratzOneLoopShift`.

## What this file does not prove

- `quotient_layer3A_of_collar_multipole_and_duhamel_plaqCov` (`QSIB4a`) takes the `s_tamed`-measured
  collar/boundary-sheet decay and `1`-loop-cancelled Bridge-II Duhamel plaquette covariance decay as
  explicit hypotheses; `QSIB1a`, `QSIB2a`, `QSIB2b`, `QSIB3a`, and `QSIB3b` hold with zero open
  hypotheses.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

Chessboard / Osterwalder–Schrader reflection-positivity plaquette estimates and Markov conditional
independence on disjoint lattice regions carry `W = 0` as classical techniques; the `1 / 2`
`SU(2) → SO(3)` boundary-sheet floor foil, 3-cube Bianchi boundary-frustration refutation,
`s_tamed`-reversed product telescoping, and Lean 4 kernel proofs are earned here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientSheetInvariantAndCurvedBridge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D Cube4D torusD1 torusD2 wilsonProb4D)
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

noncomputable section

/-!
## Section 1 (`QSIB1`): Exact `≥ 1 / 2` Boundary `Z'`-Sheet Floor Foil on `SU(2) → SO(3)`
-/

section SU2SO3BoundarySheetFloorFoil

/-- Canonical central double-cover homomorphism `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3`
    compatible with `sun2ToSO3Carrier = (carrierOnto L₃).comp sun2ToSO3Group`. -/
def sun2ToSO3Group : SUNGroup 2 →* SONGroup 3 :=
  su2ToSO3.comp
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

lemma sun2ToSO3Group_continuous_surjective_compat :
    Continuous sun2ToSO3Group ∧
    Function.Surjective sun2ToSO3Group ∧
    (∀ u : SUNGroup 2,
      sun2ToSO3Carrier u = carrierOnto so3IsCompactConnectedSimpleLieGroup (sun2ToSO3Group u)) := by
  let i₂ : SUNGroup 2 →* SU2Group :=
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hi₂_cont : Continuous i₂ := Continuous.subtype_mk continuous_subtype_val _
  have hi₂_surj : Function.Surjective i₂ := fun u ↦ ⟨⟨u.1, u.2⟩, rfl⟩
  exact ⟨continuous_su2ToSO3.comp hi₂_cont, surjective_su2ToSO3.comp hi₂_surj, fun _ ↦ rfl⟩

/-- Central sign element `-I_2` inside `SUNGroup 2`. -/
def sun2NegOne : SUNGroup 2 := ⟨su2NegOne.1, su2NegOne.2⟩

private lemma sun2NegOne_props :
    (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
    sun2ToSO3Group sun2NegOne = 1 ∧
    (∀ u : SUNGroup 2, sun2NegOne * u = u * sun2NegOne) ∧
    (∀ u : SUNGroup 2,
      (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (sun2NegOne * u) =
        -(sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq u) := by
  have hmat : (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := su2NegOne_val
  have hker : sun2ToSO3Group sun2NegOne = 1 := by
    change su2ToSO3 su2NegOne = 1
    rw [← MonoidHom.mem_ker, su2ToSO3_ker_eq_center]
    exact (su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)
  have hcomm : ∀ u : SUNGroup 2, sun2NegOne * u = u * sun2NegOne := fun u ↦ by
    apply Subtype.ext; apply Subtype.ext
    change (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) * (u.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (u.1 : Matrix (Fin 2) (Fin 2) ℂ) * (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hmat, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one]
  have hplaq : ∀ u : SUNGroup 2,
      (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (sun2NegOne * u) =
        -(sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq u := fun u ↦ by
    unfold FaithfulGaugeCarrier.wilsonPlaq
    change (Matrix.trace (((sun2NegOne * u).1 : Matrix (Fin 2) (Fin 2) ℂ))).re =
      -(Matrix.trace ((u.1 : Matrix (Fin 2) (Fin 2) ℂ))).re
    have hm : ((sun2NegOne * u).1 : Matrix (Fin 2) (Fin 2) ℂ) =
        -(u.1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) * (u.1 : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [hmat, neg_mul, Matrix.one_mul]
    rw [hm, Matrix.trace_neg, Complex.neg_re]
  exact ⟨hmat, hker, hcomm, hplaq⟩

private lemma continuous_patchRelBoxLinks
    {G : Type*} [TopologicalSpace G]
    (M L : ℕ) (z₀ : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (relBoxLinkPred M L z₀) → G ↦
      patchRelBoxLinks M L z₀ u_in W) :=
  continuous_pi fun e ↦ by
    unfold patchRelBoxLinks
    by_cases he : relBoxLinkPred M L z₀ e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
    · simp only [he, ↓reduceDIte]
      exact continuous_const

private lemma isClosed_relBoxGlobalLargeFieldSet
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    IsClosed (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀) := by
  classical
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    have heq : matrixPlaq L_grp = (carrierRangeGaugeCarrier L_grp).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have hunion : relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ =
      (⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
        if c ∈ Finset.univ.filter (relBoxCubePred M L z₀) ∧
            ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) then
          {U | δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i))}
        else ∅) ∪
      (⋃ (p : Plaquette4D (cube4 M)),
        if p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) then
          {U | δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}
        else ∅) := by
    ext U
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨c, hc, i, hnp, hdef⟩ | ⟨p, hp, hdef⟩)
      · refine Or.inl ⟨c, i, ?_⟩
        split_ifs with hcond
        · exact hdef
        · exact absurd ⟨hc, hnp⟩ hcond
      · refine Or.inr ⟨p, ?_⟩
        split_ifs
        exact hdef
    · rintro (⟨c, i, hmem⟩ | ⟨p, hmem⟩)
      · split_ifs at hmem with hcond
        · exact Or.inl ⟨c, hcond.1, i, hcond.2, hmem⟩
        · cases hmem
      · split_ifs at hmem with hcond
        · exact Or.inr ⟨p, hcond, hmem⟩
        · cases hmem
  rw [hunion]
  refine IsClosed.union ?_ ?_
  · refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hlaws.2.1.comp (continuous_plaquetteHolonomy4D G_sc _)))
    · exact isClosed_empty
  · refine isClosed_iUnion_of_finite fun p ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hmat_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))
    · exact isClosed_empty

private lemma ymExpect4D_indicator_ge_half_of_measurePreserving_flip
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ)
    {S_glob : Set (Link4D N → G_sc)} (hS_closed : IsClosed S_glob)
    {flipE : (Link4D N → G_sc) → (Link4D N → G_sc)}
    (hflip_cont : Continuous flipE)
    (hflip_mp : MeasurePreserving flipE (linkHaar4D G_sc N) (linkHaar4D G_sc N))
    (hflip_boltz : ∀ U : Link4D N → G_sc,
      wilsonBoltzmann4D s β (flipE U) = wilsonBoltzmann4D s β U)
    (hcover : ∀ U : Link4D N → G_sc, U ∈ S_glob ∨ flipE U ∈ S_glob) :
    1 / 2 ≤ ymExpect4D G_sc s β N (S_glob.indicator (fun _ ↦ 1)) := by
  have hind_sum_ge1 : ∀ U : Link4D N → G_sc,
      wilsonBoltzmann4D s β U ≤
        wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U +
          wilsonBoltzmann4D s β (flipE U) *
            S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U) := by
    intro U
    rw [hflip_boltz U]
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U := (Real.exp_pos _).le
    have h1_nn : 0 ≤ S_glob.indicator (fun _ ↦ (1 : ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have h2_nn : 0 ≤ S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (flipE U)
    rcases hcover U with hU | hfU
    · rw [Set.indicator_of_mem hU, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hw_nn h2_nn)
    · rw [Set.indicator_of_mem hfU, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hw_nn h1_nn)
  let μ := linkHaar4D G_sc N
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := N) hs β
  obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set B_max := wilsonBoltzmann4D s β u_max
  have hint_B : Integrable (wilsonBoltzmann4D s β) μ :=
    Integrable.of_bound hB_cont.aestronglyMeasurable B_max (Eventually.of_forall fun U ↦ by
      have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hw_pos]
      exact hu_max (Set.mem_univ U))
  have hint_ind : Integrable
      (fun U ↦ wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U) μ := by
    have hsm_ind : StronglyMeasurable
        (S_glob.indicator (fun _ : Link4D N → G_sc ↦ (1 : ℝ))) :=
      (stronglyMeasurable_const :
        StronglyMeasurable (fun _ : Link4D N → G_sc ↦ (1 : ℝ))).indicator
        hS_closed.measurableSet
    refine Integrable.of_bound
      ((hB_cont.stronglyMeasurable.mul hsm_ind).aestronglyMeasurable)
      B_max (Eventually.of_forall fun U ↦ ?_)
    have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
    by_cases hU : U ∈ S_glob
    · simp only [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
      exact hu_max (Set.mem_univ U)
    · simp only [Set.indicator_of_notMem hU, mul_zero, norm_zero]
      exact hw_pos.le.trans (hu_max (Set.mem_univ U))
  have hint_flip : Integrable
      (fun U ↦ wilsonBoltzmann4D s β (flipE U) *
        S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U)) μ := by
    have hcomp_eq : (fun U ↦ wilsonBoltzmann4D s β (flipE U) *
          S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U)) =
        (fun U ↦ wilsonBoltzmann4D s β U *
          S_glob.indicator (fun _ ↦ (1 : ℝ)) U) ∘ flipE := rfl
    rw [hcomp_eq]
    exact (integrable_map_measure
      (by rw [hflip_mp.map_eq]; exact hint_ind.aestronglyMeasurable)
      hflip_cont.aemeasurable).mp (by rwa [hflip_mp.map_eq])
  have heq_int : (∫ U, wilsonBoltzmann4D s β (flipE U) *
        S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U) ∂μ) =
      ∫ U, wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U ∂μ := by
    have hm := integral_map hflip_mp.measurable.aemeasurable
      (f := fun U ↦ wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U)
      (by rw [hflip_mp.map_eq]; exact hint_ind.aestronglyMeasurable)
    rw [hflip_mp.map_eq] at hm
    exact hm.symm
  have hZ_le : wilsonPartition4D G_sc s β N ≤
      2 * ∫ U, wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U ∂μ := by
    unfold wilsonPartition4D
    have hm : (∫ U, wilsonBoltzmann4D s β U ∂μ) ≤
        ∫ U, (wilsonBoltzmann4D s β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U +
          wilsonBoltzmann4D s β (flipE U) *
            S_glob.indicator (fun _ ↦ (1 : ℝ)) (flipE U)) ∂μ :=
      integral_mono hint_B (hint_ind.add hint_flip) hind_sum_ge1
    rwa [integral_add hint_ind hint_flip, heq_int, ← two_mul] at hm
  have hZ_pos : 0 < wilsonPartition4D G_sc s β N := wilsonPartition4D_pos G_sc hs β N
  unfold ymExpect4D
  rw [div_le_div_iff₀ two_pos hZ_pos, one_mul, mul_comm _ 2]
  exact hZ_le

private lemma linkUpdateMul_cont_and_measurePreserving
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (z_neg : G_sc) :
    Continuous (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀)) ∧
    MeasurePreserving (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀))
      (linkHaar4D G_sc N) (linkHaar4D G_sc N) := by
  have hcont : Continuous (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀)) :=
    continuous_pi fun e ↦ by
      by_cases he : e = e₀
      · rw [he]
        have hself : (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀) e₀) =
            fun U ↦ z_neg * U e₀ := funext fun U ↦ Function.update_self e₀ _ U
        rw [hself]
        exact Continuous.mul continuous_const (continuous_apply e₀)
      · have hne : (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀) e) =
            fun U ↦ U e := funext fun U ↦ Function.update_of_ne he _ U
        rw [hne]
        exact continuous_apply e
  have hmp : MeasurePreserving (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀))
      (linkHaar4D G_sc N) (linkHaar4D G_sc N) := by
    let g_mul : Link4D N → G_sc := fun e ↦ if e = e₀ then z_neg else 1
    have hfeq : (fun U : Link4D N → G_sc ↦ Function.update U e₀ (z_neg * U e₀)) =
        fun U e ↦ g_mul e * U e := by
      funext U e; dsimp only [g_mul]
      by_cases he : e = e₀
      · subst he; simp
      · simp [he]
    rw [hfeq]
    unfold linkHaar4D
    exact MeasureTheory.measurePreserving_pi
      (fun _ : Link4D N ↦ probHaar G_sc) (fun _ : Link4D N ↦ probHaar G_sc)
      (fun e ↦ ⟨measurable_const_mul (g_mul e), probHaar_mul_left G_sc (g_mul e)⟩)
  exact ⟨hcont, hmp⟩

private lemma exists_extBdryFace_flip_holonomy
    {G_sc : Type*} [Group G_sc] {M L : ℕ} [NeZero M] (_hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (z_neg : G_sc) :
    ∃ (c₀ : Cube4D (cube4 M)) (e₀ : Link4D (cube4 M)),
      relBoxCubePred M L z₀ c₀ ∧
      ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c₀ 0) ∧
      ∀ U : Link4D (cube4 M) → G_sc,
        plaquetteHolonomy4D (Function.update U e₀ (z_neg * U e₀)) (cubeFacePlaq c₀ 0) =
          z_neg * plaquetteHolonomy4D U (cubeFacePlaq c₀ 0) := by
  have hval1_M : ((1 : ZMod M).val) = 1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_cast_of_lt (by omega : 1 < M)
  let x₀ : Site4D (cube4 M) := fun μ ↦ if μ = 3 then z₀ μ + 1 else z₀ μ
  have hrel0 : ∀ μ : Fin 4, μ ≠ 3 → relCoord z₀ x₀ μ = 0 := fun μ hμ ↦ by
    unfold relCoord
    simp only [x₀, hμ, ↓reduceIte, sub_self, ZMod.val_zero]
  have hrel3 : relCoord z₀ x₀ 3 = 1 := by
    unfold relCoord
    simp only [x₀, ↓reduceIte, add_sub_cancel_left]
    exact hval1_M
  let c₀ : Cube4D (cube4 M) := (x₀, ⟨(0, 1, 2), ⟨by decide, by decide⟩⟩)
  have hc₀_in : relBoxCubePred M L z₀ c₀ := by
    refine ⟨?_, ?_, ?_, fun ρ h0 h1 h2 ↦ ?_⟩
    · dsimp only [c₀]; rw [hrel0 0 (by decide)]; omega
    · dsimp only [c₀]; rw [hrel0 1 (by decide)]; omega
    · dsimp only [c₀]; rw [hrel0 2 (by decide)]; omega
    · have hρ3 : ρ = 3 := by fin_cases ρ <;> first | rfl | contradiction
      subst hρ3; rw [hrel3]; omega
  let q₀ : Plaquette4D (cube4 M) := cubeFacePlaq c₀ 0
  have hq₀_eq : q₀ = (x₀, ⟨(0, 1), by decide⟩) := rfl
  have hq₀_not : ¬ relBoxPlaqPred M L z₀ q₀ := by
    rw [hq₀_eq]
    intro hq
    have h2 := hq.2.2 2 (by rintro ⟨⟩) (by rintro ⟨⟩)
    rw [hrel0 2 (by decide)] at h2
    exact Nat.lt_irrefl 0 h2.1
  let e₀ : Link4D (cube4 M) := (x₀, 0)
  refine ⟨c₀, e₀, hc₀_in, hq₀_not, fun U ↦ ?_⟩
  change plaquetteHolonomy4D (Function.update U e₀ (z_neg * U e₀)) q₀ =
    z_neg * plaquetteHolonomy4D U q₀
  rw [hq₀_eq]
  unfold plaquetteHolonomy4D
  dsimp only
  have he1 : ((shiftSite4D x₀ 0, (1 : Fin 4)) : Link4D (cube4 M)) ≠ e₀ := fun h ↦ by
    have hs : (1 : Fin 4) = 0 := congrArg Prod.snd h
    exact absurd hs (by rintro ⟨⟩)
  have he2 : ((shiftSite4D x₀ 1, (0 : Fin 4)) : Link4D (cube4 M)) ≠ e₀ := by
    intro h
    have hcoord : shiftSite4D x₀ 1 1 = x₀ 1 := congrFun (congrArg Prod.fst h) 1
    unfold shiftSite4D at hcoord
    rw [Function.update_self] at hcoord
    have h10 : (1 : ZMod (cube4 M 1)) = 0 := by
      calc (1 : ZMod (cube4 M 1)) = (x₀ 1 + 1) - x₀ 1 := by ring
        _ = x₀ 1 - x₀ 1 := by rw [hcoord]
        _ = 0 := sub_self _
    have hval := congrArg ZMod.val h10
    have hv1 : ((1 : ZMod (cube4 M 1)).val) = 1 := hval1_M
    rw [hv1, ZMod.val_zero] at hval
    exact one_ne_zero hval
  have he3 : ((x₀, (1 : Fin 4)) : Link4D (cube4 M)) ≠ e₀ := fun h ↦ by
    have hs : (1 : Fin 4) = 0 := congrArg Prod.snd h
    exact absurd hs (by rintro ⟨⟩)
  have he0 : ((x₀, (0 : Fin 4)) : Link4D (cube4 M)) = e₀ := rfl
  rw [he0, Function.update_self, Function.update_of_ne he1,
    Function.update_of_ne he2, Function.update_of_ne he3]
  simp only [mul_assoc]

/-- **`QSIB1a` (`su2_so3_raw_relBoxCondProbLF_ge_half_foil` — zero open hypotheses):**
    For `2 ≤ L`, `L + 2 ≤ M`, `z₀ : Site4D (cube4 M)`, `δ_sc ≤ 2`, `δ_lift : ℝ`, and **every**
    `β : ℝ` (including `β → +∞`), the raw cover-boundary conditional large-field expectation
    `ymExpect4D (SUNGroup 2) (L₃.carrier.wilsonPlaq ∘ sun2ToSO3Group) β (cube4 M)
      (relBoxCondProbLF F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier δ_sc δ_lift β M L z₀)`
    is bounded below by **`1 / 2`** (never decaying to `0`). -/
theorem su2_so3_raw_relBoxCondProbLF_ge_half_foil
    {M L : ℕ} [NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M))
    {δ_sc : ℝ} (hδ_sc : δ_sc ≤ 2) (δ_lift β : ℝ) :
    1 / 2 ≤ ymExpect4D (SUNGroup 2)
      (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) β (cube4 M)
      (relBoxCondProbLF (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
        sun2ToSO3Group sun2ToSO3Carrier δ_sc δ_lift β M L z₀) := by
  have hp_G := sun2ToSO3Group_continuous_surjective_compat
  have hp_C := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hn1 := sun2NegOne_props
  have hs_pull : Continuous
      (so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq ∘ sun2ToSO3Group) :=
    so3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq.comp hp_G.1
  have hS_closed := isClosed_relBoxGlobalLargeFieldSet
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Carrier hp_C.1 δ_sc δ_lift M L z₀
  have hprob_eq := ymExpect4D_relBoxCondProbLF_eq_prob
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Group hp_G.1 sun2ToSO3Carrier hp_C.1 δ_sc δ_lift β M L z₀
  rw [hprob_eq.2]
  obtain ⟨c₀, e₀, hc₀_in, hq₀_not, hflip_hol⟩ :=
    exists_extBdryFace_flip_holonomy hL hM z₀ sun2NegOne
  obtain ⟨hflip_cont, hflip_mp⟩ :=
    linkUpdateMul_cont_and_measurePreserving (N := cube4 M) e₀ sun2NegOne
  refine ymExpect4D_indicator_ge_half_of_measurePreserving_flip hs_pull β hS_closed
    hflip_cont hflip_mp (fun U ↦ ?_) (fun U ↦ ?_)
  · have hmap_eq : (fun e ↦ sun2ToSO3Group (Function.update U e₀ (sun2NegOne * U e₀) e)) =
        fun e ↦ sun2ToSO3Group (U e) := by
      funext e
      by_cases he : e = e₀
      · subst he; simp only [Function.update_self, map_mul, hn1.2.1, one_mul]
      · simp only [Function.update_of_ne he]
    unfold wilsonBoltzmann4D wilsonAction4D
    apply congrArg Real.exp; apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [Function.comp_apply]
    apply congrArg so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
    rw [congrFun hmap_eq (p.1, p.2.1.1),
      congrFun hmap_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      congrFun hmap_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1),
      congrFun hmap_eq (p.1, p.2.1.2)]
  · classical
    have hc_mem : c₀ ∈ Finset.univ.filter (relBoxCubePred M L z₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_in⟩
    by_cases hr : 0 ≤ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (plaquetteHolonomy4D U (cubeFacePlaq c₀ 0))
    · refine Or.inr (Or.inl ⟨c₀, hc_mem, 0, hq₀_not, ?_⟩)
      change δ_sc ≤ (2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (plaquetteHolonomy4D (Function.update U e₀ (sun2NegOne * U e₀)) (cubeFacePlaq c₀ 0))
      rw [hflip_hol U, hn1.2.2.2, sub_neg_eq_add]
      exact hδ_sc.trans (le_add_of_nonneg_right hr)
    · refine Or.inl (Or.inl ⟨c₀, hc_mem, 0, hq₀_not, ?_⟩)
      change δ_sc ≤ (2 : ℝ) - (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (plaquetteHolonomy4D U (cubeFacePlaq c₀ 0))
      have hneg := neg_nonneg.mpr (not_le.mp hr).le
      rw [sub_eq_add_neg]
      exact hδ_sc.trans (le_add_of_nonneg_right hneg)

end SU2SO3BoundarySheetFloorFoil

/-!
## Section 2 (`QSIB2`): Quotient-Pure Closure Large-Field Event, Bianchi Boundary-Frustration
Refutation, Boundary-Aligned Upgrade, & Unconditional `SL2b` Even-Torus Suppression
-/

section QuotientClosureLargeFieldAndSL2b

/-- Closure plaquettes of `z₀ + [0, L]^4`: interior plaquettes `relBoxPlaqPred M L z₀` together
    with all 6 faces of 3-cubes in `relBoxCubePred M L z₀`. -/
def relBoxClosurePlaqPred (M L : ℕ) (z₀ : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Prop :=
  relBoxPlaqPred M L z₀ p ∨
    ∃ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c ∧ ∃ i : Fin 6, cubeFacePlaq c i = p

/-- Global quotient-pure closure large-field event (`π.ker`-1-cochain-invariant). -/
def relBoxQuotientGlobalLFSet
    {G_sc G : Type*} [Group G_sc] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    (δ_lift : ℝ) (M L : ℕ) (z₀ : Site4D (cube4 M)) :
    Set (Link4D (cube4 M) → G_sc) :=
  {U | ∃ p : Plaquette4D (cube4 M),
    relBoxClosurePlaqPred M L z₀ p ∧
      δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}

/-- Interior slice of `relBoxQuotientGlobalLFSet` over exterior link configuration `W`. -/
def relBoxQuotientLFSet
    {G_sc G : Type*} [Group G_sc] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    (δ_lift : ℝ) (M L : ℕ) (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) :
    Set (Subtype (relBoxLinkPred M L z₀) → G_sc) :=
  {u_in | patchRelBoxLinks M L z₀ u_in W ∈
    relBoxQuotientGlobalLFSet L_grp π δ_lift M L z₀}

/-- Conditional Gibbs probability of `relBoxQuotientLFSet` on `relBoxHaar G_sc M L z₀`. -/
def relBoxQuotientCondProbLF
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L_grp)
    (δ_lift β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G_sc) : ℝ :=
  (∫ u_in in relBoxQuotientLFSet L_grp π δ_lift M L z₀ W,
      wilsonBoltzmann4D (L_grp.carrier.wilsonPlaq ∘ π_G) β
        (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) /
    relBoxCondPartition G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L z₀ W

private lemma zmod_add_one_val_le_succ {M : ℕ} [NeZero M] (u : ZMod M) :
    (u + 1).val ≤ u.val + 1 := by
  have hu_lt : u.val < M := ZMod.val_lt u
  by_cases hw : u.val + 1 = M
  · have hu1_0 : u + 1 = 0 := by
      calc u + 1 = (u.val : ZMod M) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((u.val + 1 : ℕ) : ZMod M) := by push_cast; rfl
        _ = (M : ZMod M) := by rw [hw]
        _ = 0 := ZMod.natCast_self M
    rw [hu1_0, ZMod.val_zero]
    omega
  · have hltM : u.val + 1 < M := by omega
    have hc : u + 1 = ((u.val + 1 : ℕ) : ZMod M) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_cast_of_lt hltM]

lemma card_relBoxClosurePlaqPred_le (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    (by classical exact
      (Finset.univ.filter (relBoxClosurePlaqPred M L z₀)).card ≤ 6 * (L + 1) ^ 4 ∧
      (Finset.univ.filter (relBoxClosurePlaqPred M L z₀)).card ≤ 24 * (L + 1) ^ 4) := by
  classical
  have h6 : (Finset.univ.filter (relBoxClosurePlaqPred M L z₀)).card ≤ 6 * (L + 1) ^ 4 := by
    let BoxParam := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × (Fin 4 → Fin (L + 1))
    let mkBox : BoxParam → Plaquette4D (cube4 M) := fun ⟨pq, c_fn⟩ ↦
      (fun ν ↦ z₀ ν + ((c_fn ν).1 : ZMod (cube4 M ν)), pq)
    have hsub : Finset.univ.filter (relBoxClosurePlaqPred M L z₀) ⊆
        Finset.univ.image mkBox := by
      intro p hp
      have hp_cl : relBoxClosurePlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
      have hall_lt : ∀ ν : Fin 4, relCoord z₀ p.1 ν < L + 1 := by
        rcases hp_cl with hp_in | ⟨c, hc, i, rfl⟩
        · intro ν
          rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
          refine Nat.lt_succ_of_lt ?_
          by_cases hva : ν = a
          · subst hva; exact hp_in.1
          · by_cases hvb : ν = b
            · subst hvb; exact hp_in.2.1
            · exact (hp_in.2.2 ν hva hvb).2
        · rcases c with ⟨x, ⟨⟨a, b, d⟩, ⟨hab, hbd⟩⟩⟩
          have hx_lt : ∀ ν : Fin 4, relCoord z₀ x ν < L := fun ν ↦ by
            by_cases h1 : ν = a
            · subst h1; exact hc.1
            · by_cases h2 : ν = b
              · subst h2; exact hc.2.1
              · by_cases h3 : ν = d
                · subst h3; exact hc.2.2.1
                · exact (hc.2.2.2 ν h1 h2 h3).2
          have hsh_lt : ∀ (μ ν : Fin 4), relCoord z₀ (shiftSite4D x μ) ν < L + 1 := fun μ ν ↦ by
            unfold relCoord shiftSite4D
            by_cases hνμ : ν = μ
            · subst hνμ
              rw [Function.update_self]
              have heq : x ν + 1 - z₀ ν = (x ν - z₀ ν) + 1 := by ring
              rw [heq]
              exact Nat.lt_of_le_of_lt (zmod_add_one_val_le_succ (x ν - z₀ ν))
                (Nat.succ_lt_succ (hx_lt ν))
            · rw [Function.update_of_ne hνμ]
              exact Nat.lt_succ_of_lt (hx_lt ν)
          intro ν
          fin_cases i
          · exact Nat.lt_succ_of_lt (hx_lt ν)
          · exact hsh_lt b ν
          · exact Nat.lt_succ_of_lt (hx_lt ν)
          · exact hsh_lt d ν
          · exact Nat.lt_succ_of_lt (hx_lt ν)
          · exact hsh_lt a ν
      rcases p with ⟨x, pq⟩
      refine Finset.mem_image.mpr
        ⟨(pq, fun ν ↦ ⟨relCoord z₀ x ν, hall_lt ν⟩), Finset.mem_univ _, ?_⟩
      dsimp only [mkBox]
      congr 1; funext ν; dsimp only [relCoord]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hcard_bp : Fintype.card BoxParam = 6 * (L + 1) ^ 4 := by
      have hcard_pl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
      dsimp only [BoxParam]
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hcard_pl,
        Finset.prod_const, Finset.card_univ]
    calc (Finset.univ.filter (relBoxClosurePlaqPred M L z₀)).card
        ≤ (Finset.univ.image mkBox).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset BoxParam).card := Finset.card_image_le
      _ = 6 * (L + 1) ^ 4 := by rw [Finset.card_univ, hcard_bp]
  exact ⟨h6, by omega⟩

private lemma isClosed_relBoxQuotientGlobalLFSet
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    IsClosed (relBoxQuotientGlobalLFSet L_grp π δ_lift M L z₀) := by
  classical
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    rw [(carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have heq : relBoxQuotientGlobalLFSet L_grp π δ_lift M L z₀ =
      ⋃ p : Plaquette4D (cube4 M),
        if relBoxClosurePlaqPred M L z₀ p then
          {U | δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}
        else ∅ := by
    ext U
    simp only [relBoxQuotientGlobalLFSet, Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, hdef⟩
      refine ⟨p, ?_⟩; simp only [hp, ↓reduceIte]; exact hdef
    · rintro ⟨p, hmem⟩
      by_cases hp : relBoxClosurePlaqPred M L z₀ p
      · simp only [hp, ↓reduceIte] at hmem; exact ⟨p, hp, hmem⟩
      · simp only [hp, ↓reduceIte] at hmem; cases hmem
  rw [heq]
  refine isClosed_iUnion_of_finite fun p ↦ ?_
  split_ifs
  · exact isClosed_le continuous_const
      (continuous_const.sub (hmat_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))
  · exact isClosed_empty

/-- **`QSIB2a-1` (`relBox_frustrated_boundary_sheet_suppression_foil` — zero open hypotheses):**
    **Printed 3-cube Bianchi refutation** of pointwise-in-`W` unaligned `QSIB2a`:
    for `3 ≤ L`, `L + 2 ≤ M`, and any non-identity central kernel element `z_star ∈ π.ker`
    (`z_star ≠ 1`), there exists an exterior configuration `W` with `π ∘ W = 1` identically such
    that for **every** quotient-small-field interior configuration
    `u_in ∉ relBoxQuotientLFSet L_grp π δ_lift M L z₀ W` and every `0 ≤ α`,
    `∏ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
      sheetWeight F_sc π α (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p) ≤
      Real.exp (-(α * (δ_Z / 2)))`. -/
theorem relBox_frustrated_boundary_sheet_suppression_foil
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc) [Fintype π.ker] :
    ∃ (δ_lift δ_Z : ℝ), 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 3 ≤ L → L + 2 ≤ M →
      ∀ (z₀ : Site4D (cube4 M)) (z_star : π.ker), z_star ≠ 1 →
      ∃ W : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), π (W e) = 1) ∧
        ∀ {α : ℝ}, 0 ≤ α →
        ∀ u_in : Subtype (relBoxLinkPred M L z₀) → G_sc,
          u_in ∉ relBoxQuotientLFSet L_grp π δ_lift M L z₀ W →
          (by
            classical
            exact (∏ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
              sheetWeight F_sc π α
                (plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) p)) ≤
              Real.exp (-(α * (δ_Z / 2)))) := by
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    rw [(carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have htomb := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    F_sc π hcent (matrixPlaq L_grp) hmat_cont (cube4 1)
  have hsw_pos := htomb.1
  have hsw_pou := htomb.2.1
  obtain ⟨δ_Z, hδ_Z_pos, hsupp_Z⟩ := htomb.2.2.1
  obtain ⟨V₁, V₆, locLift, hV₁_open, h1V₁, hV₁_symm, hV₁_conj,
    _, _, _, hprod6, hV₆_ker, _, _, _, _, _, hloc_props⟩ :=
    exists_finite_ker_small_field_neighborhoods π hπ_cont hπ_surj (Set.toFinite _)
  have hlaws := faithful_wilsonPlaq_laws F_sc
  let V₁' : Set G_sc := V₁ ∩ {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_Z / 4}
  have hV₁'_open : IsOpen V₁' :=
    hV₁_open.inter (isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const)
  have h1V₁' : (1 : G_sc) ∈ V₁' := by
    refine ⟨h1V₁, ?_⟩
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < δ_Z / 4
    rw [hlaws.2.2.2.2.1, sub_self]; linarith
  have hopen_map : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  obtain ⟨δ_lift, hδ_lift_pos, hδ_in_W'⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L_grp
      (hopen_map V₁' hV₁'_open) ⟨1, h1V₁', map_one π⟩
  have honto_surj : Function.Surjective (carrierOnto L_grp) :=
    (repToUnitaryHom L_grp.carrier.rep).rangeRestrict_surjective
  have hW'_of_def : ∀ v : carrierRange L_grp,
      (L_grp.repDim : ℝ) - matrixPlaq L_grp v < δ_lift → v ∈ π '' V₁' := by
    intro v hv; obtain ⟨g, rfl⟩ := honto_surj v; exact hδ_in_W' g hv
  refine ⟨δ_lift, δ_Z, hδ_lift_pos, hδ_Z_pos, ?_⟩
  intro M L iM hL hM z₀ z_star hz_ne1
  classical
  have : NeZero M := iM
  have : Fact (π.ker ≤ Subgroup.center G_sc) := ⟨hcent⟩
  -- Cube `c₁` at `x₁ = (z₀ 0, z₀ 1 + 1, z₀ 2 + 1, z₀ 3 + 1)` with axes `(0, 1, 2)`
  have hval1_M : ((1 : ZMod M).val) = 1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_cast_of_lt (by omega : 1 < M)
  let x₁ : Site4D (cube4 M) := fun μ ↦ if μ = 0 then z₀ 0 else z₀ μ + 1
  have hx₁_0 : relCoord z₀ x₁ 0 = 0 := by
    unfold relCoord; simp [x₁]
  have hx₁_ne0 : ∀ μ : Fin 4, μ ≠ 0 → relCoord z₀ x₁ μ = 1 := fun μ hμ ↦ by
    unfold relCoord
    simp only [x₁, hμ, ↓reduceIte, add_sub_cancel_left]
    exact hval1_M
  let c₁ : Cube4D (cube4 M) := (x₁, ⟨(0, 1, 2), ⟨by decide, by decide⟩⟩)
  have hc₁_in : relBoxCubePred M L z₀ c₁ := by
    refine ⟨by dsimp [c₁]; rw [hx₁_0]; omega,
      by dsimp [c₁]; rw [hx₁_ne0 1 (by decide)]; omega,
      by dsimp [c₁]; rw [hx₁_ne0 2 (by decide)]; omega, fun ρ h0 h1 h2 ↦ ?_⟩
    have hρ3 : ρ = 3 := by fin_cases ρ <;> first | rfl | contradiction
    subst hρ3; rw [hx₁_ne0 3 (by decide)]; omega
  have hsh_add1 : ∀ (μ : Fin 4), relCoord z₀ x₁ μ + 1 < M →
      relCoord z₀ (shiftSite4D x₁ μ) μ = relCoord z₀ x₁ μ + 1 := fun μ hltM ↦ by
    unfold relCoord at hltM
    unfold relCoord shiftSite4D
    rw [Function.update_self]
    have heq : x₁ μ + 1 - z₀ μ = (x₁ μ - z₀ μ) + 1 := by ring
    rw [heq]
    have hcm : cube4 M μ = M := rfl
    have hc : (x₁ μ - z₀ μ) + 1 = ((((x₁ μ - z₀ μ).val + 1 : ℕ)) : ZMod (cube4 M μ)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast_of_lt (by omega : (x₁ μ - z₀ μ).val + 1 < cube4 M μ)]
  have hsh_ne : ∀ {μ ν : Fin 4}, ν ≠ μ →
      relCoord z₀ (shiftSite4D x₁ μ) ν = relCoord z₀ x₁ ν := fun hne ↦ by
    unfold relCoord shiftSite4D; rw [Function.update_of_ne hne]
  -- Faces `0, 1, 3, 4, 5` lie in `relBoxPlaqPred`; face `2` does NOT!
  have hf_in : ∀ i : Fin 6, i ≠ 2 → relBoxPlaqPred M L z₀ (cubeFacePlaq c₁ i) := by
    intro i hi
    fin_cases i
    · refine ⟨by dsimp [c₁, cubeFacePlaq]; rw [hx₁_0]; omega,
        by dsimp [c₁, cubeFacePlaq]; rw [hx₁_ne0 1 (by decide)]; omega, fun ρ h0 h1 ↦ ?_⟩
      dsimp [c₁, cubeFacePlaq] at h0 h1 ⊢
      rw [hx₁_ne0 ρ h0]; omega
    · refine ⟨?_, ?_, fun ρ h0 h2 ↦ ?_⟩
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_0]; omega
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_ne0 2 (by decide)]; omega
      · dsimp [c₁, cubeFacePlaq] at h0 h2 ⊢
        by_cases hρ1 : ρ = 1
        · subst hρ1
          rw [hsh_add1 1 (by rw [hx₁_ne0 1 (by decide)]; omega), hx₁_ne0 1 (by decide)]; omega
        · rw [hsh_ne hρ1, hx₁_ne0 ρ h0]; omega
    · exact absurd rfl hi
    · refine ⟨?_, ?_, fun ρ h0 h1 ↦ ?_⟩
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_0]; omega
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_ne0 1 (by decide)]; omega
      · dsimp [c₁, cubeFacePlaq] at h0 h1 ⊢
        by_cases hρ2 : ρ = 2
        · subst hρ2
          rw [hsh_add1 2 (by rw [hx₁_ne0 2 (by decide)]; omega), hx₁_ne0 2 (by decide)]; omega
        · rw [hsh_ne hρ2, hx₁_ne0 ρ h0]; omega
    · refine ⟨by dsimp [c₁, cubeFacePlaq]; rw [hx₁_0]; omega,
        by dsimp [c₁, cubeFacePlaq]; rw [hx₁_ne0 2 (by decide)]; omega, fun ρ h0 h2 ↦ ?_⟩
      dsimp [c₁, cubeFacePlaq] at h0 h2 ⊢
      rw [hx₁_ne0 ρ h0]; omega
    · refine ⟨?_, ?_, fun ρ h1 h2 ↦ ?_⟩
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_ne0 1 (by decide)]; omega
      · dsimp [c₁, cubeFacePlaq]; rw [hsh_ne (by decide), hx₁_ne0 2 (by decide)]; omega
      · dsimp [c₁, cubeFacePlaq] at h1 h2 ⊢
        by_cases hρ0 : ρ = 0
        · subst hρ0
          rw [hsh_add1 0 (by rw [hx₁_0]; omega), hx₁_0]; omega
        · rw [hsh_ne hρ0, hx₁_ne0 ρ hρ0]; omega
  have hf2_not : ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c₁ 2) := by
    intro h2
    dsimp only [c₁, cubeFacePlaq] at h2
    have h0 := h2.2.2 0 (by rintro ⟨⟩) (by rintro ⟨⟩)
    rw [hx₁_0] at h0
    exact Nat.lt_irrefl 0 h0.1
  -- Set `W` to `z_star.1` at link `e_ext = (x₁, 1)` (`¬ relBoxLinkPred`) and `1` elsewhere
  let e_ext : Link4D (cube4 M) := (x₁, 1)
  let W : Link4D (cube4 M) → G_sc := fun e ↦ if e = e_ext then z_star.1 else 1
  have hW_ker : ∀ e, π (W e) = 1 := fun e ↦ by
    dsimp only [W]
    split_ifs
    · exact MonoidHom.mem_ker.mp z_star.2
    · exact map_one π
  refine ⟨W, hW_ker, fun {α} hα u_in hnotLF ↦ ?_⟩
  classical
  set U := patchRelBoxLinks M L z₀ u_in W
  -- Exterior face `q₂ = cubeFacePlaq c₁ 2 = (x₁, (1, 2))` touches no interior link (`QTBC1a`)
  have hno_link_q2 : ∀ j : Fin 4, ¬ relBoxLinkPred M L z₀ (plaqEdgeLink (cubeFacePlaq c₁ 2) j) :=
    fun j hj ↦ hf2_not ((plaq_touches_relBoxLink_iff_relBoxPlaq (by omega) hM z₀ _).mp ⟨j, hj⟩)
  have hhol_q2 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 2) = z_star.1 := by
    have h0 := hno_link_q2 0; have h1 := hno_link_q2 1
    have h2 := hno_link_q2 2; have h3 := hno_link_q2 3
    dsimp only [c₁, cubeFacePlaq, plaqEdgeLink] at h0 h1 h2 h3
    change plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (x₁, ⟨(1, 2), by decide⟩) = _
    unfold plaquetteHolonomy4D patchRelBoxLinks
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    dsimp only [W]
    have he0 : ((x₁, (1 : Fin 4)) : Link4D (cube4 M)) = e_ext := rfl
    have he1 : ((shiftSite4D x₁ 1, (2 : Fin 4)) : Link4D (cube4 M)) ≠ e_ext := fun h ↦ by
      have hs : (2 : Fin 4) = 1 := congrArg Prod.snd h
      exact absurd hs (by rintro ⟨⟩)
    have he2 : ((shiftSite4D x₁ 2, (1 : Fin 4)) : Link4D (cube4 M)) ≠ e_ext := by
      intro h
      have hcoord : shiftSite4D x₁ 2 2 = x₁ 2 := congrFun (congrArg Prod.fst h) 2
      unfold shiftSite4D at hcoord
      rw [Function.update_self] at hcoord
      have h10 : (1 : ZMod (cube4 M 2)) = 0 := by
        calc (1 : ZMod (cube4 M 2)) = (x₁ 2 + 1) - x₁ 2 := by ring
          _ = x₁ 2 - x₁ 2 := by rw [hcoord]
          _ = 0 := sub_self _
      have hv := congrArg ZMod.val h10
      have hv1 : ((1 : ZMod (cube4 M 2)).val) = 1 := hval1_M
      rw [hv1, ZMod.val_zero] at hv
      exact one_ne_zero hv
    have he3 : ((x₁, (2 : Fin 4)) : Link4D (cube4 M)) ≠ e_ext := fun h ↦ by
      have hs : (2 : Fin 4) = 1 := congrArg Prod.snd h
      exact absurd hs (by rintro ⟨⟩)
    simp only [he0, ↓reduceIte, he1, he2, he3, inv_one, mul_one]
  -- Extract local lifts `(z_f i, w_f i)` on all 6 faces of `c₁`
  have hface_sf : ∀ i : Fin 6,
      (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U (cubeFacePlaq c₁ i))) <
        δ_lift := by
    intro i
    by_contra hge
    exact hnotLF ⟨cubeFacePlaq c₁ i, Or.inr ⟨c₁, hc₁_in, i, rfl⟩, le_of_not_gt hge⟩
  let w_loc : Plaquette4D (cube4 M) → G_sc := fun p ↦ locLift (π (plaquetteHolonomy4D U p))
  have hface_lift : ∀ i : Fin 6, ∃ z_i : π.ker,
      w_loc (cubeFacePlaq c₁ i) ∈ V₁ ∧
      (d_sc : ℝ) - F_sc.wilsonPlaq (w_loc (cubeFacePlaq c₁ i)) ≤ δ_Z / 4 ∧
      plaquetteHolonomy4D U (cubeFacePlaq c₁ i) = z_i.1 * w_loc (cubeFacePlaq c₁ i) := by
    intro i
    obtain ⟨w', ⟨hw'V₁, hw'def⟩, hw'π⟩ := hW'_of_def _ (hface_sf i)
    have hmem₁ : π (plaquetteHolonomy4D U (cubeFacePlaq c₁ i)) ∈ π '' V₁ := ⟨w', hw'V₁, hw'π⟩
    have hw_eq : w' = w_loc (cubeFacePlaq c₁ i) :=
      ((hloc_props _ hmem₁).2.2.1 w' hw'V₁).mp hw'π
    have hπ_loc : π (w_loc (cubeFacePlaq c₁ i)) =
        π (plaquetteHolonomy4D U (cubeFacePlaq c₁ i)) := (hloc_props _ hmem₁).2.1
    have hker_i : plaquetteHolonomy4D U (cubeFacePlaq c₁ i) *
        (w_loc (cubeFacePlaq c₁ i))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_loc, mul_inv_cancel]
    refine ⟨⟨_, hker_i⟩, ?_, ?_, ?_⟩
    · rw [← hw_eq]; exact hw'V₁
    · rw [← hw_eq]; exact hw'def.le
    · simp only [inv_mul_cancel_right]
  choose z_face hz_face using hface_lift
  -- On face `2`, `U_{q₂} = z_star.1` so `w_loc q₂ = 1` and `z_face 2 = z_star ≠ 1`!
  have hz2_eq : z_face 2 = z_star := by
    have hrel := (hz_face 2).2.2
    rw [hhol_q2] at hrel
    have hw_eq_z : w_loc (cubeFacePlaq c₁ 2) = ((z_face 2)⁻¹ * z_star).1 := by
      calc w_loc (cubeFacePlaq c₁ 2)
          = (z_face 2).1⁻¹ * ((z_face 2).1 * w_loc (cubeFacePlaq c₁ 2)) :=
            (inv_mul_cancel_left _ _).symm
        _ = (z_face 2).1⁻¹ * z_star.1 := by rw [← hrel]
    have hv6 : w_loc (cubeFacePlaq c₁ 2) ∈ V₆ := by
      have hv1 := (hz_face 2).1
      simpa only [mul_one] using
        hprod6 _ hv1 1 h1V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁
    have hm1 : ((z_face 2)⁻¹ * z_star).1 ∈ ({1} : Set G_sc) := by
      rw [← hV₆_ker]
      exact ⟨hw_eq_z ▸ hv6, ((z_face 2)⁻¹ * z_star).2⟩
    have hmul1 : (z_face 2)⁻¹ * z_star = 1 := Subtype.ext (Set.mem_singleton_iff.mp hm1)
    exact (inv_mul_eq_one.mp hmul1)
  -- By 3-cube Bianchi on `c₁`, `z_face` cannot equal `1` on all 5 interior faces `i ≠ 2`!
  have hex_int_ne1 : ∃ i : Fin 6, i ≠ 2 ∧ z_face i ≠ 1 := by
    by_contra hall1
    have hi1 : ∀ i : Fin 6, i ≠ 2 → z_face i = 1 := fun i hi ↦ by
      by_contra hne; exact hall1 ⟨i, hi, hne⟩
    have hbianchi := cube3BianchiProd_eq_one U x₁ 0 1 2
    unfold cube3BianchiProd cube4DTransportedFace at hbianchi
    have ho0 : orientedPlaqHolonomy4D U x₁ 0 1 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 0) := rfl
    have ho1 : orientedPlaqHolonomy4D U (shiftSite4D x₁ 1) 0 2 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 1) := rfl
    have ho2 : orientedPlaqHolonomy4D U x₁ 1 2 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 2) := rfl
    have ho3 : orientedPlaqHolonomy4D U (shiftSite4D x₁ 2) 0 1 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 3) := rfl
    have ho4 : orientedPlaqHolonomy4D U x₁ 0 2 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 4) := rfl
    have ho5 : orientedPlaqHolonomy4D U (shiftSite4D x₁ 0) 1 2 =
      plaquetteHolonomy4D U (cubeFacePlaq c₁ 5) := rfl
    rw [ho0, ho1, ho2, ho3, ho4, ho5] at hbianchi
    have hf0 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 0) = w_loc (cubeFacePlaq c₁ 0) := by
      rw [(hz_face 0).2.2, hi1 0 (by decide), Subgroup.coe_one, one_mul]
    have hf1 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 1) = w_loc (cubeFacePlaq c₁ 1) := by
      rw [(hz_face 1).2.2, hi1 1 (by decide), Subgroup.coe_one, one_mul]
    have hf3 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 3) = w_loc (cubeFacePlaq c₁ 3) := by
      rw [(hz_face 3).2.2, hi1 3 (by decide), Subgroup.coe_one, one_mul]
    have hf4 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 4) = w_loc (cubeFacePlaq c₁ 4) := by
      rw [(hz_face 4).2.2, hi1 4 (by decide), Subgroup.coe_one, one_mul]
    have hf5 : plaquetteHolonomy4D U (cubeFacePlaq c₁ 5) = w_loc (cubeFacePlaq c₁ 5) := by
      rw [(hz_face 5).2.2, hi1 5 (by decide), Subgroup.coe_one, one_mul]
    rw [hf0, hf1, (hz_face 2).2.2, hz2_eq, hf3, hf4, hf5] at hbianchi
    have hzc : ∀ g : G_sc, g * z_star.1 = z_star.1 * g :=
      Subgroup.mem_center_iff.mp (hcent z_star.2)
    let P_six : G_sc :=
      w_loc (cubeFacePlaq c₁ 0) *
      (U (x₁, 1) * w_loc (cubeFacePlaq c₁ 1) * (U (x₁, 1))⁻¹) *
      w_loc (cubeFacePlaq c₁ 2) *
      (U (x₁, 2) * (w_loc (cubeFacePlaq c₁ 3))⁻¹ * (U (x₁, 2))⁻¹) *
      (w_loc (cubeFacePlaq c₁ 4))⁻¹ *
      (U (x₁, 0) * (w_loc (cubeFacePlaq c₁ 5))⁻¹ * (U (x₁, 0))⁻¹)
    have hpull_z : w_loc (cubeFacePlaq c₁ 0) *
        (U (x₁, 1) * w_loc (cubeFacePlaq c₁ 1) * (U (x₁, 1))⁻¹) *
        (z_star.1 * w_loc (cubeFacePlaq c₁ 2)) *
        (U (x₁, 2) * (w_loc (cubeFacePlaq c₁ 3))⁻¹ * (U (x₁, 2))⁻¹) *
        (w_loc (cubeFacePlaq c₁ 4))⁻¹ *
        (U (x₁, 0) * (w_loc (cubeFacePlaq c₁ 5))⁻¹ * (U (x₁, 0))⁻¹) =
        z_star.1 * P_six := by
      dsimp only [P_six]
      calc _ = (w_loc (cubeFacePlaq c₁ 0) *
            (U (x₁, 1) * w_loc (cubeFacePlaq c₁ 1) * (U (x₁, 1))⁻¹) * z_star.1) *
            w_loc (cubeFacePlaq c₁ 2) *
            (U (x₁, 2) * (w_loc (cubeFacePlaq c₁ 3))⁻¹ * (U (x₁, 2))⁻¹) *
            (w_loc (cubeFacePlaq c₁ 4))⁻¹ *
            (U (x₁, 0) * (w_loc (cubeFacePlaq c₁ 5))⁻¹ * (U (x₁, 0))⁻¹) := by
              simp only [mul_assoc]
        _ = _ := by rw [hzc _]; simp only [mul_assoc]
    rw [hpull_z] at hbianchi
    have hP_V₆ : P_six ∈ V₆ :=
      hprod6 _ (hz_face 0).1
        _ (hV₁_conj (U (x₁, 1)) (hz_face 1).1)
        _ (hz_face 2).1
        _ (hV₁_conj (U (x₁, 2)) (hV₁_symm _ (hz_face 3).1))
        _ (hV₁_symm _ (hz_face 4).1)
        _ (hV₁_conj (U (x₁, 0)) (hV₁_symm _ (hz_face 5).1))
    have hP_eq : P_six = (z_star⁻¹).1 := inv_eq_of_mul_eq_one_right hbianchi |>.symm
    have hm1 : (z_star⁻¹).1 ∈ ({1} : Set G_sc) := by
      rw [← hV₆_ker]
      exact ⟨hP_eq ▸ hP_V₆, (z_star⁻¹).2⟩
    exact hz_ne1 (inv_eq_one.mp (Subtype.ext (Set.mem_singleton_iff.mp hm1)))
  obtain ⟨i₀, hi₀_ne2, hzi₀_ne1⟩ := hex_int_ne1
  let p₀ : Plaquette4D (cube4 M) := cubeFacePlaq c₁ i₀
  have hp₀_mem : p₀ ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hf_in i₀ hi₀_ne2⟩
  have hp₀_le : sheetWeight F_sc π α (plaquetteHolonomy4D U p₀) ≤
      Real.exp (-(α * (δ_Z / 2))) := by
    have hd := hz_face i₀
    have harg : plaquetteHolonomy4D U p₀ = ((z_face i₀)⁻¹).1⁻¹ * w_loc p₀ := by
      dsimp only [p₀]
      rw [hd.2.2, Subgroup.coe_inv, inv_inv]
    rw [harg]
    exact hsupp_Z hα (w_loc p₀) hd.2.1 (z_face i₀)⁻¹ (inv_ne_one.mpr hzi₀_ne1)
  have hrest_le1 : (∏ p ∈ (Finset.univ.filter (relBoxPlaqPred M L z₀)).erase p₀,
      sheetWeight F_sc π α (plaquetteHolonomy4D U p)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p _ ↦ (hsw_pos α _).1.le) fun p _ ↦ ?_
    have hpou := hsw_pou α (plaquetteHolonomy4D U p)
    have hle := Finset.single_le_sum
      (fun z _ ↦ (hsw_pos α (z.1⁻¹ * plaquetteHolonomy4D U p)).1.le)
      (Finset.mem_univ (1 : π.ker))
    simpa only [Subgroup.coe_one, inv_one, one_mul, hpou] using hle
  rw [← Finset.mul_prod_erase (Finset.univ.filter (relBoxPlaqPred M L z₀)) _ hp₀_mem]
  calc sheetWeight F_sc π α (plaquetteHolonomy4D U p₀) *
          ∏ p ∈ (Finset.univ.filter (relBoxPlaqPred M L z₀)).erase p₀,
            sheetWeight F_sc π α (plaquetteHolonomy4D U p)
      ≤ Real.exp (-(α * (δ_Z / 2))) * 1 :=
        mul_le_mul hp₀_le hrest_le1
          (Finset.prod_nonneg fun _ _ ↦ (hsw_pos α _).1.le) (Real.exp_pos _).le
    _ = Real.exp (-(α * (δ_Z / 2))) := mul_one _

/-- **`QSIB2a-2` (`relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le` — zero open
    hypotheses):**
    Whenever exterior configuration `W` is cover-small-field on exterior faces of
    `relBoxCubePred M L z₀` (`∀ c ∈ relBoxCubePred, ∀ i, ¬ relBoxPlaqPred (cubeFacePlaq c i) →
    d_sc - F_sc.wilsonPlaq(W_{cubeFacePlaq c i}) < δ_sc`), `relBoxCondProbLF ... W ≤
    relBoxQuotientCondProbLF ... W` and the relative-box conditional expectation bound holds purely
    in terms of `relBoxQuotientCondProbLF`. -/
theorem relBoxCondExpect_quotient_sub_sheetTamed_of_bdryAligned_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
        ∀ (z₀ : Site4D (cube4 M)) {β α : ℝ}, 0 < β → 0 ≤ α →
        ∀ {Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous Φ_sc →
          (∀ (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
            Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U) →
          ∀ {B_Φ : ℝ}, 0 ≤ B_Φ → (∀ U, |Φ_sc U| ≤ B_Φ) →
          ∀ (W : Link4D (cube4 M) → G_sc),
            (∀ (c : Cube4D (cube4 M)), relBoxCubePred M L z₀ c → ∀ (i : Fin 6),
              ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) →
                (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D W (cubeFacePlaq c i)) <
                  δ_sc) →
            |relBoxCondExpect G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L z₀ Φ_sc W -
              relBoxCondExpect G_sc
                (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β M L z₀ Φ_sc W| ≤
              4 * B_Φ *
                (relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ W +
                  6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
                    Real.exp (-(α * (δ_Z / 2)))) := by
  obtain ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, hbase⟩ :=
    relBoxCondExpect_quotient_sub_sheetTamed_le L_grp F_sc π_G hπG_cont
      π hπ_cont hπ_surj hcent hcompat
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, ?_⟩
  intro M L iM hL hM z₀ β α hβ hα Φ_sc hΦ_cont hΦ_inv B_Φ hB_Φ hΦ_le W hW_bdry
  have : NeZero M := iM
  have h1 := hbase hL hM z₀ hβ hα hΦ_cont hΦ_inv hB_Φ hΦ_le W
  -- Subset `relBoxLargeFieldSet ... W ⊆ relBoxQuotientLFSet ... W` under `hW_bdry`
  have hsub : relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W ⊆
      relBoxQuotientLFSet L_grp π δ_lift M L z₀ W := by
    intro u_in hu
    rcases hu with ⟨c, hc, i, hnp, hdef⟩ | ⟨p, hp, hdef⟩
    · have hc_pred : relBoxCubePred M L z₀ c := (Finset.mem_filter.mp hc).2
      have hno_link : ∀ j : Fin 4,
          ¬ relBoxLinkPred M L z₀ (plaqEdgeLink (cubeFacePlaq c i) j) :=
        fun j hj ↦ hnp ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ _).mp ⟨j, hj⟩)
      have hhol_eq : plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i) =
          plaquetteHolonomy4D W (cubeFacePlaq c i) := by
        have h0 := hno_link 0; have h1' := hno_link 1
        have h2 := hno_link 2; have h3 := hno_link 3
        dsimp only [plaqEdgeLink] at h0 h1' h2 h3
        unfold plaquetteHolonomy4D patchRelBoxLinks
        simp only [h0, h1', h2, h3, ↓reduceDIte]
      rw [hhol_eq] at hdef
      exact absurd (hW_bdry c hc_pred i hnp) (not_lt_of_ge hdef)
    · exact ⟨p, Or.inl (Finset.mem_filter.mp hp).2, hdef⟩
  have hprob_le : relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ≤
      relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ W := by
    let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
    have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
    have hpatch_c := continuous_patchRelBoxLinks M L z₀ W
    have hB_c := (continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β).comp hpatch_c
    have hprob : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
      unfold relBoxHaar; infer_instance
    obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_c.continuousOn
    have hint_B : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W))
        (relBoxHaar G_sc M L z₀) :=
      Integrable.of_bound hB_c.aestronglyMeasurable
        (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_max W))
        (Eventually.of_forall fun u_in ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hu_max (Set.mem_univ u_in))
    have hS_q_meas : MeasurableSet (relBoxQuotientLFSet L_grp π δ_lift M L z₀ W) :=
      ((isClosed_relBoxQuotientGlobalLFSet L_grp π hπ_cont δ_lift M L z₀).preimage
        hpatch_c).measurableSet
    have hden_nn : 0 ≤ relBoxCondPartition G_sc s_pull β M L z₀ W :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    unfold relBoxCondProbLF relBoxQuotientCondProbLF
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set hint_B.integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall hsub)) hden_nn
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hprob_le le_rfl) (by positivity))

/-- **`QSIB2b` (`evenTorus_relBoxQuotientCondProbLF_expect_le` — zero open hypotheses):**
    Across **all** `20` Cartan–quotient simple Lie group families `(G, L_grp)`, there exists
    `0 < C_rate` depending only on `(G, L_grp)` such that:
    1. On every even-side 4-torus `cube4 (2 * n_half)` (`[NeZero n_half]`), every `L : ℕ`,
       `z₀ : Site4D (cube4 (2 * n_half))`, `δ_lift : ℝ`, and `1 ≤ β`:
       `ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n_half))
         (relBoxQuotientCondProbLF L_grp π_G π δ_lift β (2 * n_half) L z₀) ≤
         (24 * (L + 1) ^ 4 : ℝ) * C_rate * β ^ (8 * simpleLieDim L_grp) *
           Real.exp (-(β * δ_lift))`;
    2. For every `0 < δ_lift`, fixed `L : ℕ`, `2 * oneLoopBetaSlope4D G L_grp ≤ β_cross`,
       `-oneLoopBetaSlope4D G L_grp ≤ δβ m`, and `δβ → 0`, that upper bound tends to **`0`** as
       `m → ∞` along `β_m := twoLoopBetaSchedule G L_grp β_cross δβ m`. -/
theorem evenTorus_relBoxQuotientCondProbLF_expect_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u)) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      (∀ (n_half : ℕ) [NeZero n_half] (L : ℕ)
        (z₀ : Site4D (cube4 (2 * n_half))) (δ_lift : ℝ) {β : ℝ}, 1 ≤ β →
        have : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
        ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * n_half))
          (relBoxQuotientCondProbLF L_grp π_G π δ_lift β (2 * n_half) L z₀) ≤
          ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_rate *
            β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift))) ∧
      (∀ {δ_lift : ℝ}, 0 < δ_lift → ∀ (L : ℕ)
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L_grp ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L_grp ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        Tendsto (fun m : ℕ ↦
          let β_m := twoLoopBetaSchedule G L_grp β_cross δβ m
          ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_rate *
            β_m ^ (8 * simpleLieDim L_grp) * Real.exp (-(β_m * δ_lift)))
          atTop (𝓝 0)) := by
  have _ := hπG_surj
  obtain ⟨C_rate, hC_pos, hsl2⟩ := simple_lie_plaquette_largeField_evenBox L_grp
  refine ⟨C_rate, hC_pos, ?_, ?_⟩
  · intro n_half iNh L z₀ δ_lift β hβ _h2n
    classical
    let M := 2 * n_half
    have : NeZero M := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
    have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
    have : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
      unfold relBoxHaar; infer_instance
    let S_sc := relBoxQuotientGlobalLFSet L_grp π δ_lift M L z₀
    have hS_sc_cl : IsClosed S_sc :=
      isClosed_relBoxQuotientGlobalLFSet L_grp π hπ_cont δ_lift M L z₀
    -- Step A: Fubini conditional tower on `(relBoxHaar, μ_out)`
    let P := relBoxLinkPred M L z₀
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G_sc) P
    let μ_in : Measure (Subtype P → G_sc) := relBoxHaar G_sc M L z₀
    let μ_out : Measure ({e // ¬ P e} → G_sc) := Measure.pi (fun _ ↦ probHaar G_sc)
    have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
    have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G_sc (cube4 M)) := by
      have h := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Link4D (cube4 M) ↦ probHaar G_sc) P
      simpa only [linkHaar4D, μ_in, relBoxHaar, μ_out, me] using h.symm
    let liftOut : ({e // ¬ P e} → G_sc) → (Link4D (cube4 M) → G_sc) :=
      fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
    have hme_patch : ∀ (u_in : Subtype P → G_sc) (w_out : {e // ¬ P e} → G_sc),
        me.symm (u_in, w_out) = patchRelBoxLinks M L z₀ u_in (liftOut w_out) := by
      intro u_in w_out; funext e
      by_cases he : P e <;>
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          patchRelBoxLinks, liftOut, P, he]
    have hsymm_cont : Continuous me.symm :=
      continuous_pi fun e ↦ by
        by_cases he : P e
        · have h1 : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦ me.symm p e) =
              fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ by
            simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
          rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
        · have h2 : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦ me.symm p e) =
              fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ by
            simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
          rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e // ¬ P e})).comp continuous_snd
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
    obtain ⟨p_max, _, hp_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (hB_cont.comp hsymm_cont).continuousOn
    set B_max := wilsonBoltzmann4D s_pull β (me.symm p_max)
    have hB_le : ∀ p, wilsonBoltzmann4D s_pull β (me.symm p) ≤ B_max :=
      fun p ↦ hp_max (Set.mem_univ p)
    have hden_pos : ∀ W : Link4D (cube4 M) → G_sc,
        0 < relBoxCondPartition G_sc s_pull β M L z₀ W := fun W ↦ by
      have hp_c : Continuous (fun u_in : Subtype P → G_sc ↦
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) :=
        hB_cont.comp (continuous_patchRelBoxLinks M L z₀ W)
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_c.continuousOn
      obtain ⟨u₁, _, hu₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
      have hint : Integrable (fun u_in ↦
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) μ_in :=
        Integrable.of_bound hp_c.aestronglyMeasurable
          (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u₁ W))
          (Eventually.of_forall fun u ↦ by
            have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u W) :=
              Real.exp_pos _
            rw [Real.norm_eq_abs, abs_of_pos hw_pos]
            exact hu₁ (Set.mem_univ u))
      have hle := integral_mono (integrable_const _) hint
        (fun u ↦ isMinOn_iff.mp hu₀ u (Set.mem_univ u))
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (Real.exp_pos _) hle
    have hbounds : ∀ W,
        0 ≤ relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ W ∧
          relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ W ≤ 1 := fun W ↦ by
      have hpos := hden_pos W
      have hp_c : Continuous (fun u_in : Subtype P → G_sc ↦
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) :=
        hB_cont.comp (continuous_patchRelBoxLinks M L z₀ W)
      obtain ⟨u₁, _, hu₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
      have hint : Integrable (fun u_in ↦
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) μ_in :=
        Integrable.of_bound hp_c.aestronglyMeasurable
          (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u₁ W))
          (Eventually.of_forall fun u ↦ by
            have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u W) :=
              Real.exp_pos _
            rw [Real.norm_eq_abs, abs_of_pos hw_pos]
            exact hu₁ (Set.mem_univ u))
      unfold relBoxQuotientCondProbLF
      exact ⟨div_nonneg (setIntegral_nonneg
          (hS_sc_cl.preimage (continuous_patchRelBoxLinks M L z₀ W)).measurableSet
          (fun _ _ ↦ (Real.exp_pos _).le)) hpos.le,
        (div_le_one hpos).mpr (setIntegral_le_integral hint
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))⟩
    have hlft_cont : Continuous liftOut :=
      hsymm_cont.comp (continuous_const.prodMk continuous_id)
    let f_ind1 : (Subtype P → G_sc) → ({e // ¬ P e} → G_sc) → ℝ :=
      fun v_in w_out ↦
        Set.indicator (me.symm ⁻¹' S_sc)
          (fun q ↦ wilsonBoltzmann4D s_pull β (me.symm q)) (v_in, w_out)
    have hf_ind1_sm : StronglyMeasurable (Function.uncurry f_ind1) := by
      have heq : Function.uncurry f_ind1 =
          Set.indicator (me.symm ⁻¹' S_sc)
            (fun q ↦ wilsonBoltzmann4D s_pull β (me.symm q)) := funext fun ⟨_, _⟩ ↦ rfl
      rw [heq]
      exact ((hB_cont.comp hsymm_cont).stronglyMeasurable).indicator
        (hS_sc_cl.preimage hsymm_cont).measurableSet
    have hden_sm : StronglyMeasurable
        (fun w_out ↦ relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) :=
      ((continuous_relBoxCondExpect G_sc hs_pull β M L z₀
        (continuous_const :
          Continuous fun _ : Link4D (cube4 M) → G_sc ↦ (1 : ℝ))).1.comp
            hlft_cont).stronglyMeasurable
    have hquot_sm : StronglyMeasurable
        (((fun w_out : {e // ¬ P e} → G_sc ↦
            (∫ v_in : Subtype P → G_sc, f_ind1 v_in w_out ∂μ_in) /
              relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) ∘
          Prod.snd) : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) → ℝ) :=
      (hf_ind1_sm.integral_prod_left.div hden_sm).comp_measurable continuous_snd.measurable
    have hprob_meas : StronglyMeasurable
        (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
          relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm p)) := by
      have hp_fn : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
            relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm p)) =
          ((fun w_out : {e // ¬ P e} → G_sc ↦
            (∫ v_in : Subtype P → G_sc, f_ind1 v_in w_out ∂μ_in) /
              relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) ∘ Prod.snd) := by
        funext p
        dsimp only [Function.comp_def]
        have hp_eq : ∀ v_in : Subtype P → G_sc,
            patchRelBoxLinks M L z₀ v_in (me.symm p) =
              patchRelBoxLinks M L z₀ v_in (liftOut p.2) := by
          intro v_in; funext e
          by_cases he : relBoxLinkPred M L z₀ e
          · simp only [patchRelBoxLinks, he, ↓reduceDIte]
          · rw [← Prod.eta p, hme_patch p.1 p.2]
            simp only [patchRelBoxLinks, he, ↓reduceDIte]
        have hset_eq : relBoxQuotientLFSet L_grp π δ_lift M L z₀ (me.symm p) =
            relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut p.2) := by
          ext v_in
          change patchRelBoxLinks M L z₀ v_in (me.symm p) ∈ S_sc ↔
            patchRelBoxLinks M L z₀ v_in (liftOut p.2) ∈ S_sc
          rw [hp_eq v_in]
        unfold relBoxQuotientCondProbLF relBoxCondPartition
        rw [hset_eq]
        simp_rw [hp_eq]
        congr 1
        have hind_eq : (fun v_in : Subtype P → G_sc ↦ f_ind1 v_in p.2) =
            Set.indicator (relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut p.2))
              (fun v_in ↦ wilsonBoltzmann4D s_pull β
                (patchRelBoxLinks M L z₀ v_in (liftOut p.2))) := by
          funext v_in
          by_cases hv : v_in ∈ relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut p.2)
          · have hv' : (v_in, p.2) ∈ me.symm ⁻¹' S_sc := by
              change me.symm (v_in, p.2) ∈ S_sc; rw [hme_patch v_in p.2]; exact hv
            simp only [f_ind1, Set.indicator_of_mem hv', Set.indicator_of_mem hv,
              hme_patch v_in p.2]
          · have hv' : (v_in, p.2) ∉ me.symm ⁻¹' S_sc := fun h ↦ hv (by
              change patchRelBoxLinks M L z₀ v_in (liftOut p.2) ∈ S_sc
              rw [← hme_patch v_in p.2]; exact h)
            simp only [f_ind1, Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
        have hmeas_lf : MeasurableSet
            (relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut p.2)) :=
          (hS_sc_cl.preimage (continuous_patchRelBoxLinks M L z₀ (liftOut p.2))).measurableSet
        exact (MeasureTheory.integral_indicator hmeas_lf).symm.trans
          (congrArg (fun g ↦ ∫ v_in, g v_in ∂μ_in) hind_eq.symm)
      rw [hp_fn]; exact hquot_sm
    have hFub_eq : ymExpect4D G_sc s_pull β (cube4 M)
        (relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀) =
        ymExpect4D G_sc s_pull β (cube4 M) (S_sc.indicator (fun _ ↦ (1 : ℝ))) := by
      unfold ymExpect4D
      congr 1
      rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
        me.symm.measurableEmbedding.integral_map]
      have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s_pull β (me.symm p) *
          relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm p))
          (μ_in.prod μ_out) := by
        refine Integrable.of_bound
          (((hB_cont.comp hsymm_cont).stronglyMeasurable.mul hprob_meas).aestronglyMeasurable)
          B_max (Eventually.of_forall fun p ↦ ?_)
        have hb := hbounds (me.symm p)
        have hw_pos : 0 < wilsonBoltzmann4D s_pull β (me.symm p) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
        exact (mul_le_mul_of_nonneg_left hb.2 hw_pos.le).trans
          (by rw [mul_one]; exact hB_le p)
      have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s_pull β (me.symm p) *
          S_sc.indicator (fun _ ↦ (1 : ℝ)) (me.symm p)) (μ_in.prod μ_out) := by
        have hsm := ((stronglyMeasurable_const :
          StronglyMeasurable (fun _ : Link4D (cube4 M) → G_sc ↦ (1 : ℝ))).indicator
          hS_sc_cl.measurableSet).comp_measurable hsymm_cont.measurable
        refine Integrable.of_bound
          (((hB_cont.comp hsymm_cont).stronglyMeasurable.mul hsm).aestronglyMeasurable)
          B_max (Eventually.of_forall fun p ↦ ?_)
        have hw_pos : 0 < wilsonBoltzmann4D s_pull β (me.symm p) := Real.exp_pos _
        by_cases hp : me.symm p ∈ S_sc
        · simp only [Set.indicator_of_mem hp, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hB_le p
        · simp only [Set.indicator_of_notMem hp, mul_zero, norm_zero]
          exact hw_pos.le.trans (hB_le p)
      rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
      refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
      dsimp only
      have hP_indep : ∀ u_in : Subtype P → G_sc,
          relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm (u_in, w_out)) =
            relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (liftOut w_out) := by
        intro u_in
        have hp_eq : ∀ v_in : Subtype P → G_sc,
            patchRelBoxLinks M L z₀ v_in (me.symm (u_in, w_out)) =
              patchRelBoxLinks M L z₀ v_in (liftOut w_out) := by
          intro v_in; funext e
          by_cases he : relBoxLinkPred M L z₀ e
          · simp only [patchRelBoxLinks, he, ↓reduceDIte]
          · rw [hme_patch]; simp only [patchRelBoxLinks, he, ↓reduceDIte]
        have hset_eq : relBoxQuotientLFSet L_grp π δ_lift M L z₀ (me.symm (u_in, w_out)) =
            relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut w_out) := by
          ext v_in
          change patchRelBoxLinks M L z₀ v_in (me.symm (u_in, w_out)) ∈ S_sc ↔
            patchRelBoxLinks M L z₀ v_in (liftOut w_out) ∈ S_sc
          rw [hp_eq v_in]
        unfold relBoxQuotientCondProbLF relBoxCondPartition
        rw [hset_eq]; simp_rw [hp_eq]
      have hlhs : (∫ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
            relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm (u_in, w_out)) ∂μ_in) =
          ∫ u_in in relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut w_out),
            wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
        have hpt : ∀ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
              relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (me.symm (u_in, w_out)) =
            relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀ (liftOut w_out) *
              wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) :=
          fun u_in ↦ by rw [hP_indep u_in, hme_patch u_in w_out, mul_comm]
        simp_rw [hpt, integral_const_mul]
        unfold relBoxQuotientCondProbLF
        exact div_mul_cancel₀ _ (hden_pos (liftOut w_out)).ne'
      have hrhs : (∫ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
            S_sc.indicator (fun _ ↦ (1 : ℝ)) (me.symm (u_in, w_out)) ∂μ_in) =
          ∫ u_in in relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut w_out),
            wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
        have hind : (fun u_in : Subtype P → G_sc ↦
              wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
                S_sc.indicator (fun _ ↦ (1 : ℝ)) (me.symm (u_in, w_out))) =
            Set.indicator (relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut w_out))
              (fun u_in ↦
                wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out))) := by
          funext u_in; rw [hme_patch u_in w_out]
          by_cases hu : u_in ∈ relBoxQuotientLFSet L_grp π δ_lift M L z₀ (liftOut w_out)
          · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∈ S_sc := hu
            simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hu, mul_one]
          · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∉ S_sc := hu
            simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]
        rw [hind]
        exact MeasureTheory.integral_indicator
          (hS_sc_cl.preimage (continuous_patchRelBoxLinks M L z₀ (liftOut w_out))).measurableSet
      exact hlhs.trans hrhs.symm
    -- Step B: Push forward `S_sc.indicator 1` from `G_sc` to `G` via `hπG_haar`
    rw [hFub_eq]
    let mapG : (Link4D (cube4 M) → G_sc) → (Link4D (cube4 M) → G) :=
      fun U e ↦ π_G (U e)
    have hmapG_cont : Continuous mapG :=
      continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)
    have hmpG : MeasurePreserving mapG
        (linkHaar4D G_sc (cube4 M)) (linkHaar4D G (cube4 M)) := by
      unfold linkHaar4D
      exact MeasureTheory.measurePreserving_pi
        (fun _ : Link4D (cube4 M) ↦ probHaar G_sc)
        (fun _ : Link4D (cube4 M) ↦ probHaar G)
        (fun _ ↦ ⟨hπG_cont.measurable, hπG_haar⟩)
    let E_p : Plaquette4D (cube4 M) → Set (Link4D (cube4 M) → G) :=
      fun p ↦ {V | δ_lift ≤ (L_grp.repDim : ℝ) -
        L_grp.carrier.wilsonPlaq (plaquetteHolonomy4D V p)}
    have hEp_cl : ∀ p, IsClosed (E_p p) := fun p ↦
      isClosed_le continuous_const (continuous_const.sub
        (L_grp.carrier.continuous_wilsonPlaq.comp (continuous_plaquetteHolonomy4D G p)))
    let S_G : Set (Link4D (cube4 M) → G) :=
      {V | ∃ p : Plaquette4D (cube4 M), relBoxClosurePlaqPred M L z₀ p ∧ V ∈ E_p p}
    have hSG_cl : IsClosed S_G := by
      have heq : S_G = ⋃ p : Plaquette4D (cube4 M),
          if relBoxClosurePlaqPred M L z₀ p then E_p p else ∅ := by
        ext V; simp only [S_G, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨p, hp, hv⟩; refine ⟨p, ?_⟩; simp only [hp, ↓reduceIte]; exact hv
        · rintro ⟨p, hm⟩
          by_cases hp : relBoxClosurePlaqPred M L z₀ p
          · simp only [hp, ↓reduceIte] at hm; exact ⟨p, hp, hm⟩
          · simp only [hp, ↓reduceIte] at hm; cases hm
      rw [heq]
      refine isClosed_iUnion_of_finite fun p ↦ ?_
      split_ifs
      · exact hEp_cl p
      · exact isClosed_empty
    have hpre_eq : S_sc = mapG ⁻¹' S_G := by
      ext U
      simp only [S_sc, relBoxQuotientGlobalLFSet, S_G, E_p, Set.mem_preimage, Set.mem_ofPred_eq]
      refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
      have hhol : π (plaquetteHolonomy4D U p) =
          carrierOnto L_grp (plaquetteHolonomy4D (mapG U) p) := by
        unfold plaquetteHolonomy4D
        simp only [map_mul, map_inv, hcompat, mapG]
      rw [hhol, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
    have hpull_ind : ymExpect4D G_sc s_pull β (cube4 M) (S_sc.indicator (fun _ ↦ (1 : ℝ))) =
        ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) (S_G.indicator (fun _ ↦ (1 : ℝ))) := by
      have hBG_cont := continuous_wilsonBoltzmann4D G (N := cube4 M)
        L_grp.carrier.continuous_wilsonPlaq β
      obtain ⟨v_max, _, hv_max⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty hBG_cont.continuousOn
      have hintG : Integrable
          (fun V ↦ wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
            S_G.indicator (fun _ ↦ (1 : ℝ)) V) (linkHaar4D G (cube4 M)) := by
        refine Integrable.of_bound
          ((hBG_cont.stronglyMeasurable.mul
            (stronglyMeasurable_const.indicator hSG_cl.measurableSet)).aestronglyMeasurable)
          (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β v_max)
          (Eventually.of_forall fun V ↦ ?_)
        have hw_pos : 0 < wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V := Real.exp_pos _
        by_cases hV : V ∈ S_G
        · simp only [Set.indicator_of_mem hV, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
          exact hv_max (Set.mem_univ V)
        · simp only [Set.indicator_of_notMem hV, mul_zero, norm_zero]
          exact hw_pos.le.trans (hv_max (Set.mem_univ V))
      have hboltz_map : ∀ U, wilsonBoltzmann4D s_pull β U =
          wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β (mapG U) := fun U ↦ by
        unfold wilsonBoltzmann4D wilsonAction4D
        congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [s_pull, Function.comp_apply, mapG]
        congr 1; unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
      have hnum_map := integral_map hmpG.measurable.aemeasurable
        (f := fun V ↦ wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
          S_G.indicator (fun _ ↦ (1 : ℝ)) V)
        (by rw [hmpG.map_eq]; exact hintG.aestronglyMeasurable)
      rw [hmpG.map_eq] at hnum_map
      have hden_map := integral_map hmpG.measurable.aemeasurable
        (f := wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β)
        (by rw [hmpG.map_eq]; exact hBG_cont.aestronglyMeasurable)
      rw [hmpG.map_eq] at hden_map
      unfold ymExpect4D wilsonPartition4D
      rw [hnum_map, hden_map]
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
        dsimp only
        rw [hpre_eq, hboltz_map U]
        by_cases hU : mapG U ∈ S_G
        · have hU' : U ∈ mapG ⁻¹' S_G := hU
          simp only [Set.indicator_of_mem hU, Set.indicator_of_mem hU']
        · have hU' : U ∉ mapG ⁻¹' S_G := hU
          simp only [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU']
      · exact integral_congr_ae (Eventually.of_forall fun U ↦ hboltz_map U)
    rw [hpull_ind]
    -- Step C: Union bound over `Finset.univ.filter (relBoxClosurePlaqPred M L z₀)` + `SL2b`
    let P_cl := Finset.univ.filter (relBoxClosurePlaqPred M L z₀)
    have hBG_cont := continuous_wilsonBoltzmann4D G (N := cube4 M)
      L_grp.carrier.continuous_wilsonPlaq β
    obtain ⟨v_max, _, hv_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hBG_cont.continuousOn
    have hint_Ep : ∀ p : Plaquette4D (cube4 M),
        Integrable ((E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β))
          (linkHaar4D G (cube4 M)) := fun p ↦ by
      refine Integrable.of_bound
        ((hBG_cont.stronglyMeasurable.indicator (hEp_cl p).measurableSet).aestronglyMeasurable)
        (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β v_max)
        (Eventually.of_forall fun V ↦ ?_)
      have hw_pos : 0 < wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V := Real.exp_pos _
      by_cases hV : V ∈ E_p p
      · simp only [Set.indicator_of_mem hV, Real.norm_eq_abs, abs_of_pos hw_pos]
        exact hv_max (Set.mem_univ V)
      · simp only [Set.indicator_of_notMem hV, norm_zero]
        exact hw_pos.le.trans (hv_max (Set.mem_univ V))
    have hint_SG : Integrable
        (fun V ↦ wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
          S_G.indicator (fun _ ↦ (1 : ℝ)) V) (linkHaar4D G (cube4 M)) := by
      have heq : (fun V ↦ wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
            S_G.indicator (fun _ ↦ (1 : ℝ)) V) =
          S_G.indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) := by
        funext V; by_cases hV : V ∈ S_G <;> simp [hV]
      rw [heq]
      refine Integrable.of_bound
        ((hBG_cont.stronglyMeasurable.indicator hSG_cl.measurableSet).aestronglyMeasurable)
        (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β v_max)
        (Eventually.of_forall fun V ↦ ?_)
      have hw_pos : 0 < wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V := Real.exp_pos _
      by_cases hV : V ∈ S_G
      · simp only [Set.indicator_of_mem hV, Real.norm_eq_abs, abs_of_pos hw_pos]
        exact hv_max (Set.mem_univ V)
      · simp only [Set.indicator_of_notMem hV, norm_zero]
        exact hw_pos.le.trans (hv_max (Set.mem_univ V))
    have hpt_union : ∀ V : Link4D (cube4 M) → G,
        wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
          S_G.indicator (fun _ ↦ (1 : ℝ)) V ≤
        ∑ p ∈ P_cl, (E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) V := by
      intro V
      have hsum_nn : 0 ≤ ∑ p ∈ P_cl,
          (E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) V :=
        Finset.sum_nonneg fun p _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) V
      by_cases hV : V ∈ S_G
      · rw [Set.indicator_of_mem hV, mul_one]
        obtain ⟨p₀, hp₀_cl, hp₀_E⟩ := hV
        have hp₀_mem : p₀ ∈ P_cl := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_cl⟩
        let g_ind : Plaquette4D (cube4 M) → ℝ :=
          fun p ↦ (E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) V
        have hnn_ind : ∀ p ∈ P_cl, 0 ≤ g_ind p := fun p _ ↦
          Set.indicator_nonneg
            (fun _ _ ↦ by unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le) V
        have hsingle : g_ind p₀ ≤ ∑ p ∈ P_cl, g_ind p :=
          Finset.single_le_sum hnn_ind hp₀_mem
        simpa only [g_ind, Set.indicator_of_mem hp₀_E] using hsingle
      · rw [Set.indicator_of_notMem hV, mul_zero]
        exact hsum_nn
    have hZ_pos : 0 < wilsonPartition4D G L_grp.carrier.wilsonPlaq β (cube4 M) :=
      wilsonPartition4D_pos G L_grp.carrier.continuous_wilsonPlaq β (cube4 M)
    have hunion_prob : ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
          (S_G.indicator (fun _ ↦ (1 : ℝ))) ≤
        ∑ p ∈ P_cl, wilsonProb4D G L_grp.carrier.wilsonPlaq β (cube4 M) (E_p p) := by
      unfold ymExpect4D wilsonProb4D
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      calc (∫ V, wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β V *
              S_G.indicator (fun _ ↦ (1 : ℝ)) V ∂(linkHaar4D G (cube4 M)))
          ≤ ∫ V, (∑ p ∈ P_cl,
              (E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) V)
              ∂(linkHaar4D G (cube4 M)) :=
            integral_mono hint_SG
              (integrable_finsetSum P_cl fun p _ ↦ hint_Ep p) hpt_union
        _ = ∑ p ∈ P_cl, ∫ V,
              (E_p p).indicator (wilsonBoltzmann4D L_grp.carrier.wilsonPlaq β) V
              ∂(linkHaar4D G (cube4 M)) :=
            MeasureTheory.integral_finsetSum P_cl fun p _ ↦ hint_Ep p
    have hcard_le : (P_cl.card : ℝ) ≤ ((24 * (L + 1) ^ 4 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_relBoxClosurePlaqPred_le M L z₀).2
    calc ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) (S_G.indicator (fun _ ↦ (1 : ℝ)))
        ≤ ∑ p ∈ P_cl, wilsonProb4D G L_grp.carrier.wilsonPlaq β (cube4 M) (E_p p) := hunion_prob
      _ ≤ ∑ _p ∈ P_cl,
            C_rate * β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift)) :=
          Finset.sum_le_sum fun p _ ↦
            hsl2 (fun _ ↦ n_half) (fun _ ↦ rfl) hβ p δ_lift
      _ = (P_cl.card : ℝ) *
            (C_rate * β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_rate *
            β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift)) := by
          have hr_nn : 0 ≤ C_rate * β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift)) := by
            have hβ0 : 0 ≤ β := by linarith
            positivity
          calc (P_cl.card : ℝ) *
                (C_rate * β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift)))
              ≤ ((24 * (L + 1) ^ 4 : ℕ) : ℝ) *
                (C_rate * β ^ (8 * simpleLieDim L_grp) * Real.exp (-(β * δ_lift))) :=
                mul_le_mul_of_nonneg_right hcard_le hr_nn
            _ = _ := by ring
  · intro δ_lift hδ_pos L β_cross hβc δβ hδ_lo _hδ_zero
    let d_pow : ℕ := 8 * simpleLieDim L_grp
    have hβ_top : Tendsto (twoLoopBetaSchedule G L_grp β_cross δβ) atTop atTop :=
      (twoLoopBetaSchedule_pos_and_tendsto_atTop G L_grp hβc hδ_lo).2.2
    -- `x^d * exp(-(x * δ_lift)) = δ_lift^{-d} * ((x * δ_lift)^d * exp(-(x * δ_lift))) → 0`
    have hexp_decay : Tendsto
        (fun x : ℝ ↦ x ^ d_pow * Real.exp (-(x * δ_lift))) atTop (𝓝 0) := by
      have hmul_top : Tendsto (fun x : ℝ ↦ x * δ_lift) atTop atTop :=
        Tendsto.atTop_mul_const hδ_pos tendsto_id
      have hstd :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d_pow).comp hmul_top
      have hscale := hstd.const_mul (δ_lift ^ d_pow)⁻¹
      rw [mul_zero] at hscale
      refine hscale.congr fun x ↦ ?_
      dsimp only [Function.comp_apply]
      rw [mul_pow]
      have hpow_ne : δ_lift ^ d_pow ≠ 0 := (pow_pos hδ_pos d_pow).ne'
      field_simp [hpow_ne]
    have hcomp := (hexp_decay.comp hβ_top).const_mul
      (((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_rate)
    rw [mul_zero] at hcomp
    refine hcomp.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    ring

end QuotientClosureLargeFieldAndSL2b

/-!
## Section 3 (`QSIB3`): Reversed `s_tamed`-Measured `k`-Box Product Bound & Exact Simultaneous
Outer-Box Collar Conditioning
-/

section ReversedTamedTelescopingAndOuterCollarConditioning

private lemma abs_ymExpect4D_mul_le_const_mul_qsib
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {A B : (Link4D (cube4 M) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    {C : ℝ} (hC : 0 ≤ C) (hA_le : ∀ U, |A U| ≤ C) :
    |ymExpect4D G s β (cube4 M) (fun U ↦ A U * B U)| ≤
      C * ymExpect4D G s β (cube4 M) (fun U ↦ |B U|) := by
  have _ := hC
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_w := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hint1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (A U * B U))
      (linkHaar4D G (cube4 M)) :=
    (hB_w.mul (hA.mul hB)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (C * |B U|))
      (linkHaar4D G (cube4 M)) :=
    (hB_w.mul (continuous_const.mul hB.abs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  have h1 := (norm_integral_le_integral_norm
    (f := fun U ↦ wilsonBoltzmann4D s β U * (A U * B U))
    (μ := linkHaar4D G (cube4 M)))
  rw [Real.norm_eq_abs] at h1
  have h2 : (∫ U, ‖wilsonBoltzmann4D s β U * (A U * B U)‖ ∂(linkHaar4D G (cube4 M))) ≤
      ∫ U, wilsonBoltzmann4D s β U * (C * |B U|) ∂(linkHaar4D G (cube4 M)) := by
    refine integral_mono hint1.norm hint2 fun U ↦ ?_
    have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw_pos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hA_le U) (abs_nonneg _)) hw_pos.le
  have h3 : (∫ U, wilsonBoltzmann4D s β U * (C * |B U|) ∂(linkHaar4D G (cube4 M))) =
      C * ∫ U, wilsonBoltzmann4D s β U * |B U| ∂(linkHaar4D G (cube4 M)) := by
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (C * |B U|)) =
        fun U ↦ C * (wilsonBoltzmann4D s β U * |B U|) := funext fun U ↦ by ring
    rw [hpt, integral_const_mul]
  exact h1.trans (h2.trans_eq h3)

private lemma ymExpect4D_prod_sub_const_prod_le_qsib
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M L : ℕ} [NeZero M]
    {k : ℕ} (z : Fin k → Site4D (cube4 M))
    (hdisj : ∀ i j : Fin k, i ≠ j →
      ∀ e : Link4D (cube4 M), relBoxLinkPred M L (z i) e → ¬ relBoxLinkPred M L (z j) e)
    (Φ : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : ∀ j : Fin k, Continuous (Φ j))
    (hΦ_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → U₁ e = U₂ e) → Φ j U₁ = Φ j U₂)
    {B_Φ : ℝ} (hB_Φ : 0 ≤ B_Φ)
    (hΦ_le : ∀ (j : Fin k) (U : Link4D (cube4 M) → G), |Φ j U| ≤ B_Φ)
    (c E_step : Fin k → ℝ)
    (hc_le : ∀ j : Fin k, |c j| ≤ B_Φ)
    (hstep : ∀ j : Fin k,
      ymExpect4D G s β (cube4 M)
        (fun W ↦ |relBoxCondExpect G s β M L (z j) (Φ j) W - c j|) ≤ E_step j) :
    |ymExpect4D G s β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ j U) - ∏ j : Fin k, c j| ≤
      ∑ j : Fin k, B_Φ ^ (k - 1) * E_step j := by
  let stageFn : ℕ → Fin k → (Link4D (cube4 M) → G) → ℝ :=
    fun m j U ↦ if j.1 < m then c j else Φ j U
  let H : ℕ → (Link4D (cube4 M) → G) → ℝ := fun m U ↦ ∏ j : Fin k, stageFn m j U
  have hstage_cont : ∀ (m : ℕ) (j : Fin k), Continuous (stageFn m j) := fun m j ↦ by
    dsimp only [stageFn]; split_ifs
    · exact continuous_const
    · exact hΦ_cont j
  have hrec : ∀ m : ℕ, m ≤ k →
      |ymExpect4D G s β (cube4 M) (H 0) - ymExpect4D G s β (cube4 M) (H m)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), B_Φ ^ (k - 1) * E_step j := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [sub_self, abs_zero]
        have hempty : Finset.univ.filter (fun j : Fin k ↦ j.1 < 0) = ∅ := by ext j; simp
        rw [hempty, Finset.sum_empty]
    | succ m ih =>
        intro hm1
        have hm : m < k := Nat.lt_of_succ_le hm1
        let j₀ : Fin k := ⟨m, hm⟩
        have hprev := ih hm.le
        have hflt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          change j.1 < m + 1 ↔ j.1 = m ∨ j.1 < m; omega
        have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by simp [j₀]
        let G_ext : (Link4D (cube4 M) → G) → ℝ :=
          fun U ↦ ∏ j ∈ Finset.univ.erase j₀, stageFn m j U
        have hG_cont : Continuous G_ext :=
          continuous_finsetProd _ fun j _ ↦ hstage_cont m j
        have hHm : H m = fun U ↦ G_ext U * Φ j₀ U := by
          funext U; dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn m j U) (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn m j₀ U = Φ j₀ U := by simp [stageFn, j₀]
          rw [hj₀_eq, mul_comm]
        have hHm1 : H (m + 1) = fun U ↦ G_ext U * c j₀ := by
          funext U; dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn (m + 1) j U)
            (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn (m + 1) j₀ U = c j₀ := by simp [stageFn, j₀]
          have her_eq : (∏ j ∈ Finset.univ.erase j₀, stageFn (m + 1) j U) =
              ∏ j ∈ Finset.univ.erase j₀, stageFn m j U := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ m := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv)
            have hiff : (j.1 < m + 1) ↔ (j.1 < m) := by omega
            dsimp only [stageFn]
            by_cases hlt : j.1 < m
            · have hlt1 : j.1 < m + 1 := hiff.mpr hlt
              simp only [hlt, hlt1, ↓reduceIte]
            · have hlt1 : ¬ j.1 < m + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hlt1, ↓reduceIte]
          rw [hj₀_eq, her_eq, mul_comm]
        have hG_le : ∀ U, |G_ext U| ≤ B_Φ ^ (k - 1) := by
          intro U; dsimp only [G_ext]; rw [Finset.abs_prod]
          have hcard : (Finset.univ.erase j₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          calc (∏ j ∈ Finset.univ.erase j₀, |stageFn m j U|)
              ≤ ∏ _j ∈ Finset.univ.erase j₀, B_Φ := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
                dsimp only [stageFn]; split_ifs
                · exact hc_le j
                · exact hΦ_le j U
            _ = B_Φ ^ (k - 1) := by rw [Finset.prod_const, hcard]
        have hG_indep : ∀ U₁ U₂ : Link4D (cube4 M) → G,
            (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L (z j₀) e → U₁ e = U₂ e) →
              G_ext U₁ = G_ext U₂ := by
          intro U₁ U₂ hU; dsimp only [G_ext]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          dsimp only [stageFn]; split_ifs
          · rfl
          · exact hΦ_loc j U₁ U₂ fun e he ↦ hU e (hdisj j j₀ hne e he)
        set C_j₀ := relBoxCondExpect G s β M L (z j₀) (Φ j₀)
        have hCj₀_cont : Continuous C_j₀ :=
          (continuous_relBoxCondExpect G hs β M L (z j₀) (hΦ_cont j₀)).2
        have htow : ymExpect4D G s β (cube4 M) (H m) =
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_j₀ U) := by
          rw [hHm]
          exact ymExpect4D_mul_relBoxCondExpect_eq G hs β (z j₀) (L := L)
            hG_cont (hΦ_cont j₀) hG_indep
        have hstep_diff : ymExpect4D G s β (cube4 M) (H m) -
              ymExpect4D G s β (cube4 M) (H (m + 1)) =
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (C_j₀ U - c j₀)) := by
          rw [htow, hHm1]
          exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
            (F := fun U ↦ G_ext U * C_j₀ U) (F' := fun U ↦ G_ext U * c j₀)
            (hG_cont.mul hCj₀_cont) (hG_cont.mul continuous_const)).symm.trans
            (congrArg (ymExpect4D G s β (cube4 M))
              (funext fun U ↦ (mul_sub (G_ext U) (C_j₀ U) (c j₀)).symm))
        have hstep_abs : |ymExpect4D G s β (cube4 M) (H m) -
              ymExpect4D G s β (cube4 M) (H (m + 1))| ≤ B_Φ ^ (k - 1) * E_step j₀ := by
          rw [hstep_diff]
          exact (abs_ymExpect4D_mul_le_const_mul_qsib hs β hG_cont
            (hCj₀_cont.sub continuous_const) (pow_nonneg hB_Φ _) hG_le).trans
            (mul_le_mul_of_nonneg_left (hstep j₀) (pow_nonneg hB_Φ _))
        rw [hflt, Finset.sum_insert hj₀_not, add_comm (B_Φ ^ (k - 1) * E_step j₀)]
        exact (abs_sub_le _ (ymExpect4D G s β (cube4 M) (H m)) _).trans
          (add_le_add hprev hstep_abs)
  have hH0 : H 0 = fun U ↦ ∏ j : Fin k, Φ j U := by
    funext U; dsimp only [H, stageFn]; simp
  have hHk : ymExpect4D G s β (cube4 M) (H k) = ∏ j : Fin k, c j := by
    have hconst : H k = fun _ ↦ ∏ j : Fin k, c j := by
      funext U; dsimp only [H, stageFn]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hconst]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) _
  have hfull : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by ext j; simp
  have hfinal := hrec k le_rfl
  rwa [hH0, hHk, hfull] at hfinal

/-- **`QSIB3a` (`s_tamed_disjoint_prod_quotient_sub_sheetTamed_le` — zero open hypotheses):**
    Reverses the telescoping orientation of `QHBD3b-prod` (`c_pull j := relBoxCondExpect G_sc
    s_pull ... 1`) so `relBoxCondProbLF` is integrated **ONLY** against `ymExpect4D G_sc s_tamed`
    (never `s_pull`), bypassing `QSIB1a`'s `1 / 2` `s_pull` floor completely. -/
theorem s_tamed_disjoint_prod_quotient_sub_sheetTamed_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
      ∀ {k : ℕ} (z : Fin k → Site4D (cube4 M)),
        (∀ i j : Fin k, i ≠ j → ∀ e : Link4D (cube4 M),
          relBoxLinkPred M L (z i) e → ¬ relBoxLinkPred M L (z j) e) →
      ∀ {β α : ℝ}, 0 < β → 0 ≤ α →
      ∀ {Φ_R : Fin k → (Link4D (cube4 M) → carrierRange L_grp) → ℝ},
        (∀ j : Fin k, Continuous (Φ_R j)) →
        (∀ (j : Fin k) (R₁ R₂ : Link4D (cube4 M) → carrierRange L_grp),
          (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → R₁ e = R₂ e) →
            Φ_R j R₁ = Φ_R j R₂) →
      ∀ {B_Φ ω_pull : ℝ}, 0 ≤ B_Φ →
        (∀ (j : Fin k) (R_cfg : Link4D (cube4 M) → carrierRange L_grp), |Φ_R j R_cfg| ≤ B_Φ) →
        (∀ (j : Fin k) (W₁ W₂ : Link4D (cube4 M) → G_sc),
          |relBoxCondExpect G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L (z j)
              (fun U ↦ Φ_R j (fun e ↦ π (U e))) W₁ -
            relBoxCondExpect G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L (z j)
              (fun U ↦ Φ_R j (fun e ↦ π (U e))) W₂| ≤ ω_pull) →
        |ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
            (fun V ↦ ∏ j : Fin k, Φ_R j (fun e ↦ carrierOnto L_grp (V e))) -
          ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 M)
            (fun U ↦ ∏ j : Fin k, Φ_R j (fun e ↦ π (U e)))| ≤
          ∑ j : Fin k, B_Φ ^ (k - 1) *
            (4 * B_Φ *
              (ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 M)
                  (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L (z j)) +
                6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
                  Real.exp (-(α * (δ_Z / 2)))) + 2 * ω_pull) := by
  obtain ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, hqtbc⟩ :=
    relBoxCondExpect_quotient_sub_sheetTamed_le L_grp F_sc π_G hπG_cont
      π hπ_cont hπ_surj hcent hcompat
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, ?_⟩
  intro M L iM hL hM k z hdisj β α hβ hα Φ_R hΦR_cont hΦR_loc B_Φ ω_pull hB_Φ hΦ_le hosc_p
  have : NeZero M := iM
  let Φ_G : Fin k → (Link4D (cube4 M) → G) → ℝ :=
    fun j V ↦ Φ_R j (fun e ↦ carrierOnto L_grp (V e))
  let Φ_sc : Fin k → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun j U ↦ Φ_R j (fun e ↦ π (U e))
  have hΦG_cont : ∀ j, Continuous (Φ_G j) := fun j ↦
    (hΦR_cont j).comp
      (continuous_pi fun e ↦ (continuous_carrierOnto L_grp).comp (continuous_apply e))
  have hΦsc_cont : ∀ j, Continuous (Φ_sc j) := fun j ↦
    (hΦR_cont j).comp (continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e))
  have hΦsc_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → U₁ e = U₂ e) →
        Φ_sc j U₁ = Φ_sc j U₂ :=
    fun j U₁ U₂ hU ↦ hΦR_loc j _ _ fun e he ↦ congrArg π (hU e he)
  have hΦsc_inv : ∀ (j : Fin k) (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
      Φ_sc j (fun e ↦ (η e).1 * U e) = Φ_sc j U := fun j η U ↦ by
    dsimp only [Φ_sc]
    congr 1; funext e; rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
  have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hs_tamed : Continuous s_tamed := by
    have hmat_c : Continuous (matrixPlaq L_grp ∘ π) := by
      rw [(carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm]
      exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
    have hs_F := (faithful_wilsonPlaq_laws F_sc).2.1
    have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
      Real.continuous_exp.comp (continuous_const.mul hs_F)
    have hden : Continuous (fun u : G_sc ↦
        ∑ z' : π.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))) :=
      continuous_finsetSum Finset.univ fun z' _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (hs_F.comp (continuous_const.mul continuous_id)))
    have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π α u := fun u ↦
      div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
    have hsw_c : Continuous (sheetWeight F_sc π α) :=
      hnum.div hden fun _ ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π.ker), Finset.mem_univ 1⟩).ne'
    have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π α u)) :=
      Real.continuousOn_log.comp_continuous hsw_c fun u ↦ (hsw_pos u).ne'
    dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
    exact hmat_c.add (continuous_const.mul hlog_c)
  have hpull_G : ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
        (fun V ↦ ∏ j : Fin k, Φ_G j V) =
      ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) := by
    have hp := (ymExpect4D_pullback_of_continuous_surjective π_G hπG_cont hπG_surj
      L_grp.carrier.continuous_wilsonPlaq β (cube4 M)).2
      (fun V ↦ ∏ j : Fin k, Φ_G j V)
      (continuous_finsetProd _ fun j _ ↦ hΦG_cont j)
    refine hp.trans (congrArg (ymExpect4D G_sc s_pull β (cube4 M)) ?_)
    funext U; refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [Φ_G, Φ_sc]; congr 1; funext e; exact (hcompat (U e)).symm
  -- Reference constants `c_pull j := relBoxCondExpect G_sc s_pull ... 1`!
  let c : Fin k → ℝ := fun j ↦ relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j) 1
  have hc_le : ∀ j : Fin k, |c j| ≤ B_Φ := fun j ↦ by
    have hle := (continuous_relBoxCondExpect G_sc hs_pull β M L (z j) (hΦsc_cont j)).1
    unfold relBoxCondExpect at *
    have : IsProbabilityMeasure (relBoxHaar G_sc M L (z j)) := by
      unfold relBoxHaar; infer_instance
    have hZ_p : 0 < relBoxCondPartition G_sc s_pull β M L (z j) 1 := by
      have hp_c := (continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β).comp
        (continuous_patchRelBoxLinks M L (z j) 1)
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_c.continuousOn
      obtain ⟨u₁, _, hu₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
      have hint := Integrable.of_bound (μ := relBoxHaar G_sc M L (z j)) hp_c.aestronglyMeasurable
        (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u₁ 1))
        (Eventually.of_forall fun u ↦ by
          dsimp only [Function.comp_apply]
          have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u 1) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_of_pos hw_pos]; exact hu₁ (Set.mem_univ u))
      have hm := integral_mono (integrable_const _) hint
        (fun u ↦ isMinOn_iff.mp hu₀ u (Set.mem_univ u))
      rw [integral_const, probReal_univ, one_smul] at hm
      exact lt_of_lt_of_le (Real.exp_pos _) hm
    dsimp only [c]; unfold relBoxCondExpect
    rw [abs_div, abs_of_pos hZ_p, div_le_iff₀ hZ_p]
    have hp_c := (continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β).comp
      (continuous_patchRelBoxLinks M L (z j) 1)
    have hφ_c := (hΦsc_cont j).comp (continuous_patchRelBoxLinks M L (z j) 1)
    obtain ⟨u₁, _, hu₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_c.continuousOn
    have hint1 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) *
          Φ_sc j (patchRelBoxLinks M L (z j) u_in 1)) (relBoxHaar G_sc M L (z j)) :=
      Integrable.of_bound (hp_c.mul hφ_c).aestronglyMeasurable
        (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u₁ 1) * B_Φ)
        (Eventually.of_forall fun u_in ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul (hu₁ (Set.mem_univ u_in)) (hΦ_le j _) (abs_nonneg _)
            (Real.exp_pos _).le)
    have hint2 : Integrable (fun u_in ↦
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) * B_Φ)
        (relBoxHaar G_sc M L (z j)) :=
      Integrable.of_bound (hp_c.mul continuous_const).aestronglyMeasurable
        (wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u₁ 1) * B_Φ)
        (Eventually.of_forall fun u_in ↦ by
          have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) :=
            Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hB_Φ]
          exact mul_le_mul_of_nonneg_right (hu₁ (Set.mem_univ u_in)) hB_Φ)
    have hn1 := norm_integral_le_integral_norm
      (f := fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) *
        Φ_sc j (patchRelBoxLinks M L (z j) u_in 1)) (μ := relBoxHaar G_sc M L (z j))
    rw [Real.norm_eq_abs] at hn1
    have hn2 := integral_mono hint1.norm hint2 fun u_in ↦ by
      have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in 1) :=
        Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
      exact mul_le_mul_of_nonneg_left (hΦ_le j _) hw_pos.le
    rw [integral_mul_const, mul_comm _ B_Φ] at hn2
    unfold relBoxCondPartition
    exact hn1.trans hn2
  have hpull_step : ∀ j : Fin k,
      ymExpect4D G_sc s_pull β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j) W - c j|) ≤ ω_pull := by
    intro j
    have hCj_c := (continuous_relBoxCondExpect G_sc hs_pull β M L (z j) (hΦsc_cont j)).2
    have hle := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hs_pull β (cube4 M)
      ((hCj_c.sub continuous_const).abs) (fun W ↦ by rw [abs_abs]; exact hosc_p j W 1)
    exact (le_abs_self _).trans hle
  let ε_mon : ℝ := 6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
  let E_tamed : Fin k → ℝ := fun j ↦
    4 * B_Φ *
      (ymExpect4D G_sc s_tamed β (cube4 M)
          (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L (z j)) + ε_mon) + ω_pull
  have htamed_step : ∀ j : Fin k,
      ymExpect4D G_sc s_tamed β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_tamed β M L (z j) (Φ_sc j) W - c j|) ≤ E_tamed j := by
    intro j
    set C_t := relBoxCondExpect G_sc s_tamed β M L (z j) (Φ_sc j)
    have hCt_c := (continuous_relBoxCondExpect G_sc hs_tamed β M L (z j) (hΦsc_cont j)).2
    have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed β (cube4 M)
    have hBt_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed β
    have hprob_eq := ymExpect4D_relBoxCondProbLF_eq_prob F_sc L_grp π_G hπG_cont
      π hπ_cont δ_sc δ_lift β M L (z j)
    set P_lf := relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L (z j)
    have hpt : ∀ W : Link4D (cube4 M) → G_sc,
        |C_t W - c j| ≤ 4 * B_Φ * (P_lf W + ε_mon) + ω_pull := fun W ↦ by
      have h1 : |C_t W - relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j) W| ≤
          4 * B_Φ * (P_lf W + ε_mon) := by
        rw [abs_sub_comm]
        exact hqtbc hL hM (z j) hβ hα (hΦsc_cont j) (hΦsc_inv j) hB_Φ (fun U ↦ hΦ_le j _) W
      exact (abs_sub_le (C_t W) (relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j) W) (c j)).trans
        (add_le_add h1 (hosc_p j W 1))
    -- Measurability of `P_lf`
    have hBp_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
    have hS_cl := isClosed_relBoxGlobalLargeFieldSet F_sc L_grp π hπ_cont δ_sc δ_lift M L (z j)
    have hp_pair : Continuous (fun q : (Link4D (cube4 M) → G_sc) ×
        (Subtype (relBoxLinkPred M L (z j)) → G_sc) ↦
        patchRelBoxLinks M L (z j) q.2 q.1) :=
      continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L (z j) e
        · simp only [he, ↓reduceDIte]
          exact (continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L (z j)))).comp
            continuous_snd
        · simp only [he, ↓reduceDIte]; exact (continuous_apply e).comp continuous_fst
    let f_ind : (Link4D (cube4 M) → G_sc) →
        (Subtype (relBoxLinkPred M L (z j)) → G_sc) → ℝ :=
      fun W u_in ↦
        Set.indicator ((fun q : (Link4D (cube4 M) → G_sc) × _ ↦
            patchRelBoxLinks M L (z j) q.2 q.1) ⁻¹'
          relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
          (fun q ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) q.2 q.1)) (W, u_in)
    have hf_sm : StronglyMeasurable (Function.uncurry f_ind) := by
      have heq : Function.uncurry f_ind = _ := funext fun ⟨_, _⟩ ↦ rfl
      rw [heq]
      exact ((hBp_c.comp hp_pair).stronglyMeasurable).indicator
        (hS_cl.preimage hp_pair).measurableSet
    have hnum_sm : StronglyMeasurable (fun W ↦
        ∫ u_in, f_ind W u_in ∂(relBoxHaar G_sc M L (z j))) := by
      have : IsProbabilityMeasure (relBoxHaar G_sc M L (z j)) := by
        unfold relBoxHaar; infer_instance
      exact hf_sm.integral_prod_right
    have hnum_pt : ∀ W,
        (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) W,
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in W)
            ∂(relBoxHaar G_sc M L (z j))) =
        ∫ u_in, f_ind W u_in ∂(relBoxHaar G_sc M L (z j)) := fun W ↦ by
      have hi : Set.indicator (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) W)
            (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in W)) =
          fun u_in ↦ f_ind W u_in := by
        funext u_in
        by_cases hu : u_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) W
        · have hu' : (W, u_in) ∈ (fun q : (Link4D (cube4 M) → G_sc) × _ ↦
              patchRelBoxLinks M L (z j) q.2 q.1) ⁻¹'
            relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) := hu
          simp only [f_ind, Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · have hu' : (W, u_in) ∉ (fun q : (Link4D (cube4 M) → G_sc) × _ ↦
              patchRelBoxLinks M L (z j) q.2 q.1) ⁻¹'
            relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) := hu
          simp only [f_ind, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
      have hmeas_W : MeasurableSet
          (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) W) :=
        (hS_cl.preimage (hp_pair.comp (continuous_const.prodMk continuous_id))).measurableSet
      exact (MeasureTheory.integral_indicator hmeas_W).symm.trans
        (congrArg (fun g ↦ ∫ u_in, g u_in ∂(relBoxHaar G_sc M L (z j))) hi)
    have hPlf_sm : StronglyMeasurable P_lf := by
      change StronglyMeasurable (fun W ↦
        (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j) W,
            wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L (z j) u_in W)
              ∂(relBoxHaar G_sc M L (z j))) /
          relBoxCondPartition G_sc s_pull β M L (z j) W)
      simp_rw [hnum_pt]
      exact hnum_sm.div ((continuous_relBoxCondExpect G_sc hs_pull β M L (z j)
        (continuous_const :
          Continuous fun _ : Link4D (cube4 M) → G_sc ↦ (1 : ℝ))).1.stronglyMeasurable)
    obtain ⟨U_max, _, hU_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hBt_c.continuousOn
    have hPlf_int : Integrable (fun W ↦ wilsonBoltzmann4D s_tamed β W * P_lf W)
        (linkHaar4D G_sc (cube4 M)) := by
      refine Integrable.of_bound ((hBt_c.stronglyMeasurable.mul hPlf_sm).aestronglyMeasurable)
        (wilsonBoltzmann4D s_tamed β U_max) (Eventually.of_forall fun W ↦ ?_)
      have hb := hprob_eq.1 W
      have hw_pos : 0 < wilsonBoltzmann4D s_tamed β W := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_left hb.2 hw_pos.le).trans
        (by rw [mul_one]; exact hU_max (Set.mem_univ W))
    have hconst_int : ∀ d : ℝ, Integrable (fun W ↦ wilsonBoltzmann4D s_tamed β W * d)
        (linkHaar4D G_sc (cube4 M)) := fun d ↦
      (hBt_c.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun W ↦ wilsonBoltzmann4D s_tamed β W *
        (4 * B_Φ * (P_lf W + ε_mon) + ω_pull)) (linkHaar4D G_sc (cube4 M)) := by
      have hpt' : (fun W ↦ wilsonBoltzmann4D s_tamed β W *
            (4 * B_Φ * (P_lf W + ε_mon) + ω_pull)) =
          fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_tamed β W * P_lf W) +
            wilsonBoltzmann4D s_tamed β W * (4 * B_Φ * ε_mon + ω_pull) := funext fun _ ↦ by ring
      rw [hpt']; exact (hPlf_int.const_mul (4 * B_Φ)).add (hconst_int _)
    have hlhs_int : Integrable (fun W ↦ wilsonBoltzmann4D s_tamed β W * |C_t W - c j|)
        (linkHaar4D G_sc (cube4 M)) :=
      (hBt_c.mul ((hCt_c.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [div_le_iff₀ hZ_pos]
    calc (∫ W, wilsonBoltzmann4D s_tamed β W * |C_t W - c j| ∂(linkHaar4D G_sc (cube4 M)))
        ≤ ∫ W, wilsonBoltzmann4D s_tamed β W * (4 * B_Φ * (P_lf W + ε_mon) + ω_pull)
            ∂(linkHaar4D G_sc (cube4 M)) :=
          integral_mono hlhs_int hrhs_int fun W ↦
            mul_le_mul_of_nonneg_left (hpt W) (Real.exp_pos _).le
      _ = E_tamed j * wilsonPartition4D G_sc s_tamed β (cube4 M) := by
          have hpt' : (fun W ↦ wilsonBoltzmann4D s_tamed β W *
                (4 * B_Φ * (P_lf W + ε_mon) + ω_pull)) =
              fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_tamed β W * P_lf W) +
                wilsonBoltzmann4D s_tamed β W * (4 * B_Φ * ε_mon + ω_pull) :=
            funext fun _ ↦ by ring
          rw [hpt', integral_add (hPlf_int.const_mul (4 * B_Φ)) (hconst_int _),
            integral_const_mul, integral_mul_const]
          dsimp only [E_tamed, ymExpect4D, P_lf, wilsonPartition4D]
          have hZ_ne : (∫ U, wilsonBoltzmann4D s_tamed β U ∂(linkHaar4D G_sc (cube4 M))) ≠ 0 :=
            hZ_pos.ne'
          field_simp [hZ_ne]
          ring
  have hd_pull := ymExpect4D_prod_sub_const_prod_le_qsib hs_pull β z hdisj Φ_sc hΦsc_cont
    hΦsc_loc hB_Φ (fun j U ↦ hΦ_le j _) c (fun _ ↦ ω_pull) hc_le hpull_step
  have hd_tamed := ymExpect4D_prod_sub_const_prod_le_qsib hs_tamed β z hdisj Φ_sc hΦsc_cont
    hΦsc_loc hB_Φ (fun j U ↦ hΦ_le j _) c E_tamed hc_le htamed_step
  rw [hpull_G]
  calc |ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) -
          ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U)|
      ≤ |ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) - ∏ j, c j| +
          |ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) - ∏ j, c j| := by
        have hsub := abs_sub_le
          (ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U))
          (∏ j, c j)
          (ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U))
        rwa [abs_sub_comm (∏ j, c j)] at hsub
    _ ≤ (∑ _j : Fin k, B_Φ ^ (k - 1) * ω_pull) +
          ∑ j : Fin k, B_Φ ^ (k - 1) * E_tamed j := add_le_add hd_pull hd_tamed
    _ = ∑ j : Fin k, B_Φ ^ (k - 1) *
          (4 * B_Φ *
            (ymExpect4D G_sc s_tamed β (cube4 M)
                (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L (z j)) + ε_mon) +
            2 * ω_pull) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [E_tamed]; ring

/-- **`QSIB3b` (`centered_outerBox_conditioning_replaces_supNorm_by_collarOsc` — zero open
    hypotheses):**
    On plaquette-disjoint outer boxes `{z_out i | i : Fin (k' + 1)}` (`2 ≤ L_out`,
    `L_out + 2 ≤ M`), simultaneous Markov conditional independence gives:
    1. **Exact conditional factorization:**
       `ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', Φ j U) =
        ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k',
          relBoxCondExpect G s β M L_out (z_out j.succ) (Φ j) U)`;
    2. **Sup-norm elimination:** Whenever `|relBoxCondExpect G s β M L_out (z_out j.succ) (Φ j) W|
       ≤ B_col` (`0 ≤ B_col`),
       `|ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', Φ j U)| ≤
        B_col ^ k' * ymExpect4D G s β (cube4 M) (fun U ↦ |E₀ U|)`. -/
theorem centered_outerBox_conditioning_replaces_supNorm_by_collarOsc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M L_out : ℕ} [NeZero M] (hL : 2 ≤ L_out) (hM : L_out + 2 ≤ M)
    {k' : ℕ} (z_out : Fin (k' + 1) → Site4D (cube4 M))
    (hplaq_disj : ∀ (i₁ i₂ : Fin (k' + 1)), i₁ ≠ i₂ →
      ∀ p : Plaquette4D (cube4 M),
        relBoxPlaqPred M L_out (z_out i₁) p → ¬ relBoxPlaqPred M L_out (z_out i₂) p)
    {E₀ : (Link4D (cube4 M) → G) → ℝ} (hE₀_cont : Continuous E₀)
    (hE₀_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L_out (z_out 0) e → U₁ e = U₂ e) →
        E₀ U₁ = E₀ U₂)
    (Φ : Fin k' → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : ∀ j : Fin k', Continuous (Φ j))
    (hΦ_loc : ∀ (j : Fin k') (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L_out (z_out j.succ) e → U₁ e = U₂ e) →
        Φ j U₁ = Φ j U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', Φ j U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ E₀ U * ∏ j : Fin k',
          relBoxCondExpect G s β M L_out (z_out j.succ) (Φ j) U) ∧
    ∀ {B_col : ℝ}, 0 ≤ B_col →
      (∀ (j : Fin k') (W : Link4D (cube4 M) → G),
        |relBoxCondExpect G s β M L_out (z_out j.succ) (Φ j) W| ≤ B_col) →
      |ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', Φ j U)| ≤
        B_col ^ k' * ymExpect4D G s β (cube4 M) (fun U ↦ |E₀ U|) := by
  -- Disjoint plaquettes imply disjoint interior links AND collar independence (`QTBC1a`)!
  have hlink_disj : ∀ (i₁ i₂ : Fin (k' + 1)), i₁ ≠ i₂ →
      ∀ e : Link4D (cube4 M),
        relBoxLinkPred M L_out (z_out i₁) e → ¬ relBoxLinkPred M L_out (z_out i₂) e := by
    intro i₁ i₂ hne ⟨x, μ⟩ he₁ he₂
    -- Pick any second axis `ν ≠ μ` to form a plaquette containing `(x, μ)`!
    let ν : Fin 4 := if μ = 0 then 1 else 0
    have hμν : μ ≠ ν := by dsimp only [ν]; split_ifs with h0 <;> omega
    let p_e : Plaquette4D (cube4 M) :=
      if hlt : μ < ν then (x, ⟨(μ, ν), hlt⟩)
      else (x, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp hlt) hμν.symm⟩)
    have htouch : ∃ r : Fin 4, plaqEdgeLink p_e r = (x, μ) := by
      dsimp only [p_e]
      by_cases hlt : μ < ν
      · simp only [hlt, ↓reduceDIte]; exact ⟨0, rfl⟩
      · simp only [hlt, ↓reduceDIte]; exact ⟨3, rfl⟩
    obtain ⟨r₀, hr₀⟩ := htouch
    have hp₁ : relBoxPlaqPred M L_out (z_out i₁) p_e :=
      (plaq_touches_relBoxLink_iff_relBoxPlaq hL hM (z_out i₁) p_e).mp
        ⟨r₀, hr₀.symm ▸ he₁⟩
    have hp₂ : relBoxPlaqPred M L_out (z_out i₂) p_e :=
      (plaq_touches_relBoxLink_iff_relBoxPlaq hL hM (z_out i₂) p_e).mp
        ⟨r₀, hr₀.symm ▸ he₂⟩
    exact hplaq_disj i₁ i₂ hne p_e hp₁ hp₂
  let C_fn : Fin k' → (Link4D (cube4 M) → G) → ℝ :=
    fun j ↦ relBoxCondExpect G s β M L_out (z_out j.succ) (Φ j)
  have hC_cont : ∀ j : Fin k', Continuous (C_fn j) := fun j ↦
    (continuous_relBoxCondExpect G hs β M L_out (z_out j.succ) (hΦ_cont j)).2
  -- Key locality: `C_fn j` is independent of `relBoxLinkPred M L_out (z_out i₂)` for `i₂ ≠ j.succ`!
  have hC_indep : ∀ (j : Fin k') (i₂ : Fin (k' + 1)), j.succ ≠ i₂ →
      ∀ W₁ W₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L_out (z_out i₂) e → W₁ e = W₂ e) →
          C_fn j W₁ = C_fn j W₂ := by
    intro j i₂ hne W₁ W₂ hW
    -- `C_fn j W` depends only on plaquettes `p ∈ relBoxPlaqPred (z_out j.succ)` (`QTBC1a`)
    have hpatch_p : ∀ (u_in : Subtype (relBoxLinkPred M L_out (z_out j.succ)) → G)
        (p : Plaquette4D (cube4 M)),
        relBoxPlaqPred M L_out (z_out j.succ) p →
          plaquetteHolonomy4D (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁) p =
            plaquetteHolonomy4D (patchRelBoxLinks M L_out (z_out j.succ) u_in W₂) p := by
      intro u_in p hp
      have hedge : ∀ r : Fin 4,
          patchRelBoxLinks M L_out (z_out j.succ) u_in W₁ (plaqEdgeLink p r) =
            patchRelBoxLinks M L_out (z_out j.succ) u_in W₂ (plaqEdgeLink p r) := fun r ↦ by
        unfold patchRelBoxLinks
        by_cases hr : relBoxLinkPred M L_out (z_out j.succ) (plaqEdgeLink p r)
        · simp only [hr, ↓reduceDIte]
        · simp only [hr, ↓reduceDIte]
          refine hW _ fun hi₂ ↦ ?_
          have hp₂ := (plaq_touches_relBoxLink_iff_relBoxPlaq hL hM (z_out i₂) p).mp ⟨r, hi₂⟩
          exact hplaq_disj j.succ i₂ hne p hp hp₂
      have h0 := hedge 0; have h1 := hedge 1; have h2 := hedge 2; have h3 := hedge 3
      dsimp only [plaqEdgeLink] at h0 h1 h2 h3
      unfold plaquetteHolonomy4D
      dsimp only
      rw [h0, h1, h2, h3]
    have hΦ_eq : ∀ u_in : Subtype (relBoxLinkPred M L_out (z_out j.succ)) → G,
        Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁) =
          Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₂) := fun u_in ↦
      hΦ_loc j _ _ fun e he ↦ by simp only [patchRelBoxLinks, he, ↓reduceDIte]
    -- Factor out exterior Boltzmann weight on `¬ relBoxPlaqPred (z_out j.succ)`!
    let extB : (Link4D (cube4 M) → G) → ℝ := fun W ↦ by
      classical
      exact Real.exp (β * ∑ p ∈ Finset.univ.filter
        (fun p ↦ ¬ relBoxPlaqPred M L_out (z_out j.succ) p), s (plaquetteHolonomy4D W p))
    let intB : (Link4D (cube4 M) → G) →
        (Subtype (relBoxLinkPred M L_out (z_out j.succ)) → G) → ℝ := fun W u_in ↦ by
      classical
      exact Real.exp (β * ∑ p ∈ Finset.univ.filter (relBoxPlaqPred M L_out (z_out j.succ)),
        s (plaquetteHolonomy4D (patchRelBoxLinks M L_out (z_out j.succ) u_in W) p))
    have hsplit : ∀ (W : Link4D (cube4 M) → G) u_in,
        wilsonBoltzmann4D s β (patchRelBoxLinks M L_out (z_out j.succ) u_in W) =
          extB W * intB W u_in := fun W u_in ↦ by
      classical
      unfold wilsonBoltzmann4D wilsonAction4D
      dsimp only [extB, intB]
      rw [← Real.exp_add, ← mul_add,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (relBoxPlaqPred M L_out (z_out j.succ)),
        add_comm]
      congr 3
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hnp : ¬ relBoxPlaqPred M L_out (z_out j.succ) p := (Finset.mem_filter.mp hp).2
      have hno : ∀ r : Fin 4,
          ¬ relBoxLinkPred M L_out (z_out j.succ) (plaqEdgeLink p r) :=
        fun r hr ↦ hnp ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM _ p).mp ⟨r, hr⟩)
      have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
      dsimp only [plaqEdgeLink] at h0 h1 h2 h3
      congr 1; unfold plaquetteHolonomy4D patchRelBoxLinks
      simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hint_eq : ∀ u_in, intB W₁ u_in = intB W₂ u_in := fun u_in ↦ by
      classical
      dsimp only [intB]
      congr 2; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hpatch_p u_in p (Finset.mem_filter.mp hp).2]
    dsimp only [C_fn]
    unfold relBoxCondExpect relBoxCondPartition
    have hnum1 : (fun u_in ↦
          wilsonBoltzmann4D s β (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁) *
            Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁)) =
        fun u_in ↦ extB W₁ * (intB W₁ u_in *
          Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁)) :=
      funext fun u_in ↦ by rw [hsplit W₁ u_in, mul_assoc]
    have hnum2 : (fun u_in ↦
          wilsonBoltzmann4D s β (patchRelBoxLinks M L_out (z_out j.succ) u_in W₂) *
            Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₂)) =
        fun u_in ↦ extB W₂ * (intB W₁ u_in *
          Φ j (patchRelBoxLinks M L_out (z_out j.succ) u_in W₁)) :=
      funext fun u_in ↦ by rw [hsplit W₂ u_in, ← hint_eq u_in, ← hΦ_eq u_in, mul_assoc]
    have hden2 : (fun u_in ↦
          wilsonBoltzmann4D s β (patchRelBoxLinks M L_out (z_out j.succ) u_in W₂)) =
        fun u_in ↦ extB W₂ * intB W₁ u_in :=
      funext fun u_in ↦ by rw [hsplit W₂ u_in, ← hint_eq u_in]
    simp_rw [hnum1, hnum2, hsplit W₁, hden2, integral_const_mul]
    rw [mul_div_mul_left _ _ (Real.exp_pos _).ne', mul_div_mul_left _ _ (Real.exp_pos _).ne']
  -- Step 1: Induction over `m ≤ k'` replacing `Φ j` (`j.1 < m`) by `C_fn j` identically!
  let stageC : ℕ → Fin k' → (Link4D (cube4 M) → G) → ℝ :=
    fun m j U ↦ if j.1 < m then C_fn j U else Φ j U
  have hstage_c : ∀ (m : ℕ) (j : Fin k'), Continuous (stageC m j) := fun m j ↦ by
    dsimp only [stageC]; split_ifs
    · exact hC_cont j
    · exact hΦ_cont j
  have hrec_eq : ∀ m : ℕ, m ≤ k' →
      ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', stageC 0 j U) =
        ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', stageC m j U) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm1
        have hm : m < k' := Nat.lt_of_succ_le hm1
        let j₀ : Fin k' := ⟨m, hm⟩
        rw [ih hm.le]
        let G_ext : (Link4D (cube4 M) → G) → ℝ :=
          fun U ↦ E₀ U * ∏ j ∈ Finset.univ.erase j₀, stageC m j U
        have hG_cont : Continuous G_ext :=
          hE₀_cont.mul (continuous_finsetProd _ fun j _ ↦ hstage_c m j)
        have hG_indep : ∀ U₁ U₂ : Link4D (cube4 M) → G,
            (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L_out (z_out j₀.succ) e → U₁ e = U₂ e) →
              G_ext U₁ = G_ext U₂ := by
          intro U₁ U₂ hU
          dsimp only [G_ext]
          congr 1
          · exact hE₀_loc U₁ U₂ fun e he ↦
              hU e (hlink_disj 0 j₀.succ (Fin.succ_ne_zero j₀).symm e he)
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne_succ : j.succ ≠ j₀.succ :=
              fun hs ↦ (Finset.ne_of_mem_erase hj) (Fin.succ_inj.mp hs)
            dsimp only [stageC]; split_ifs
            · exact hC_indep j j₀.succ hne_succ U₁ U₂ hU
            · exact hΦ_loc j U₁ U₂ fun e he ↦ hU e (hlink_disj j.succ j₀.succ hne_succ e he)
        have h1 : (fun U ↦ E₀ U * ∏ j : Fin k', stageC m j U) =
            fun U ↦ G_ext U * Φ j₀ U := by
          funext U; dsimp only [G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageC m j U) (Finset.mem_univ j₀)]
          have hj₀_eq : stageC m j₀ U = Φ j₀ U := by simp [stageC, j₀]
          rw [hj₀_eq]; ring
        have h2 : (fun U ↦ E₀ U * ∏ j : Fin k', stageC (m + 1) j U) =
            fun U ↦ G_ext U * C_fn j₀ U := by
          funext U; dsimp only [G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageC (m + 1) j U)
            (Finset.mem_univ j₀)]
          have hj₀_eq : stageC (m + 1) j₀ U = C_fn j₀ U := by simp [stageC, j₀]
          have her_eq : (∏ j ∈ Finset.univ.erase j₀, stageC (m + 1) j U) =
              ∏ j ∈ Finset.univ.erase j₀, stageC m j U := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ m := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv)
            have hiff : (j.1 < m + 1) ↔ (j.1 < m) := by omega
            dsimp only [stageC]
            by_cases hlt : j.1 < m
            · have hlt1 : j.1 < m + 1 := hiff.mpr hlt
              simp only [hlt, hlt1, ↓reduceIte]
            · have hlt1 : ¬ j.1 < m + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hlt1, ↓reduceIte]
          rw [hj₀_eq, her_eq]; ring
        rw [h1, h2]
        exact ymExpect4D_mul_relBoxCondExpect_eq G hs β (z_out j₀.succ) (L := L_out)
          hG_cont (hΦ_cont j₀) hG_indep
  have h0_eq : (fun U ↦ E₀ U * ∏ j : Fin k', stageC 0 j U) =
      fun U ↦ E₀ U * ∏ j : Fin k', Φ j U := by
    funext U; rfl
  have hk_eq : (fun U ↦ E₀ U * ∏ j : Fin k', stageC k' j U) =
      fun U ↦ E₀ U * ∏ j : Fin k', C_fn j U := by
    funext U
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [stageC]; simp only [j.2, ↓reduceIte]
  have hfact_eq : ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', Φ j U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ E₀ U * ∏ j : Fin k', C_fn j U) := by
    have hr := hrec_eq k' le_rfl
    rwa [h0_eq, hk_eq] at hr
  refine ⟨hfact_eq, fun {B_col} hB_col hC_le ↦ ?_⟩
  rw [hfact_eq]
  have hcomm : (fun U ↦ E₀ U * ∏ j : Fin k', C_fn j U) =
      fun U ↦ (∏ j : Fin k', C_fn j U) * E₀ U := funext fun U ↦ mul_comm _ _
  rw [hcomm]
  exact abs_ymExpect4D_mul_le_const_mul_qsib hs β
    (continuous_finsetProd _ fun j _ ↦ hC_cont j) hE₀_cont
    (pow_nonneg hB_col k') fun U ↦ by
      rw [Finset.abs_prod]
      calc (∏ j : Fin k', |C_fn j U|)
          ≤ ∏ _j : Fin k', B_col :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hC_le j U
        _ = B_col ^ k' := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ReversedTamedTelescopingAndOuterCollarConditioning

/-!
## Section 4 (`QSIB4`): Upgraded Stage-3 Two-Bridge Synthesis Weld into
`Layer3AQuotientTransferContract`
-/

section UpgradedTwoBridgeLayer3AWeld

/-- **`QSIB4a` (`quotient_layer3A_of_collar_multipole_and_duhamel_plaqCov`):**
    Welds `QSIB2b` (`SL2b` unconditional quotient large-field suppression) + `QSIB3` + `QDBD3b` +
    `QHBD4b` into the exact `Layer3AQuotientTransferContract` quarter-box `offDiagShell4D n δ`
    `siteCorr` conclusion at `Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj
    hπ_ker_fin`, eliminating all raw `s_pull`-measured `relBoxCondProbLF` hypotheses. -/
theorem quotient_layer3A_of_collar_multipole_and_duhamel_plaqCov
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L))
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hcurved_twoBridge :
      let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
      let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
      let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ (L_box : ℕ) (α_seq : ℕ → ℝ),
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let a_m := twoLoopSpacing ℓ_conf M₁ m
                let N_m := twoLoopTorusSide M₁ K m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) a_m
                    (rescaledCubeField L.carrier Z_G (β_G m) (cube4 N_m)) n y -
                  siteCorr s_tamed (β_G m) (cube4 N_m) a_m
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ) *
                      Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁)
                        (4 * n) m * (δ_Z / 2))))) ∧
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ (ε_duh ε_op : ℕ → ℝ),
              Tendsto ε_duh atTop (𝓝 0) ∧ Tendsto ε_op atTop (𝓝 0) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_conf M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
                  aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
                |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 N_m),
                  duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
                    (wilsonAction4D F_sc.wilsonPlaq β_sc)
                    (wilsonAction4D s_tamed (β_G m))
                    (fun U ↦ ∏ i : Fin n,
                      φ_tamed (idxSite (cube4 N_m) (cellIdx a_m n y i)) U)
                    (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                      L.carrier.wilsonPlaq (β_G m) (α_seq m) β_sc
                      (plaquetteHolonomy4D U p)) t| ≤ ε_duh m) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_conf M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let Z_sc :=
                  killingAmplitudeRatio F_sc L *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 N_m)) n y| ≤ ε_op m))) :
    ∃ Δβ_1loop : ℝ,
      ∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
        (_hδ_zero : Tendsto δβ atTop (𝓝 0))
        (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
        (_hcold_sc : ∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80),
        let β_G := twoLoopBetaSchedule G L β_cross δβ
        let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
        let Z_sc := fun m : ℕ ↦
          killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              (∀ i : Fin n,
                euclidNormSq4 (y i) ≤
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
              |siteCorr L.carrier.wilsonPlaq (β_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  refine layer3A_quotient_transfer_of_twoBridge_and_hasenfratz L_sc F_sc L π_G π
    hπG_cont hπG_surj hπG_cent hπG_ker_fin hπG_haar
    hπ_cont hπ_surj hπ_cent hπ_ker_fin hπ_haar hcompat ?_
  intro hℓ_let ℓ_conf hℓ M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
  have hδZ_pos : 0 < @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG :=
    (@log_sheetWeight_smallField_neg_exp_bound G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG).1
  obtain ⟨L_box, α_seq, hbI_in, hbII_in⟩ :=
    hcurved_twoBridge hℓ hβc hδ_lo hδ_zero K hK_top hcold_sc
  refine ⟨α_seq, fun ⦃n⦄ hn {δ} hδ ↦ ?_, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  · obtain ⟨ε_col, hε_col0, hcol_ev⟩ := hbI_in hn hδ
    let C_box : ℝ := 6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ)
    let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
    let a_lat := twoLoopSpacing ℓ_conf M₁
    have ha_pos : ∀ m : ℕ, 0 < a_lat m :=
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    have hbeat :=
      (free_alpha_schedule_beats_all_polynomial_scales hδZ_pos a_lat ha_pos (4 * n)).2
    have hk_pos : 0 < killingRatio L := killingRatio_pos L
    let ε_mon : ℕ → ℝ := fun m ↦
      ((killingRatio L)⁻¹ ^ n * C_box) *
        ((a_lat m) ^ (-(4 * n : ℤ)) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat (4 * n) m * (δ_Z / 2))))
    have hε_mon0 : Tendsto ε_mon atTop (𝓝 0) := by
      have hm := hbeat.const_mul ((killingRatio L)⁻¹ ^ n * C_box)
      rwa [mul_zero] at hm
    have hcol0 : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m) atTop (𝓝 0) := by
      have hm := hε_col0.const_mul (48 * ((L_box + 1 : ℕ) : ℝ) ^ 3)
      rwa [mul_zero] at hm
    refine ⟨fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m + ε_mon m,
      by simpa using hcol0.add hε_mon0, ?_⟩
    filter_upwards [hcol_ev] with m hm y hy_sh hy_bl
    refine (hm y hy_sh hy_bl).trans (add_le_add le_rfl ?_)
    have hZ_pow : |canonicalCubeScale (killingRatio L) a_lat m| ^ n =
        (killingRatio L)⁻¹ ^ n * (a_lat m) ^ (-(4 * n : ℤ)) := by
      unfold canonicalCubeScale
      have hc_pos : 0 < (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 :=
        mul_pos (inv_pos.mpr hk_pos) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
      have hexp : (-(4 * (n : ℤ))) = -(((4 * n : ℕ) : ℤ)) := by push_cast; ring
      rw [abs_of_pos hc_pos, mul_pow, ← pow_mul, hexp, _root_.zpow_neg, zpow_natCast,
        ← inv_pow]
    rw [hZ_pow]
    dsimp only [ε_mon, C_box]
    exact le_of_eq (by ring)
  · obtain ⟨ε_duh, ε_op, hε_duh0, hε_op0, hduh, hop⟩ := hbII_in hn hδ
    have hN_nz : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
      fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    exact @bridgeII_of_duhamel_plaqCov_decay G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      d_sc F_sc L π_G hπG_cont iFinKerG (twoLoopTorusSide M₁ K) hN_nz
      (twoLoopSpacing ℓ_conf M₁) (twoLoopBetaSchedule G L β_cross δβ) α_seq
      (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
      n hn δ hδ ε_duh ε_op hε_duh0 hε_op0 hduh hop

end UpgradedTwoBridgeLayer3AWeld

end

end Aperanton.QuotientSheetInvariantAndCurvedBridge4D
