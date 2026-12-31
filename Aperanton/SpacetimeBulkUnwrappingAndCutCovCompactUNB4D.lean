/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Spacetime Bulk Unwrapping, Middle-Half Slab Cut Projection, and Side-After-Ceiling `(UNB)`
  (`Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`)

Unifies five pairwise-independent `HEAD` (`50df0b1983`) organs (`MLSU`, `FCCP`, `ASGK`, `L3AM`,
`ICAC`) into an unconditional spacetime-bulk & middle-half-slab unwrapping + cut-projection
variance framework for `(UNB)` (`SBUC1`--`SBUC4`), reconciling `§9CO`--`§9CW`:

1. **`SBUC1` (`bulkInteriorAvgPlaq`, `middleHalfSlabFinset`, `middleHalfSlabAvgPlaq`,
   `swapInner_spatialShift_invariant`, `ymCov4D_midpoint_eq_bulkInteriorAvgPlaq`):**
   - Proves **unconditionally** (`0` open hypotheses) that `swapInner s β Ms m` is invariant under
     all `(2 * (m + 1))^3` spatial translations `shiftConfig (consSite4D 0 v)` on
     `cons4 (m + 1) Ms`;
   - Combines `MLSU3a` (`localShift_mul_swapMean_eq_neg_ymCov4D_interior`, which holds at **every**
     interior slice `j₀ : Fin m`) with spatial translation invariance to prove **unconditionally**
     (`0` open hypotheses) that `ymCov4D(midpointPlaqSum, swapInner)` equals both
     `ymCov4D(bulkInteriorAvgPlaq, swapInner)` (averaging `sitePlaqSum` over all
     `m * (2 * (m + 1))^3` interior spacetime sites) AND `ymCov4D(middleHalfSlabAvgPlaq, swapInner)`
     (averaging over the middle temporal slab `[m / 4, 3 * m / 4] × (2 * L)^3`, separated by
     distance `≥ ⌊m / 4⌋` from both seam slices `0` and `m`).
2. **`SBUC2` (`cutIntLinkPred`, `patchCutIntLinks`, `condExpCut`,
   `defectSlope_le_of_middleHalfSlab_var_and_cutProj_var`):**
   - Constructs the exact Gibbs conditional expectation `condExpCut` onto the seam/cut boundary
     `(bS 0, bS (Fin.last m), bC)` (`0` uniform `2T` collars, `0` patch-arc hierarchies per
     `§9CO`--`§9CQ`, `§9CU`);
   - Proves **unconditionally** (`0` open hypotheses) on `{swapDefect4D ≤ 1 / 75}` (`0 ≤ β`,
     `0 < m`) the tower law, Pythagorean variance contraction `0 ≤ ymVar4D (condExpCut Φ) ≤
     ymVar4D Φ`, and the exact variance-product bounds:
     `defectSlope s β (m + 1) ≤ 32 * (m + 1)^4 *
     √(ymVar4D (condExpCut middleHalfSlabAvgPlaq)) * √(ymVar4D swapInner) ≤
     32 * (m + 1)^4 * √(ymVar4D middleHalfSlabAvgPlaq) * √(ymVar4D swapInner)`
     (where `ymVar4D middleHalfSlabAvgPlaq = O(χ_plaq / L^4)` under bounded 4D plaquette
     susceptibility!).
3. **`SBUC3` (`unboundedCold_of_compact_ceiling_middleSlab_cutCov`,
   `simplyConnected_and_centralCover_clayComplete4D_of_middleSlab_cutCov`,
   `all20_middleSlab_unwrapping_and_layer3A_partition`):**
   - Side-after-ceiling `FCCP4a` (`J_B` and `K_B` chosen **after** ceiling `0 < B`, trapped on
     `[lastColdOf G L (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}`, `§9CQ.1`-safe) `(UNB)` welds,
     `GroundedYangMills4D`, `ICAC`, and separated-transfer `CC4a` crown welds across all `20`
     `CompactSimpleGaugeFamily` constructors.
4. **`SBUC4` (`su2_and_su3_beta_zero_bulkUnwrapping_and_cutVar_checks`,
   `sbuc_su2_mixedAction_logConcavity_vs_bhanotCreutz_and_so3_spin8_foils`):**
   - Concrete `Rule 15.6` `SU2Group` and `SUNGroup 3` (`SU3Group`) checks at `β = 0` (`0` open
     hypotheses) and `SU(2)` mixed-action / `SO(3)` / `Spin(8)` contrast controls.

## What this file does not prove (Law 51 Candor)

* Compact-ceiling middle-slab susceptibility × cut-projection variance bounds on
  `[lastColdOf, B] ∩ {swapDefect4D ≤ 1 / 75}`, `CoverSpanningCutSetLayer2AHyp`, separated-point
  `hlayer3A_transfer`, and Layer-3B continuum packages remain explicit conditional hypotheses in
  `SBUC3`.
* `(UNB)` is not proved; `hcold_sc` is not proved; `hoffB` is not proved; `hmgf` is not proved;
  `CLAY_STATEMENT_4D` remains `OPEN`; and the 4D continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UnboundedCold Aperanton.Psychrotes
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
  (su2MixedPlaqLogCurv freeSixPlanePlaqSymbol freeElectricPlaqSymbol
    freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split
    unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave)
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVOctaveScales4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

noncomputable section

/-!
## Section 1 (`SBUC1`): Spatial `(2L)^3`-Shift Invariance of `swapInner` & Unconditional Spacetime
Bulk / Middle-Half Slab Unwrapping (`0` Open Hypotheses)
-/

/-- Uniform spacetime average of the 6-plaquette sum `sitePlaqSum` over all
    `m * (2 * (m + 1))^3` interior sites `(j, y) : Fin m × Site3D (spaceSides m)` of
    `cons4 (m + 1) (spaceSides m)` (`0 < m`). -/
def bulkInteriorAvgPlaq (G : Type*) [Group G] (s : G → ℝ) (m : ℕ) (_ : 0 < m)
    (U : Link4D (cons4 (m + 1) (spaceSides m)) → G) : ℝ :=
  (((m * Fintype.card (Site3D (spaceSides m)) : ℕ) : ℝ))⁻¹ *
    ∑ j : Fin m, ∑ y : Site3D (spaceSides m),
      sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U

/-- Middle temporal slab index set `{j : Fin m | m / 4 ≤ j.val ∧ j.val ≤ (3 * m) / 4}`,
    separated by `≥ ⌊m / 4⌋` from both seam slices `0` and `m` and always containing
    `midpointFin m hm` for every `0 < m`. -/
def middleHalfSlabFinset (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ m / 4 ≤ j.val ∧ j.val ≤ (3 * m) / 4

/-- Uniform spacetime average of `sitePlaqSum` over the middle temporal slab
    `middleHalfSlabFinset m × Site3D (spaceSides m)` on `cons4 (m + 1) (spaceSides m)`. -/
def middleHalfSlabAvgPlaq (G : Type*) [Group G] (s : G → ℝ) (m : ℕ) (_ : 0 < m)
    (U : Link4D (cons4 (m + 1) (spaceSides m)) → G) : ℝ :=
  ((((middleHalfSlabFinset m).card * Fintype.card (Site3D (spaceSides m)) : ℕ) : ℝ))⁻¹ *
    ∑ j ∈ middleHalfSlabFinset m, ∑ y : Site3D (spaceSides m),
      sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U

private lemma consSite4D_add_zero_left {L : ℕ} {Ms : Fin 3 → ℕ}
    (t : ZMod L) (y v : Site3D Ms) :
    consSite4D t y + consSite4D 0 v = consSite4D t (y + v) := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · change (t + 0 : ZMod L) = t
    exact add_zero t
  · rfl

private lemma shiftConfig_consSite4D_zero {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} {Ms : Fin 3 → ℕ}
    (v : Site3D Ms) (U : Link4D (cons4 L Ms) → G)
    (t : ZMod L) (y : Site3D Ms) (μ : Fin 4) :
    shiftConfig (consSite4D 0 v) U (consSite4D t y, μ) =
      U (consSite4D t (y - v), μ) := by
  have hsite : consSite4D t (y - v) + consSite4D 0 v = consSite4D t y := by
    rw [consSite4D_add_zero_left, sub_add_cancel]
  rw [← hsite]
  exact Peristrophe.shiftConfig_apply (G := G) (N := cons4 L Ms)
    (consSite4D 0 v) U (consSite4D t (y - v)) μ

private lemma shiftSite3D_sub_right {Ms : Fin 3 → ℕ} (y v : Site3D Ms) (a : Fin 3) :
    shiftSite3D y a - v = shiftSite3D (y - v) a := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [shiftSite3D, Pi.sub_apply, Function.update_self]
    ring
  · simp [shiftSite3D, hb]

private lemma tempW_spatial_sub {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]
    (w : Plane4 → G → ℝ) (v : Site3D Ms)
    (τ : Site3D Ms → G) (V V' : Link3D Ms → G) :
    tempW G w (fun y ↦ τ (y - v))
        (fun e ↦ V (e.1 - v, e.2)) (fun e ↦ V' (e.1 - v, e.2)) =
      tempW G w τ V V' := by
  unfold tempW
  let eqv : Link3D Ms ≃ Link3D Ms :=
    (Equiv.subRight v).prodCongr (Equiv.refl (Fin 3))
  rw [← eqv.prod_comp (fun e : Link3D Ms ↦
    w (tempPlane e.2) (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have he1 : (eqv e).1 = e.1 - v := rfl
  have he2 : (eqv e).2 = e.2 := rfl
  have he0 : eqv e = (e.1 - v, e.2) := Prod.ext he1 he2
  rw [he1, he2, he0]
  dsimp only
  rw [shiftSite3D_sub_right]

/-- **`SBUC1a` (`swapInner_spatialShift_invariant`).**
    Unconditional spatial-translation invariance of `swapInner` (`0` open hypotheses):
    for every `v : Site3D Ms` and `U : Link4D (cons4 (m + 1) Ms) → G`,
    `swapInner s β Ms m (shiftConfig (consSite4D 0 v) U) = swapInner s β Ms m U`. -/
theorem swapInner_spatialShift_invariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (v : Site3D Ms) (U : Link4D (cons4 (m + 1) Ms) → G) :
    swapInner s β Ms m (shiftConfig (consSite4D 0 v) U) =
      swapInner s β Ms m U := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  set sv : Site4D (cons4 (m + 1) Ms) := consSite4D 0 v
  have hbC : ∀ W : Link4D (cons4 (m + 1) Ms) → G,
      bC ((selfEquiv G Ms m).symm (shiftConfig sv W)) =
        fun y ↦ bC ((selfEquiv G Ms m).symm W) (y - v) := fun W ↦ by
    funext y
    change (selfEquiv G Ms m).symm (shiftConfig sv W) (Sum.inr (Sum.inr y)) =
      (selfEquiv G Ms m).symm W (Sum.inr (Sum.inr (y - v)))
    rw [selfEquiv_symm_apply, selfEquiv_symm_apply, selfLinkEquiv_cut, selfLinkEquiv_cut]
    exact shiftConfig_consSite4D_zero v W (timeOf m (Fin.last m)) y 0
  have hbS : ∀ (W : Link4D (cons4 (m + 1) Ms) → G) (j : Fin (m + 1)),
      bS ((selfEquiv G Ms m).symm (shiftConfig sv W)) j =
        fun e ↦ bS ((selfEquiv G Ms m).symm W) j (e.1 - v, e.2) := fun W j ↦ by
    funext e
    change (selfEquiv G Ms m).symm (shiftConfig sv W) (Sum.inl (j, e)) =
      (selfEquiv G Ms m).symm W (Sum.inl (j, (e.1 - v, e.2)))
    rw [selfEquiv_symm_apply, selfEquiv_symm_apply, selfLinkEquiv_slice, selfLinkEquiv_slice]
    exact shiftConfig_consSite4D_zero v W (timeOf m j) e.1 (Fin.succ e.2)
  have hsw_inv : ∀ U' : Link4D (cons4 (m + 1) Ms) → G,
      swapWeight s β Ms m (shiftConfig sv U) (shiftConfig sv U') =
        swapWeight s β Ms m U U' := fun U' ↦ by
    unfold swapWeight swapW kRaw kSelf
    rw [hbC U, hbC U', hbS U 0, hbS U (Fin.last m), hbS U' 0, hbS U' (Fin.last m),
      tempW_spatial_sub, tempW_spatial_sub, tempW_spatial_sub, tempW_spatial_sub]
  unfold swapInner
  rw [← Peristrophe.ymExpect4D_shiftConfig (G := G) (N := cons4 (m + 1) Ms) s β sv
    (fun U' ↦ swapWeight s β Ms m (shiftConfig sv U) U')]
  simp_rw [hsw_inv]

private lemma continuous_swapInner_sbuc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) :
    Continuous (swapInner (G := G) s β Ms m) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hw : ∀ p, Continuous (wilsonP s β p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hsw : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦
        wilsonBoltzmann4D s β p.2 * swapWeight s β Ms m p.1 p.2) := by
    refine ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul ?_
    unfold swapWeight swapW
    have hs1 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
        (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.1) :=
      (continuous_selfEquiv_symm G Ms m).comp continuous_fst
    have hs2 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
        (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.2) :=
      (continuous_selfEquiv_symm G Ms m).comp continuous_snd
    exact ((continuous_kRaw hw).comp (hs1.prodMk hs2)).div
      (((continuous_kSelf hw).comp hs1).mul ((continuous_kSelf hw).comp hs2))
      (fun _ ↦ mul_ne_zero (kSelf_wilsonP_pos s β _).ne' (kSelf_wilsonP_pos s β _).ne')
  have hint := continuous_parametric_integral_of_continuous
    (μ := linkHaar4D G (cons4 (m + 1) Ms))
    (f := fun U U' ↦ wilsonBoltzmann4D s β U' * swapWeight s β Ms m U U')
    hsw isCompact_univ
  simp only [Measure.restrict_univ] at hint
  exact hint.div_const (wilsonPartition4D G s β (cons4 (m + 1) Ms))

private lemma ymCov4D_slabAvg_eq_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → (Link4D N → G) → ℝ) (hf : ∀ i ∈ S, Continuous (f i))
    {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {c₀ : ℝ} (hc₀ : ∀ i ∈ S, ymCov4D G s β N (f i) H = c₀) :
    ymCov4D G s β N
        (fun U ↦ ((S.card : ℝ))⁻¹ * ∑ i ∈ S, f i U) H = c₀ := by
  set w : ℝ := ((S.card : ℝ))⁻¹
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 : ymExpect4D G s β N (fun U ↦ (w * ∑ i ∈ S, f i U) * H U) =
      w * ∑ i ∈ S, ymExpect4D G s β N (fun U ↦ f i U * H U) := by
    have hrew : (fun U : Link4D N → G ↦ (w * ∑ i ∈ S, f i U) * H U) =
        fun U ↦ w * ∑ i ∈ S, (f i U * H U) := by
      funext U; rw [mul_assoc, Finset.sum_mul]
    rw [hrew, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N w _,
      Peristrophe.ymExpect4D_sum hs β S
        (fun i U ↦ f i U * H U) (fun i hi ↦ (hf i hi).mul hH)]
  have h2 : ymExpect4D G s β N (fun U ↦ w * ∑ i ∈ S, f i U) =
      w * ∑ i ∈ S, ymExpect4D G s β N (f i) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N w _,
      Peristrophe.ymExpect4D_sum hs β S f (fun i hi ↦ hf i hi)]
  have hcov_sum : ymCov4D G s β N (fun U ↦ w * ∑ i ∈ S, f i U) H =
      w * ∑ i ∈ S, ymCov4D G s β N (f i) H := by
    unfold ymCov4D
    rw [h1, h2, mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [hcov_sum, Finset.sum_congr rfl hc₀, Finset.sum_const, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hcard_pos.ne' c₀

private lemma midpointFin_mem_middleHalfSlabFinset {m : ℕ} (hm : 0 < m) :
    midpointFin m hm ∈ middleHalfSlabFinset m := by
  have hv : (midpointFin m hm).val = m / 2 := rfl
  unfold middleHalfSlabFinset
  rw [Finset.mem_filter, hv]
  exact ⟨Finset.mem_univ _, by omega, by omega⟩

/-- **`SBUC1b` (`ymCov4D_midpoint_eq_bulkInteriorAvgPlaq`).**
    **Unconditional Spacetime-Bulk & Middle-Half-Slab Unwrapping (`0` Open Hypotheses):**
    For every `0 < m` and `β : ℝ`:
    1. `midpointFin m hm ∈ middleHalfSlabFinset m`, and every `j ∈ middleHalfSlabFinset m`
       satisfies `m / 4 ≤ j.val ∧ m / 4 ≤ m - j.val`;
    2. For EVERY interior slice `j : Fin m` and spatial site `y : Site3D (spaceSides m)`,
       `ymCov4D ... (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y)) swapInner =
       ymCov4D ... midpointPlaqSum swapInner`;
    3. `ymCov4D ... midpointPlaqSum swapInner = ymCov4D ... bulkInteriorAvgPlaq swapInner` AND
       `ymCov4D ... midpointPlaqSum swapInner = ymCov4D ... middleHalfSlabAvgPlaq swapInner`;
    4. Whenever `0 ≤ β`, `defectSlope s β (m + 1)` equals
       `-16 * (m + 1)^4 * exp(swapDefect4D) * ymCov4D(bulkInteriorAvgPlaq, swapInner)` AND
       `-16 * (m + 1)^4 * exp(swapDefect4D) * ymCov4D(middleHalfSlabAvgPlaq, swapInner)`. -/
theorem ymCov4D_midpoint_eq_bulkInteriorAvgPlaq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {m : ℕ} (hm : 0 < m) :
    (midpointFin m hm ∈ middleHalfSlabFinset m ∧
      ∀ j ∈ middleHalfSlabFinset m, m / 4 ≤ j.val ∧ m / 4 ≤ m - j.val) ∧
    (∀ (j : Fin m) (y : Site3D (spaceSides m)),
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y))
          (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m)) ∧
    (ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) =
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (bulkInteriorAvgPlaq G s m hm) (swapInner s β (spaceSides m) m) ∧
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) =
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (middleHalfSlabAvgPlaq G s m hm) (swapInner s β (spaceSides m) m)) ∧
    (0 ≤ β →
      defectSlope (G := G) s β (m + 1) =
        -16 * ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (swapDefect4D G s β (m + 1)) *
          ymCov4D G s β (cons4 (m + 1) (spaceSides m))
            (bulkInteriorAvgPlaq G s m hm) (swapInner s β (spaceSides m) m) ∧
      defectSlope (G := G) s β (m + 1) =
        -16 * ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (swapDefect4D G s β (m + 1)) *
          ymCov4D G s β (cons4 (m + 1) (spaceSides m))
            (middleHalfSlabAvgPlaq G s m hm) (swapInner s β (spaceSides m) m)) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hmid_mem := midpointFin_mem_middleHalfSlabFinset hm
  have hdist : ∀ j ∈ middleHalfSlabFinset m, m / 4 ≤ j.val ∧ m / 4 ≤ m - j.val := by
    intro j hj
    have hf := (Finset.mem_filter.mp hj).2
    exact ⟨hf.1, by omega⟩
  have hsite_eq : ∀ (j : Fin m) (y : Site3D (spaceSides m)),
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y))
          (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) := by
    intro j y
    set sv : Site4D (cons4 (m + 1) (spaceSides m)) := consSite4D 0 y
    have hplaq_sh : ∀ U : Link4D (cons4 (m + 1) (spaceSides m)) → G,
        sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) (shiftConfig sv U) =
          sitePlaqSum G s (consSite4D (timeOf m j.castSucc) 0) U := fun U ↦ by
      unfold sitePlaqSum
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      have hadd : consSite4D (timeOf m j.castSucc) 0 + sv =
          consSite4D (timeOf m j.castSucc) y := by
        rw [consSite4D_add_zero_left, zero_add]
      rw [← hadd, Peristrophe.plaquetteHolonomy4D_shiftConfig]
    have hspat : ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y))
          (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) 0))
          (swapInner s β (spaceSides m) m) := by
      unfold ymCov4D
      rw [← Peristrophe.ymExpect4D_shiftConfig (G := G) s β sv
          (fun U ↦ sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U *
            swapInner s β (spaceSides m) m U),
        ← Peristrophe.ymExpect4D_shiftConfig (G := G) s β sv
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y))]
      have hsw_sh : ∀ U : Link4D (cons4 (m + 1) (spaceSides m)) → G,
          swapInner s β (spaceSides m) m (shiftConfig sv U) =
            swapInner s β (spaceSides m) m U :=
        fun U ↦ swapInner_spatialShift_invariant s β (spaceSides m) m y U
      simp_rw [hplaq_sh, hsw_sh]
    have hslice : ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (sitePlaqSum G s (consSite4D (timeOf m j.castSucc) 0))
          (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) := by
      have hj := localShift_mul_swapMean_eq_neg_ymCov4D_interior G hs β m j
      have hm0 := localShift_mul_swapMean_eq_neg_ymCov4D_interior G hs β m (midpointFin m hm)
      unfold midpointPlaqSum
      linarith
    exact hspat.trans hslice
  have hsw_cont := continuous_swapInner_sbuc hs β (spaceSides m) m
  have hslab_gen : ∀ (S : Finset (Fin m)), S.Nonempty →
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (fun U ↦ (((S.card * Fintype.card (Site3D (spaceSides m)) : ℕ) : ℝ))⁻¹ *
          ∑ j ∈ S, ∑ y : Site3D (spaceSides m),
            sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U)
        (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) := by
    intro S hS_ne
    let P := S ×ˢ (Finset.univ : Finset (Site3D (spaceSides m)))
    have hP_card : P.card = S.card * Fintype.card (Site3D (spaceSides m)) := by
      rw [Finset.card_product, Finset.card_univ]
    have hP_ne : P.Nonempty := hS_ne.product ⟨0, Finset.mem_univ 0⟩
    have hfn_eq : (fun U : Link4D (cons4 (m + 1) (spaceSides m)) → G ↦
          (((S.card * Fintype.card (Site3D (spaceSides m)) : ℕ) : ℝ))⁻¹ *
            ∑ j ∈ S, ∑ y : Site3D (spaceSides m),
              sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U) =
        fun U ↦ ((P.card : ℝ))⁻¹ * ∑ p ∈ P,
          sitePlaqSum G s (consSite4D (timeOf m p.1.castSucc) p.2) U := by
      funext U
      rw [← hP_card, Finset.sum_product]
    rw [hfn_eq]
    exact ymCov4D_slabAvg_eq_const hs β P hP_ne
      (fun p ↦ sitePlaqSum G s (consSite4D (timeOf m p.1.castSucc) p.2))
      (fun p _ ↦ continuous_sitePlaqSum G hs _)
      hsw_cont
      (fun p _ ↦ hsite_eq p.1 p.2)
  have hbulk_eq : ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) =
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (bulkInteriorAvgPlaq G s m hm) (swapInner s β (spaceSides m) m) := by
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨midpointFin m hm, Finset.mem_univ _⟩
    have h := hslab_gen Finset.univ huniv_ne
    have hcard_m : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
    rw [hcard_m] at h
    exact h.symm
  have hmid_slab_eq : ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) =
      ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (middleHalfSlabAvgPlaq G s m hm) (swapInner s β (spaceSides m) m) :=
    (hslab_gen (middleHalfSlabFinset m) ⟨midpointFin m hm, hmid_mem⟩).symm
  refine ⟨⟨hmid_mem, hdist⟩, hsite_eq, ⟨hbulk_eq, hmid_slab_eq⟩, fun hβ ↦ ?_⟩
  have hds := defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G hs hβ hm
  exact ⟨by rw [hds, hbulk_eq], by rw [hds, hmid_slab_eq]⟩

/-!
## Section 2 (`SBUC2`): Cut-Boundary Conditional Projection `condExpCut`, Pythagorean Variance
Contraction, & Unconditional Sublevel Slope Bound (`0` Open Hypotheses)
-/

/-- Strict interior slab links of `cons4 (m + 1) Ms` (all links outside the seam/cut boundary
    `(bS 0, bS (Fin.last m), bC)`). -/
def cutIntLinkPred (Ms : Fin 3 → ℕ) (m : ℕ) (e : Link4D (cons4 (m + 1) Ms)) : Prop :=
  match (selfLinkEquiv Ms m).symm e with
  | Sum.inl (j, _) => j ≠ 0 ∧ j ≠ Fin.last m
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr _) => False

instance instDecidableCutIntLinkPred (Ms : Fin 3 → ℕ) (m : ℕ) :
    DecidablePred (cutIntLinkPred Ms m) := by
  intro e
  unfold cutIntLinkPred
  cases (selfLinkEquiv Ms m).symm e with
  | inl p => exact instDecidableAnd
  | inr q =>
    cases q with
    | inl _ => exact instDecidableTrue
    | inr _ => exact instDecidableFalse

/-- Patches strict interior links `u_in` onto the seam/cut boundary links of `W`. -/
def patchCutIntLinks {G : Type*} (Ms : Fin 3 → ℕ) (m : ℕ)
    (u_in : Subtype (cutIntLinkPred Ms m) → G)
    (W : Link4D (cons4 (m + 1) Ms) → G) : Link4D (cons4 (m + 1) Ms) → G :=
  fun e ↦ if he : cutIntLinkPred Ms m e then u_in ⟨e, he⟩ else W e

/-- Exact Gibbs conditional expectation on `cons4 (m + 1) Ms` given the seam/cut boundary
    `(bS 0, bS (Fin.last m), bC)`. -/
def condExpCut (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ)
    (W : Link4D (cons4 (m + 1) Ms) → G) : ℝ :=
  (∫ u_in : Subtype (cutIntLinkPred Ms m) → G,
      wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W) *
        Φ (patchCutIntLinks Ms m u_in W)
      ∂(Measure.pi fun _ : Subtype (cutIntLinkPred Ms m) ↦ probHaar G)) /
    (∫ u_in : Subtype (cutIntLinkPred Ms m) → G,
      wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W)
      ∂(Measure.pi fun _ : Subtype (cutIntLinkPred Ms m) ↦ probHaar G))

private lemma continuous_condExpCut
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (condExpCut G s β Ms m Φ) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  let μ_in : Measure (Subtype (cutIntLinkPred Ms m) → G) :=
    Measure.pi fun _ ↦ probHaar G
  have _ : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have hpatch : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Subtype (cutIntLinkPred Ms m) → G) ↦ patchCutIntLinks Ms m p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchCutIntLinks
    by_cases he : cutIntLinkPred Ms m e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype (cutIntLinkPred Ms m))).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Subtype (cutIntLinkPred Ms m) → G) ↦
        wilsonBoltzmann4D s β (patchCutIntLinks Ms m p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hden := continuous_parametric_integral_of_continuous (μ := μ_in)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hden
  have hnum := continuous_parametric_integral_of_continuous (μ := μ_in)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W) *
      Φ (patchCutIntLinks Ms m u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  have hZ_pos : ∀ W : Link4D (cons4 (m + 1) Ms) → G,
      0 < ∫ u_in, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W) ∂μ_in := fun W ↦ by
    have hf_cont : Continuous
        (fun u_in ↦ wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W)) :=
      (continuous_wilsonBoltzmann4D G hs β).comp (continuous_pi fun e ↦ by
        unfold patchCutIntLinks
        by_cases he : cutIntLinkPred Ms m e
        · simp only [he, ↓reduceDIte]; exact continuous_apply _
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u₀, _, hu₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hmono : (∫ _u, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u₀ W) ∂μ_in) ≤
        ∫ u_in, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in W) ∂μ_in :=
      integral_mono (integrable_const _)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (wilsonBoltzmann4D_pos s β _) hmono
  exact hnum.div hden fun W ↦ (hZ_pos W).ne'

private lemma ymExpect4D_mul_condExpCut_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {G_cut Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ}
    (hG_cont : Continuous G_cut) (hΦ_cont : Continuous Φ)
    (hG_cut : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
      (∀ e : Link4D (cons4 (m + 1) Ms), ¬ cutIntLinkPred Ms m e → U₁ e = U₂ e) →
      G_cut U₁ = G_cut U₂) :
    ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ G_cut U * Φ U) =
      ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U ↦ G_cut U * condExpCut G s β Ms m Φ U) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  unfold ymExpect4D
  congr 1
  let P := cutIntLinkPred Ms m
  let me := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Link4D (cons4 (m + 1) Ms) ↦ G) P
  let μ_in : Measure (Subtype P → G) := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure ({e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G) :=
    Measure.pi fun _ ↦ probHaar G
  have _ : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have _ : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out)
      (linkHaar4D G (cons4 (m + 1) Ms)) :=
    (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cons4 (m + 1) Ms) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G) →
      (Link4D (cons4 (m + 1) Ms) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G)
      (w_out : {e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchCutIntLinks Ms m u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchCutIntLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := continuous_condExpCut hs β Ms m hΦ_cont
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cons4 (m + 1) Ms) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_cut (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_cut (me.symm p) * condExpCut G s β Ms m Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype P → G,
      G_cut (me.symm (u_in, w_out)) = G_cut (liftOut w_out) :=
    fun u_in ↦ hG_cut _ _ fun e he ↦ by rw [hme_patch]; simp [patchCutIntLinks, he]
  have hC_indep : ∀ u_in : Subtype P → G,
      condExpCut G s β Ms m Φ (me.symm (u_in, w_out)) =
        condExpCut G s β Ms m Φ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype P → G,
        patchCutIntLinks Ms m v_in (me.symm (u_in, w_out)) =
          patchCutIntLinks Ms m v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : cutIntLinkPred Ms m e
      · simp only [patchCutIntLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchCutIntLinks, he, ↓reduceDIte]
    unfold condExpCut
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_cut (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      G_cut (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out)) *
          Φ (patchCutIntLinks Ms m u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_cut (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        G_cut (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out)) *
            Φ (patchCutIntLinks Ms m u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hZ_ne : (∫ u_in, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out))
      ∂μ_in) ≠ 0 := by
    have hf_cont : Continuous (fun u_in ↦
        wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out))) :=
      hB_cont.comp (continuous_pi fun e ↦ by
        unfold patchCutIntLinks
        by_cases he : cutIntLinkPred Ms m e
        · simp only [he, ↓reduceDIte]; exact continuous_apply _
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u₀, _, hu₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hmono : (∫ _u, wilsonBoltzmann4D s β
          (patchCutIntLinks Ms m u₀ (liftOut w_out)) ∂μ_in) ≤
        ∫ u_in, wilsonBoltzmann4D s β
          (patchCutIntLinks Ms m u_in (liftOut w_out)) ∂μ_in :=
      integral_mono (integrable_const _)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (lt_of_lt_of_le (wilsonBoltzmann4D_pos s β _) hmono).ne'
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_cut (me.symm (u_in, w_out)) *
          condExpCut G s β Ms m Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (G_cut (liftOut w_out) * condExpCut G s β Ms m Φ (liftOut w_out)) *
        ∫ u_in, wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_cut (me.symm (u_in, w_out)) *
            condExpCut G s β Ms m Φ (me.symm (u_in, w_out))) =
        (G_cut (liftOut w_out) * condExpCut G s β Ms m Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchCutIntLinks Ms m u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  rw [hlhs_pull, hrhs_pull]
  unfold condExpCut
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

private lemma ymCov4D_cauchy_schwarz_ymVar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    0 ≤ ymVar4D G s β N F ∧
    0 ≤ ymVar4D G s β N H ∧
    |ymCov4D G s β N F H| ≤
      Real.sqrt (ymVar4D G s β N F) *
        Real.sqrt (ymVar4D G s β N H) := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hnn : ∀ A : (Link4D N → G) → ℝ,
      0 ≤ ymExpect4D G s β N (fun U ↦ (A U) ^ 2) := fun A ↦
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
  have hcov_cen : ∀ {X Y : (Link4D N → G) → ℝ}, Continuous X → Continuous Y →
      ymCov4D G s β N X Y =
        ymExpect4D G s β N
          (fun U ↦ (X U - ymExpect4D G s β N X) * (Y U - ymExpect4D G s β N Y)) := by
    intro X Y hX hY
    set mX := ymExpect4D G s β N X
    set mY := ymExpect4D G s β N Y
    have hexp : (fun U : Link4D N → G ↦ (X U - mX) * (Y U - mY)) =
        fun U ↦ (X U * Y U + (-mY) * X U) + ((-mX) * Y U + mX * mY) := by
      funext U; ring
    have hc1 : Continuous (fun U : Link4D N → G ↦ X U * Y U + (-mY) * X U) :=
      (hX.mul hY).add (continuous_const.mul hX)
    have hc2 : Continuous (fun U : Link4D N → G ↦ (-mX) * Y U + mX * mY) :=
      (continuous_const.mul hY).add continuous_const
    rw [hexp,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hc1 hc2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ X U * Y U) (F' := fun U ↦ (-mY) * X U)
        (hX.mul hY) (continuous_const.mul hX),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ (-mX) * Y U) (F' := fun _ ↦ mX * mY)
        (continuous_const.mul hY) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-mY) _,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-mX) _,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (mX * mY)]
    unfold ymCov4D mX mY; ring
  have hvarF : ymVar4D G s β N F =
      ymExpect4D G s β N (fun U ↦ (F U - ymExpect4D G s β N F) ^ 2) := by
    unfold ymVar4D; rw [hcov_cen hF hF]; congr 1; funext U; ring
  have hvarH : ymVar4D G s β N H =
      ymExpect4D G s β N (fun U ↦ (H U - ymExpect4D G s β N H) ^ 2) := by
    unfold ymVar4D; rw [hcov_cen hH hH]; congr 1; funext U; ring
  have hvF_nn : 0 ≤ ymVar4D G s β N F := by rw [hvarF]; exact hnn _
  have hvH_nn : 0 ≤ ymVar4D G s β N H := by rw [hvarH]; exact hnn _
  refine ⟨hvF_nn, hvH_nn, ?_⟩
  set A : (Link4D N → G) → ℝ := fun U ↦ F U - ymExpect4D G s β N F
  set B : (Link4D N → G) → ℝ := fun U ↦ H U - ymExpect4D G s β N H
  have hA : Continuous A := hF.sub continuous_const
  have hB : Continuous B := hH.sub continuous_const
  set EA := ymExpect4D G s β N (fun U ↦ (A U) ^ 2)
  set EB := ymExpect4D G s β N (fun U ↦ (B U) ^ 2)
  set EAB := ymExpect4D G s β N (fun U ↦ A U * B U)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * EA + 2 * t * EAB + EB := fun t ↦ by
    have h0 := hnn (fun U ↦ t * A U + B U)
    have hexp : (fun U : Link4D N → G ↦ (t * A U + B U) ^ 2) =
        fun U ↦ (t ^ 2 * (A U) ^ 2 + 2 * t * (A U * B U)) + (B U) ^ 2 := by
      funext U; ring
    have hA2 : Continuous (fun U : Link4D N → G ↦ (A U) ^ 2) := hA.pow 2
    have hB2 : Continuous (fun U : Link4D N → G ↦ (B U) ^ 2) := hB.pow 2
    have hq1 : Continuous (fun U : Link4D N → G ↦ t ^ 2 * (A U) ^ 2 + 2 * t * (A U * B U)) :=
      (continuous_const.mul hA2).add (continuous_const.mul (hA.mul hB))
    rw [hexp,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hq1 hB2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ t ^ 2 * (A U) ^ 2) (F' := fun U ↦ 2 * t * (A U * B U))
        (continuous_const.mul hA2) (continuous_const.mul (hA.mul hB)),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (t ^ 2) _,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (2 * t) _] at h0
    exact h0
  rw [hcov_cen hF hH, hvarF, hvarH]
  change |EAB| ≤ Real.sqrt EA * Real.sqrt EB
  have hEA_nn : 0 ≤ EA := hnn A
  rcases eq_or_lt_of_le hEA_nn with hEA0 | hEA_pos
  · have hEAB0 : EAB = 0 := by
      by_contra hne
      have hq := hquad (-(EB + 1) / (2 * EAB))
      rw [← hEA0, mul_zero, zero_add] at hq
      have hcancel : 2 * (-(EB + 1) / (2 * EAB)) * EAB = -(EB + 1) := by field_simp [hne]
      linarith
    rw [hEAB0, abs_zero, ← hEA0, Real.sqrt_zero, zero_mul]
  · have hq := hquad (-EAB / EA)
    have hrew : (-EAB / EA) ^ 2 * EA + 2 * (-EAB / EA) * EAB + EB =
        EB - EAB ^ 2 / EA := by field_simp [hEA_pos.ne']; ring
    rw [hrew] at hq
    have hsq : EAB ^ 2 ≤ EA * EB := by
      have h1 : EAB ^ 2 / EA ≤ EB := by linarith
      have h2 := (div_le_iff₀ hEA_pos).mp h1
      linarith
    rw [← Real.sqrt_mul hEA_nn, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-- **`SBUC2` (`defectSlope_le_of_middleHalfSlab_var_and_cutProj_var`).**
    **Unconditional Cut-Projection Contraction & Sublevel Susceptibility × Cut-Variance Bounds
    (`0` Open Hypotheses):**
    On `cons4 (m + 1) (spaceSides m)` (`0 < m`):
    1. For EVERY continuous `Φ`, `ymExpect4D (condExpCut Φ) = ymExpect4D Φ`,
       `ymCov4D Φ swapInner = ymCov4D (condExpCut Φ) swapInner`, and
       `0 ≤ ymVar4D (condExpCut Φ) ≤ ymVar4D Φ`;
    2. Whenever `0 ≤ β` and `swapDefect4D G s β (m + 1) ≤ 1 / 75`:
       - `defectSlope s β (m + 1) ≤ 32 * (m + 1)^4 *
         √(ymVar4D (condExpCut middleHalfSlabAvgPlaq)) * √(ymVar4D swapInner)`;
       - `defectSlope s β (m + 1) ≤ 32 * (m + 1)^4 *
         √(ymVar4D middleHalfSlabAvgPlaq) * √(ymVar4D swapInner)`;
       - `defectSlope s β (m + 1) ≤ 32 * (m + 1)^4 *
         √(ymVar4D bulkInteriorAvgPlaq) * √(ymVar4D swapInner)`. -/
theorem defectSlope_le_of_middleHalfSlab_var_and_cutProj_var
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} {m : ℕ} [NeZero (m + 1)] (hm : 0 < m) :
    (∀ {Φ : (Link4D (cons4 (m + 1) (spaceSides m)) → G) → ℝ}, Continuous Φ →
      ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) =
        ymExpect4D G s β (cons4 (m + 1) (spaceSides m)) Φ ∧
      ymCov4D G s β (cons4 (m + 1) (spaceSides m)) Φ (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) (swapInner s β (spaceSides m) m) ∧
      0 ≤ ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (condExpCut G s β (spaceSides m) m Φ) ∧
      ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) ≤
        ymVar4D G s β (cons4 (m + 1) (spaceSides m)) Φ) ∧
    (0 ≤ β → swapDefect4D G s β (m + 1) ≤ 1 / 75 →
      defectSlope (G := G) s β (m + 1) ≤
        32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (swapInner s β (spaceSides m) m)) ∧
      defectSlope (G := G) s β (m + 1) ≤
        32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (middleHalfSlabAvgPlaq G s m hm)) *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (swapInner s β (spaceSides m) m)) ∧
      defectSlope (G := G) s β (m + 1) ≤
        32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (bulkInteriorAvgPlaq G s m hm)) *
          Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
            (swapInner s β (spaceSides m) m))) := by
  have hsw_cont := continuous_swapInner_sbuc hs β (spaceSides m) m
  have hsw_cut : ∀ U₁ U₂ : Link4D (cons4 (m + 1) (spaceSides m)) → G,
      (∀ e : Link4D (cons4 (m + 1) (spaceSides m)),
        ¬ cutIntLinkPred (spaceSides m) m e → U₁ e = U₂ e) →
      swapInner s β (spaceSides m) m U₁ = swapInner s β (spaceSides m) m U₂ := by
    intro U₁ U₂ hbdry
    let x₁ := (selfEquiv G (spaceSides m) m).symm U₁
    let x₂ := (selfEquiv G (spaceSides m) m).symm U₂
    have hU1 : U₁ = selfEquiv G (spaceSides m) m x₁ :=
      (MeasurableEquiv.apply_symm_apply _ U₁).symm
    have hU2 : U₂ = selfEquiv G (spaceSides m) m x₂ :=
      (MeasurableEquiv.apply_symm_apply _ U₂).symm
    have hb0 : bS x₁ 0 = bS x₂ 0 := by
      funext e3
      have hnot : ¬ cutIntLinkPred (spaceSides m) m
          (selfLinkEquiv (spaceSides m) m (Sum.inl (0, e3))) := by
        unfold cutIntLinkPred; rw [Equiv.symm_apply_apply]; exact fun h ↦ h.1 rfl
      change (selfEquiv G (spaceSides m) m).symm U₁ (Sum.inl (0, e3)) =
        (selfEquiv G (spaceSides m) m).symm U₂ (Sum.inl (0, e3))
      rw [selfEquiv_symm_apply, selfEquiv_symm_apply]; exact hbdry _ hnot
    have hbm : bS x₁ (Fin.last m) = bS x₂ (Fin.last m) := by
      funext e3
      have hnot : ¬ cutIntLinkPred (spaceSides m) m
          (selfLinkEquiv (spaceSides m) m (Sum.inl (Fin.last m, e3))) := by
        unfold cutIntLinkPred; rw [Equiv.symm_apply_apply]; exact fun h ↦ h.2 rfl
      change (selfEquiv G (spaceSides m) m).symm U₁ (Sum.inl (Fin.last m, e3)) =
        (selfEquiv G (spaceSides m) m).symm U₂ (Sum.inl (Fin.last m, e3))
      rw [selfEquiv_symm_apply, selfEquiv_symm_apply]; exact hbdry _ hnot
    have hbC : bC x₁ = bC x₂ := by
      funext y3
      have hnot : ¬ cutIntLinkPred (spaceSides m) m
          (selfLinkEquiv (spaceSides m) m (Sum.inr (Sum.inr y3))) := by
        unfold cutIntLinkPred; rw [Equiv.symm_apply_apply]; exact id
      change (selfEquiv G (spaceSides m) m).symm U₁ (Sum.inr (Sum.inr y3)) =
        (selfEquiv G (spaceSides m) m).symm U₂ (Sum.inr (Sum.inr y3))
      rw [selfEquiv_symm_apply, selfEquiv_symm_apply]; exact hbdry _ hnot
    rw [hU1, hU2]
    exact swapInner_congr_boundary G s β (spaceSides m) m hb0 hbm hbC
  have hcond_cut : ∀ {Φ : (Link4D (cons4 (m + 1) (spaceSides m)) → G) → ℝ}
      (U₁ U₂ : Link4D (cons4 (m + 1) (spaceSides m)) → G),
      (∀ e : Link4D (cons4 (m + 1) (spaceSides m)),
        ¬ cutIntLinkPred (spaceSides m) m e → U₁ e = U₂ e) →
      condExpCut G s β (spaceSides m) m Φ U₁ =
        condExpCut G s β (spaceSides m) m Φ U₂ := by
    intro Φ U₁ U₂ hbdry
    have hp : ∀ u_in : Subtype (cutIntLinkPred (spaceSides m) m) → G,
        patchCutIntLinks (spaceSides m) m u_in U₁ =
          patchCutIntLinks (spaceSides m) m u_in U₂ := by
      intro u_in; funext e
      by_cases he : cutIntLinkPred (spaceSides m) m e
      · simp only [patchCutIntLinks, he, ↓reduceDIte]
      · simp only [patchCutIntLinks, he, ↓reduceDIte, hbdry e he]
    unfold condExpCut; simp_rw [hp]
  have htower : ∀ {Φ : (Link4D (cons4 (m + 1) (spaceSides m)) → G) → ℝ}, Continuous Φ →
      ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) =
        ymExpect4D G s β (cons4 (m + 1) (spaceSides m)) Φ ∧
      ymCov4D G s β (cons4 (m + 1) (spaceSides m)) Φ (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) (swapInner s β (spaceSides m) m) ∧
      0 ≤ ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (condExpCut G s β (spaceSides m) m Φ) ∧
      ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) ≤
        ymVar4D G s β (cons4 (m + 1) (spaceSides m)) Φ := fun {Φ} hΦ ↦ by
    have hC_cont := continuous_condExpCut hs β (spaceSides m) m hΦ
    have hmean : ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) =
        ymExpect4D G s β (cons4 (m + 1) (spaceSides m)) Φ := by
      have h1 := ymExpect4D_mul_condExpCut_eq hs β (spaceSides m) m
        (G_cut := fun _ ↦ (1 : ℝ)) continuous_const hΦ (fun _ _ _ ↦ rfl)
      simpa only [one_mul] using h1.symm
    have hprod_sw : ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
          (fun U ↦ Φ U * swapInner s β (spaceSides m) m U) =
        ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
          (fun U ↦ condExpCut G s β (spaceSides m) m Φ U *
            swapInner s β (spaceSides m) m U) := by
      have h2 := ymExpect4D_mul_condExpCut_eq hs β (spaceSides m) m hsw_cont hΦ hsw_cut
      simpa only [mul_comm] using h2
    have hcov_sw : ymCov4D G s β (cons4 (m + 1) (spaceSides m)) Φ
          (swapInner s β (spaceSides m) m) =
        ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) (swapInner s β (spaceSides m) m) := by
      unfold ymCov4D; rw [hprod_sw, hmean]
    have hcs_self := ymCov4D_cauchy_schwarz_ymVar4D hs β hC_cont hΦ
    have hcov_self : ymCov4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) Φ =
        ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) := by
      unfold ymVar4D ymCov4D
      rw [ymExpect4D_mul_condExpCut_eq hs β (spaceSides m) m hC_cont hΦ hcond_cut, hmean]
    have hvC_nn := hcs_self.1
    have hvΦ_nn := hcs_self.2.1
    have hvar_le : ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m Φ) ≤
        ymVar4D G s β (cons4 (m + 1) (spaceSides m)) Φ := by
      have hineq := hcs_self.2.2
      rw [hcov_self, abs_of_nonneg hvC_nn] at hineq
      rcases eq_or_lt_of_le hvC_nn with h0 | hpos
      · rw [← h0]; exact hvΦ_nn
      · have hrt_pos : 0 < Real.sqrt (ymVar4D G s β
            (cons4 (m + 1) (spaceSides m))
            (condExpCut G s β (spaceSides m) m Φ)) := Real.sqrt_pos.mpr hpos
        have hsq := Real.mul_self_sqrt hvC_nn
        have hrt_le : Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (condExpCut G s β (spaceSides m) m Φ)) ≤
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m)) Φ) := by
          nlinarith
        have hm := mul_self_le_mul_self hrt_pos.le hrt_le
        rwa [hsq, Real.mul_self_sqrt hvΦ_nn] at hm
    exact ⟨hmean, hcov_sw, hvC_nn, hvar_le⟩
  refine ⟨htower, fun hβ h75 ↦ ?_⟩
  have hmid_cont : Continuous (middleHalfSlabAvgPlaq G s m hm) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
  have hbulk_cont : Continuous (bulkInteriorAvgPlaq G s m hm) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
  have hcut_cont := continuous_condExpCut hs β (spaceSides m) m hmid_cont
  have huw := ymCov4D_midpoint_eq_bulkInteriorAvgPlaq hs β hm
  obtain ⟨_, hcov_cut, hvC_nn, hvar_le⟩ := htower hmid_cont
  have hcs_cut := ymCov4D_cauchy_schwarz_ymVar4D hs β hcut_cont hsw_cont
  have hcs_bulk := ymCov4D_cauchy_schwarz_ymVar4D hs β hbulk_cont hsw_cont
  have hδ_cut_nn : 0 ≤ Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) *
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (swapInner s β (spaceSides m) m)) := by positivity
  have hc_cut : -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) ≤
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) *
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (swapInner s β (spaceSides m) m)) := by
    rw [huw.2.2.1.2, hcov_cut]
    exact (neg_le_abs _).trans hcs_cut.2.2
  have hsl1 := defectSlope_le_of_sublevel_midpoint_cov G hs hβ hm h75 hδ_cut_nn hc_cut
  have hsl1_assoc : defectSlope (G := G) s β (m + 1) ≤
      32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
        Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) *
        Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (swapInner s β (spaceSides m) m)) := by linarith
  have hsl2 : defectSlope (G := G) s β (m + 1) ≤
      32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
        Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq G s m hm)) *
        Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (swapInner s β (spaceSides m) m)) :=
    hsl1_assoc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_le) (by positivity))
      (Real.sqrt_nonneg _))
  have hδ_bulk_nn : 0 ≤ Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (bulkInteriorAvgPlaq G s m hm)) *
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (swapInner s β (spaceSides m) m)) := by positivity
  have hc_bulk : -ymCov4D G s β (cons4 (m + 1) (spaceSides m))
        (midpointPlaqSum G s m hm) (swapInner s β (spaceSides m) m) ≤
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (bulkInteriorAvgPlaq G s m hm)) *
      Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
        (swapInner s β (spaceSides m) m)) := by
    rw [huw.2.2.1.1]
    exact (neg_le_abs _).trans hcs_bulk.2.2
  have hsl3 := defectSlope_le_of_sublevel_midpoint_cov G hs hβ hm h75 hδ_bulk_nn hc_bulk
  exact ⟨hsl1_assoc, hsl2, by linarith⟩

/-!
## Section 3 (`SBUC3`): Side-After-Ceiling `FCCP4a` `(UNB)` & All-20-Families Crown Welds
-/

/-- **`SBUC3a` (`unboundedCold_of_compact_ceiling_middleSlab_cutCov`).**
    **Side-After-Ceiling `FCCP4a` (`§9CQ.1`-Safe) Middle-Half-Slab Cut-Variance `(UNB)` Welds
    (`2 ≤ M`, `0` `let`/`have` in `Prop`):**
    1. General `FCCP4a` divergent-reciprocal weld (`J_B` and `K_B` chosen **after** ceiling
       `0 < B` on `[lastColdOf G L (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}`) from
       `ymVar4D(condExpCut middleHalfSlabAvgPlaq) * ymVar4D(swapInner) ≤
       (K_B k / (32 * (2 ^ k * M)^4))^2`;
    2. Direct plaquette-susceptibility × cut-variance weld (`ymVar4D(middleHalfSlabAvgPlaq) ≤
       χ_B / (2 ^ k * M)^4` and `ymVar4D(condExpCut middleHalfSlabAvgPlaq) * ymVar4D(swapInner)`
       or `ymVar4D(swapInner) ≤ C_cut * (k + 1)^2 / (32^2 * (2 ^ k * M)^4)` on
       `[lastColdOf, B] ∩ {swapDefect4D ≤ 1 / 75}`) + `GroundedYangMills4D` (`U1`) weld. -/
theorem unboundedCold_of_compact_ceiling_middleSlab_cutCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM2 : 2 ≤ M) :
    ((∀ {B : ℝ}, 0 < B →
        ∃ (J_B : Set ℕ) (K_B : ℕ → ℝ),
          (∀ k ∈ J_B, 0 < K_B k) ∧
          (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
            m + 1 = 2 ^ k * M →
            ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
                    (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm)) *
                ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (swapInner L.carrier.wilsonPlaq β (spaceSides m) m) ≤
                (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
            atTop atTop) →
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) ∧
    ((∀ {B : ℝ}, 0 < B → ∃ (χ_B C_cut : ℝ), 0 < χ_B ∧ 0 < C_cut ∧
        ∀ (k m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm) ≤
              χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 ∧
            ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                (swapInner L.carrier.wilsonPlaq β (spaceSides m) m) ≤
              C_cut * ((k : ℝ) + 1) ^ 2 /
                (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) →
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) := by
  have hM_pos : 0 < M := by omega
  have hs := L.carrier.continuous_wilsonPlaq
  have hpart1 :
      (∀ {B : ℝ}, 0 < B →
        ∃ (J_B : Set ℕ) (K_B : ℕ → ℝ),
          (∀ k ∈ J_B, 0 < K_B k) ∧
          (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
            m + 1 = 2 ^ k * M →
            ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
              swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
              ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
                    (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm)) *
                ymVar4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (swapInner L.carrier.wilsonPlaq β (spaceSides m) m) ≤
                (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
            atTop atTop) →
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    intro hgen
    refine (unboundedCold_iff_compact_ceiling_divergent_slopes G L hM_pos).mpr fun {B} hB ↦ ?_
    obtain ⟨J_B, K_B, hK_pos, hvar, hdiv⟩ := hgen hB
    refine ⟨J_B, K_B, hK_pos, fun k hk β hlo hhi h75 ↦ ?_, hdiv⟩
    have h2pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
    have hNk2 : 2 ≤ 2 ^ k * M := le_trans hM2 (Nat.le_mul_of_pos_left M h2pow)
    set m : ℕ := 2 ^ k * M - 1
    have hm_eq : m + 1 = 2 ^ k * M := by omega
    have hm_pos : 0 < m := by omega
    have _ : NeZero (m + 1) := ⟨by omega⟩
    have hNk_pos : 0 < 2 ^ k * M := by omega
    have hβ_nn : 0 ≤ β := (lastColdOf_pos G L hNk_pos).le.trans hlo
    have h75_m : swapDefect4D G L.carrier.wilsonPlaq β (m + 1) ≤ 1 / 75 := by rwa [hm_eq]
    have hsbuc2 := defectSlope_le_of_middleHalfSlab_var_and_cutProj_var hs (β := β) hm_pos
    have hmid_cont : Continuous (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm_pos) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
    have hvC_nn := (hsbuc2.1 hmid_cont).2.2.1
    have hvprod := hvar k hk m hm_pos hm_eq β hlo hhi h75
    have hK_nn : 0 ≤ K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) :=
      div_nonneg (hK_pos k hk).le (by positivity)
    have hrt_le : Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
            (cons4 (m + 1) (spaceSides m))
            (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
              (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm_pos))) *
          Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
            (cons4 (m + 1) (spaceSides m))
            (swapInner L.carrier.wilsonPlaq β (spaceSides m) m)) ≤
        K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) := by
      rw [← Real.sqrt_mul hvC_nn, ← Real.sqrt_sq hK_nn]
      exact Real.sqrt_le_sqrt hvprod
    have hsl := (hsbuc2.2 hβ_nn h75_m).1
    have hds_eq : defectSlope (G := G) L.carrier.wilsonPlaq β (2 ^ k * M) =
        defectSlope (G := G) L.carrier.wilsonPlaq β (m + 1) := by rw [hm_eq]
    have hcast_eq : ((m + 1 : ℕ) : ℝ) = ((2 ^ k * M : ℕ) : ℝ) := by exact_mod_cast hm_eq
    have hmul_le : 32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
          Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
            (cons4 (m + 1) (spaceSides m))
            (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
              (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm_pos))) *
          Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
            (cons4 (m + 1) (spaceSides m))
            (swapInner L.carrier.wilsonPlaq β (spaceSides m) m)) ≤
        32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
          (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) := by
      rw [hcast_eq]
      have hassoc : 32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
            Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
                (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm_pos))) *
            Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (swapInner L.carrier.wilsonPlaq β (spaceSides m) m)) =
          32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
            (Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (condExpCut G L.carrier.wilsonPlaq β (spaceSides m) m
                  (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm_pos))) *
              Real.sqrt (ymVar4D G L.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner L.carrier.wilsonPlaq β (spaceSides m) m))) := by ring
      rw [hassoc]
      exact mul_le_mul_of_nonneg_left hrt_le (by positivity)
    have hden_ne : (32 : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 ≠ 0 := by
      have hp : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := Nat.cast_pos.mpr hNk_pos
      positivity
    rw [hds_eq]
    exact (hsl.trans hmul_le).trans_eq (mul_div_cancel₀ _ hden_ne)
  refine ⟨hpart1, fun hsusc ↦ hpart1 fun {B} hB ↦ ?_⟩
  obtain ⟨χ_B, C_cut, hχ_pos, hCc_pos, hbd⟩ := hsusc hB
  set C_prod : ℝ := Real.sqrt (χ_B * C_cut)
  have hCp_pos : 0 < C_prod := Real.sqrt_pos.mpr (mul_pos hχ_pos hCc_pos)
  have hpos_div : (0 : ℝ) < 1 / (1200 * C_prod) :=
    one_div_pos.mpr (mul_pos (by norm_num) hCp_pos)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos_div
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (Set.univ : Set ℕ).indicator
          (fun j : ℕ ↦ 1 / (1200 * (C_prod * ((j : ℝ) + 1)))) j)
      atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_univ, one_div_mul_one_div, mul_assoc]
  refine ⟨Set.univ, fun k ↦ C_prod * ((k : ℝ) + 1),
    fun k _ ↦ mul_pos hCp_pos (by positivity),
    fun k _ m hm _ hm_eq β hlo hhi h75 ↦ ?_, hdiv⟩
  obtain ⟨hvb, hvs⟩ := hbd k m hm hm_eq β hlo hhi h75
  have hmid_cont : Continuous (middleHalfSlabAvgPlaq G L.carrier.wilsonPlaq m hm) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
  have hsw_cont := continuous_swapInner_sbuc hs β (spaceSides m) m
  have hsbuc2 := defectSlope_le_of_middleHalfSlab_var_and_cutProj_var hs (β := β) hm
  have hvC_nn := (hsbuc2.1 hmid_cont).2.2.1
  have hvC_le := ((hsbuc2.1 hmid_cont).2.2.2).trans hvb
  have hvs_nn := (ymCov4D_cauchy_schwarz_ymVar4D hs β hmid_cont hsw_cont).2.1
  have hmul := mul_le_mul hvC_le hvs hvs_nn (div_nonneg hχ_pos.le (by positivity))
  have hsq_eq : χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
        (C_cut * ((k : ℝ) + 1) ^ 2 / (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) =
      (C_prod * ((k : ℝ) + 1) / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2 := by
    have hsq_cp : C_prod ^ 2 = χ_B * C_cut := Real.sq_sqrt (mul_pos hχ_pos hCc_pos).le
    have hNk_pos : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := by
      have hp : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM_pos
      exact Nat.cast_pos.mpr hp
    calc χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
            (C_cut * ((k : ℝ) + 1) ^ 2 / (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4))
        = (χ_B * C_cut) * ((k : ℝ) + 1) ^ 2 /
            ((32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) ^ 2) := by
          field_simp [hNk_pos.ne']; ring
      _ = (C_prod * ((k : ℝ) + 1) / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2 := by
          rw [← hsq_cp]; ring
  exact hmul.trans_eq hsq_eq

/-- **`SBUC3b` (`simplyConnected_and_centralCover_clayComplete4D_of_middleSlab_cutCov`).**
    Welds `SBUC3a` into `GroundedYangMills4D` (`U1`), simply-connected `ICAC`
    (`Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp`), and `§9CM`-safe separated-point
    central-cover `CC4a`. -/
theorem simplyConnected_and_centralCover_clayComplete4D_of_middleSlab_cutCov
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {M : ℕ} (hM2 : 2 ≤ M)
    (hsusc_cut : ∀ {B : ℝ}, 0 < B → ∃ (χ_B C_cut : ℝ), 0 < χ_B ∧ 0 < C_cut ∧
      ∀ (k m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
        m + 1 = 2 ^ k * M →
        ∀ β : ℝ, lastColdOf G_sc L_sc (2 ^ k * M) ≤ β → β ≤ B →
          swapDefect4D G_sc L_sc.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          ymVar4D G_sc L_sc.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G_sc L_sc.carrier.wilsonPlaq m hm) ≤
            χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 ∧
          ymVar4D G_sc L_sc.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (swapInner L_sc.carrier.wilsonPlaq β (spaceSides m) m) ≤
            C_cut * ((k : ℝ) + 1) ^ 2 /
              (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G_sc L_sc.carrier.wilsonPlaq) ∧
    (∀ (hfaith : Function.Injective L_sc.carrier.rep.ρ)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        CoverSpanningCutSetLayer2AHyp L_sc
          (FaithfulGaugeCarrier.ofSimpleLieGroup L_sc hfaith)
          ℓ_conf M₀ K (dyadicLastColdSchedule G_sc L_sc M₀)) →
      Nonempty (GroundedYangMills4D G_sc L_sc)) ∧
    (∀ (F_sc : FaithfulGaugeCarrier G_sc L_sc.repDim),
      F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq → F_sc.c_R = killingRatio L_sc →
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        {β_sc₀ : ℝ}, 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ →
      ∀ {δβ_sc : ℕ → ℝ}, (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) →
      Tendsto δβ_sc atTop (𝓝 0) →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) →
      Layer3BIdentityCoverAllChanReflMinimalAtLatticeLimitHyp L_sc F_sc ℓ_conf →
      Nonempty (GroundedYangMills4D G_sc L_sc) ∧
      Nonempty (ClayCompleteYangMills4D G_sc L_sc) ∧
      (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G_sc d_F,
        Nonempty (ClayCompleteFaithfulYangMills4D G_sc F_faith))) := by
  have hunb := (unboundedCold_of_compact_ceiling_middleSlab_cutCov L_sc hM2).2 hsusc_cut
  refine ⟨hunb, ?_, ?_⟩
  · intro hfaith ℓ_conf hℓ M₀ _ h2A
    exact groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L_sc hfaith hℓ hunb h2A
  · intro F_sc hplaq hcR ℓ_conf hℓ M₀ _ β_sc₀ hβ₀ δβ_sc hδ_lo hδ_z hcold h2A hall
    have hw := clayComplete4D_of_simplyConnected_allChanReflMinimal
      L_sc F_sc hplaq hcR hℓ hβ₀ hδ_lo hδ_z hcold h2A hall
    obtain ⟨Q, _⟩ := hw.2.2
    exact ⟨hw.1, ⟨Q⟩, hw.2.1⟩

/-- **`SBUC3c` (`all20_middleSlab_unwrapping_and_layer3A_partition`).**
    Unconditional all-20-families middle-half-slab unwrapping + `9 + 1 + 10 = 20` Layer-3A
    partition (`0` open hypotheses). -/
theorem all20_middleSlab_unwrapping_and_layer3A_partition
    (tag : CompactSimpleGaugeFamily) :
    (∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = tag.toCentralQuotientDatum ∧
      ∀ (β : ℝ) {m : ℕ} (hm : 0 < m),
        ymCov4D G_F L_F.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
            (midpointPlaqSum G_F L_F.carrier.wilsonPlaq m hm)
            (swapInner L_F.carrier.wilsonPlaq β (spaceSides m) m) =
          ymCov4D G_F L_F.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
            (middleHalfSlabAvgPlaq G_F L_F.carrier.wilsonPlaq m hm)
            (swapInner L_F.carrier.wilsonPlaq β (spaceSides m) m)) ∧
    ((isCyclicSCTag20 tag.tag = true ∧ tag.pi1Order = 1) ∨
      (∃ (k : ℕ) (hk : 2 ≤ k), tag = .spinDeven k hk ∧
        killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
        (MonoidHom.id (Spin4kGroup k)).ker = ⊥) ∨
      (2 ≤ tag.pi1Order)) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hrest⟩ :=
    every_compactSimpleGaugeFamily_realized tag
  let _ := i1; let _ := i2; have _ := i3; have _ := i4
  have _ := i5; have _ := i6; let _ := i7; have _ := i8
  refine ⟨⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hrest.1, fun β {m} hm ↦
    (ymCov4D_midpoint_eq_bulkInteriorAvgPlaq
      L_F.carrier.continuous_wilsonPlaq β hm).2.2.1.2⟩, ?_⟩
  have hpart := card_all20_three_way_layer3A_partition.2.2.2.2.2 tag
  rcases hpart.2.2.2.2 with hcyc | ⟨k, hk, htag⟩ | hpi1
  · exact Or.inl ⟨hcyc, hpart.1 hcyc⟩
  · have hsp := spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero k hk
    exact Or.inr (Or.inl ⟨k, hk, htag, hsp.2.1, hsp.2.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr hpi1)

/-!
## Section 4 (`SBUC4`): `Rule 15.6` Concrete `SU(2)` & `#P1 SU(3)` Checks at `β = 0` (`0` Open
Hypotheses) & Sharp Foils
-/

/-- **`SBUC4a` (`su2_and_su3_beta_zero_bulkUnwrapping_and_cutVar_checks`, Rule 15.6).**
    Concrete unconditional checks on `SU2Group` and `#P1 SUNGroup 3` (`SU3Group`) at `β = 0`
    (`0` open hypotheses):
    1. On `SU2Group`, `swapInner ... 0 = 1`, `ymVar4D(swapInner ... 0) = 0`,
       `ymCov4D(bulkInteriorAvgPlaq, swapInner) = 0`,
       `ymCov4D(middleHalfSlabAvgPlaq, swapInner) = 0`, and `defectSlope ... 0 (m + 1) = 0`;
    2. On `SUNGroup 3` (`SU3Group`), `swapInner ... 0 = 1`, `ymVar4D(swapInner ... 0) = 0`,
       `ymCov4D(bulkInteriorAvgPlaq, swapInner) = 0`,
       `ymCov4D(middleHalfSlabAvgPlaq, swapInner) = 0`, `defectSlope ... 0 (m + 1) = 0`, and
       all-coupling `4 × 4` strict `.curvQuad` Gram dominance holds (`ICAC`). -/
theorem su2_and_su3_beta_zero_bulkUnwrapping_and_cutVar_checks :
    (∀ {m : ℕ} [NeZero (m + 1)] (hm : 0 < m),
      ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      ymCov4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (bulkInteriorAvgPlaq SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      ymCov4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      defectSlope (G := SU2Group)
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 (m + 1) = 0) ∧
    (∀ {m : ℕ} [NeZero (m + 1)] (hm : 0 < m),
      ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      ymCov4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (bulkInteriorAvgPlaq SU3Group
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      ymCov4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq SU3Group
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m) = 0 ∧
      defectSlope (G := SU3Group)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 (m + 1) = 0) ∧
    (∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (β : ℝ) (i : Fin 4),
      ∑ j ∈ Finset.univ.erase i,
        |ymExpect4D (SUNGroup 3) (sunGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 M)
          (fun U ↦ sunPrimaryFourObs 3 (by decide) M β i U *
            sunPrimaryFourObs 3 (by decide) M β j U)| <
        ymExpect4D (SUNGroup 3) (sunGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 M)
          (fun U ↦ (sunPrimaryFourObs 3 (by decide) M β i U) ^ 2)) := by
  have hgen : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {s : G → ℝ} (hs : Continuous s) {m : ℕ} [NeZero (m + 1)] (hm : 0 < m),
      ymVar4D G s 0 (cons4 (m + 1) (spaceSides m))
          (swapInner s 0 (spaceSides m) m) = 0 ∧
      ymCov4D G s 0 (cons4 (m + 1) (spaceSides m))
          (bulkInteriorAvgPlaq G s m hm) (swapInner s 0 (spaceSides m) m) = 0 ∧
      ymCov4D G s 0 (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq G s m hm) (swapInner s 0 (spaceSides m) m) = 0 ∧
      defectSlope (G := G) s 0 (m + 1) = 0 := by
    intro G _ _ _ _ _ _ _ _ s hs m _ hm
    have hsw1 : swapInner (G := G) s 0 (spaceSides m) m = fun _ ↦ 1 :=
      funext (swapInner_beta_zero_eq_one G hs (spaceSides m) m)
    have hvar0 : ymVar4D G s 0 (cons4 (m + 1) (spaceSides m))
        (swapInner s 0 (spaceSides m) m) = 0 := by
      unfold ymVar4D ymCov4D
      rw [hsw1]
      simp [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs 0
        (cons4 (m + 1) (spaceSides m)) 1]
    have hc_mid := ymCov4D_midpoint_swapInner_beta_zero G hs hm
    have huw := ymCov4D_midpoint_eq_bulkInteriorAvgPlaq hs 0 hm
    have hc_bulk : ymCov4D G s 0 (cons4 (m + 1) (spaceSides m))
        (bulkInteriorAvgPlaq G s m hm) (swapInner s 0 (spaceSides m) m) = 0 :=
      huw.2.2.1.1.symm.trans hc_mid
    have hc_slab : ymCov4D G s 0 (cons4 (m + 1) (spaceSides m))
        (middleHalfSlabAvgPlaq G s m hm) (swapInner s 0 (spaceSides m) m) = 0 :=
      huw.2.2.1.2.symm.trans hc_mid
    have hds0 : defectSlope (G := G) s 0 (m + 1) = 0 := by
      rw [(huw.2.2.2 (le_refl 0)).1, hc_bulk, mul_zero]
    exact ⟨hvar0, hc_bulk, hc_slab, hds0⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m _ hm
    have hs2 : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    exact hgen SU2Group hs2 hm
  · intro m _ hm
    have hs3 : Continuous su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU3Group su3FundRep
    exact hgen SU3Group hs3 hm
  · intro M _ hM β i
    exact (sun_allCoupling_fourSector_strict_gram_dominance 3 (by decide) M hM β).2.2.2.2.2 i

/-- **`SBUC4b` (`sbuc_su2_mixedAction_logConcavity_vs_bhanotCreutz_and_so3_spin8_foils`,
    Rule 15.6).**
    Compiled contrast controls (`SU(2)` class-angle log-concavity vs Bhanot–Creutz convexity,
    6-plane Brillouin-zone dipole cancellation, and `SO(3)` / `Spin(8)` Layer-3A checks). -/
theorem sbuc_su2_mixedAction_logConcavity_vs_bhanotCreutz_and_so3_spin8_foils :
    ((∀ {β_A u : ℝ}, u ∈ Set.Ioo (-1 : ℝ) 1 → β_A ≤ 0 →
        su2MixedPlaqLogCurv β_A u ≤ -1) ∧
      su2MixedPlaqLogCurv (1 / 4) 0 = 1 ∧
      0 < su2MixedPlaqLogCurv (1 / 4) 0) ∧
    ((∀ pSq : Fin 4 → ℝ,
        (∑ α : Fin 4, pSq α) ≠ 0 → freeSixPlanePlaqSymbol pSq = 3) ∧
      freeElectricPlaqSymbol ![1, 0, 0, 0] = 3 ∧
      freeElectricPlaqSymbol ![0, 1, 0, 0] = 1) ∧
    (¬ SimplyConnectedSpace (SONGroup 3) ∧
      killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup = 4 ∧
      hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
        sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
      (MonoidHom.id (Spin4kGroup 2)).ker = ⊥) := by
  have hasgk_c := unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}
  have hasgk_f := freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split
  have hdich := su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
  have hsp8 := spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero 2 le_rfl
  refine ⟨⟨fun {β_A u} hu hβA ↦ (hasgk_c.2.1 0 β_A hu).2.2 hβA,
      by unfold su2MixedPlaqLogCurv; norm_num,
      hasgk_c.2.2 (by norm_num : (1 / 8 : ℝ) < 1 / 4)⟩,
    ⟨hasgk_f.2.1, (hasgk_f.2.2.1 one_ne_zero).1, (hasgk_f.2.2.1 one_ne_zero).2.2.1⟩,
    ⟨hdich.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2.2.1, hsp8.2.1, hsp8.2.2.2.2.2.1⟩⟩

end

end Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D
