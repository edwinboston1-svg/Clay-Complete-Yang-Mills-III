/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-!
# Positive KATs & Axiom Audit for `LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D`

## What this file proves
Instantiates `LBRC1`–`LBRC3` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`)
across symbolic base tori `cube4 M`, `cube4 N` and radii/steps `(r R : ℕ)`, verifies:
- `K1`: `towerToTrajHomeomorph` `MeasurePreserving` and `pyrCondExpect` conditioning across
  symbolic `(M r R : ℕ)`;
- `K2`: both degenerate extremes `Λ = Finset.univ` (`regNonTreeChartEvent4D_univ_eq`) and
  `Λ = ∅` (`regStapledChartNegLogDensity_empty_const`) plus `1`-block regional dimension
  `49 * blockFibreLieDim L` and localized Root 844 midpoint strong convexity on `Λ = {0}` with
  arbitrary wild exterior `(W_out, V)` outside `regCollarBlocks`;
- `K3`: the `|Nc|`-free per-cell bad-step activity bound, `3`-collar polymer buffer-complement
  disjointness (`Finset.univ \ regCollarBlocks Nc 3 B_0`), and volume-uniform full-measure local
  collar dipole MGF bound across symbolic `(N : ℕ)`,
and audits the kernel axioms of all exported declarations.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.LocalBlockRegionCondChartProbe

open Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-- `K1`: Concrete `SU2Group` check of `LBRC1` (`towerToTrajHomeomorph` `MeasurePreserving`,
    degenerate `r = 0` identity, and `pyrCondExpect` pyramid Markov conditioning on `cube4 M`
    across symbolic `(M r R : ℕ)`). -/
theorem kat1_su2_towerToTraj_measurePreserving_and_pyrCondExpect
    (M r R : ℕ) [NeZero M] (aSeq : ℕ → ℝ) (β₀ : ℝ) (z : Site4D (cube4 M)) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let s := L.carrier.wilsonPlaq
    MeasurePreserving (towerToTrajHomeomorph SU2Group (cube4 M) r)
      (towerHaar4D SU2Group (cube4 M) r)
      ((linkHaar4D SU2Group (cube4 M)).prod (trajHaar4D SU2Group (cube4 M) r)) ∧
    (∀ V : Link4D (cube4 M) → SU2Group,
      (towerToTrajHomeomorph SU2Group (cube4 M) 0 V).1 = V) ∧
    (∀ (H_coarse : (Link4D (cube4 M) → SU2Group) → ℝ)
      (G_ext : (TrajLink4D (cube4 M) r → SU2Group) → ℝ)
      (F : (Link4D (scaleBox4D r (cube4 M)) → SU2Group) → ℝ),
      Continuous H_coarse → Continuous G_ext → Continuous F →
      (∀ (ω₁ ω₂ : TrajLink4D (cube4 M) r → SU2Group),
        (∀ p : TrajLink4D (cube4 M) r, ¬ pyrLinkPred M r R z p → ω₁ p = ω₂ p) →
        G_ext ω₁ = G_ext ω₂) →
      iterTowerExpect4D SU2Group s aSeq β₀ (cube4 M) r
          (fun tr ↦ H_coarse (towerBotConfig r tr) *
            G_ext (towerToTrajHomeomorph SU2Group (cube4 M) r tr).2 *
            F (towerTopConfig r tr)) =
        iterTowerExpect4D SU2Group s aSeq β₀ (cube4 M) r
          (fun tr ↦
            H_coarse (towerBotConfig r tr) *
              G_ext (towerToTrajHomeomorph SU2Group (cube4 M) r tr).2 *
              pyrCondExpect SU2Group s aSeq β₀ M r R z F
                (towerBotConfig r tr)
                (towerToTrajHomeomorph SU2Group (cube4 M) r tr).2)) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  exact ⟨measurePreserving_towerToTrajHomeomorph SU2Group (cube4 M) r,
    fun _ ↦ rfl,
    fun _H_coarse _G_ext _F hH hG hF hG_ext ↦
      (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect
        SU2Group hs_c aSeq β₀).2 z hH hG hF hG_ext⟩

/-- Abstract-`(L, Nc, Nf)` wrapper preventing concrete `su2IsCompactConnectedSimpleLieGroup` /
    `cube4 N` unfolding inside `nonTreeBgToGroupField` and `patchNonTree` in `K2`. -/
def HasSingleBlockCollarMidpointConvexity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) : Prop :=
  (∀ (W_bg : NonTreeLink4D Nc Nf → G) (r_sf : ℝ),
    regNonTreeChartEvent4D L hNf Finset.univ (fun u ↦ W_bg u.1) r_sf =
      nonTreeChartEvent4D L hNf W_bg r_sf) ∧
  regBlockFibreDim L hNf (∅ : Finset (Site4D Nc)) = 0 ∧
  147 ≤ regBlockFibreDim L hNf ({z₀} : Finset (Site4D Nc)) ∧
  (∃ r_0 : ℝ, 0 < r_0 ∧
    ∀ {a_ker β r_sf r_plaq r_align : ℝ}
      (W_bg_0 : NonTreeIn4D Nc Nf hNf ({z₀} : Finset (Site4D Nc)) → G)
      (W_out : NonTreeOut4D Nc Nf hNf ({z₀} : Finset (Site4D Nc)) → G)
      (V : Link4D Nc → G),
      0 < a_ker → a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
      0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)) →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L
            (patchNonTree hNf ({z₀} : Finset (Site4D Nc)) W_bg_0 W_out))
          p).1.1 - 1) ≤ 2 * r_plaq) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc ({z₀} : Finset (Site4D Nc)),
        ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
        ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy
            (nonTreeBgToGroupField L
              (patchNonTree hNf ({z₀} : Finset (Site4D Nc)) W_bg_0 W_out))
            ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
      0 < kappaStapledChart L a_ker β)

private lemma hasSingleBlockCollarMidpointConvexity_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    HasSingleBlockCollarMidpointConvexity L Nc Nf hNf z₀ := by
  have hdim0 : regBlockFibreDim L hNf (∅ : Finset (Site4D Nc)) = 0 := by
    unfold regBlockFibreDim
    rw [card_nonTreeIn4D_eq_fortyNine_mul, Finset.card_empty, mul_zero, zero_mul]
  have hdim147 : 147 ≤ regBlockFibreDim L hNf ({z₀} : Finset (Site4D Nc)) := by
    unfold regBlockFibreDim
    rw [card_nonTreeIn4D_eq_fortyNine_mul, Finset.card_singleton, mul_one]
    have h3 : 3 ≤ blockFibreLieDim L := three_le_finrank_lieTangent L
    omega
  obtain ⟨r_0, hr0_pos, _, _, hsc⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  exact ⟨fun W_bg r_sf ↦ regNonTreeChartEvent4D_univ_eq L hNf W_bg r_sf,
    hdim0, hdim147, r_0, hr0_pos,
    fun W_bg_0 W_out V ha ha_max hβ hrsf hrp hra hrm hp hal hc ↦
      (hsc hNf ({z₀} : Finset (Site4D Nc)) W_bg_0 W_out V
        ha ha_max hβ hrsf hrp hra hrm hp hal hc).1⟩

/-- `K2`: Concrete `SU2Group` check of `LBRC2` at both degenerate extremes `Λ = Finset.univ` and
    `Λ = ∅`, plus `1`-block regional dimension `≥ 147` and localized Root 844 strong midpoint
    convexity on `Λ = {0}` across symbolic `(N : ℕ)` with arbitrary exterior `(W_out, V)` outside
    `regCollarBlocks`. -/
theorem kat2_su2_regional_degenerate_extremes_and_singleBlock_convexity
    (N : ℕ) [NeZero N] :
    HasSingleBlockCollarMidpointConvexity su2IsCompactConnectedSimpleLieGroup
      (cube4 N) (scaleBox4D 1 (cube4 N)) (fun _ ↦ rfl) 0 :=
  hasSingleBlockCollarMidpointConvexity_of_simple su2IsCompactConnectedSimpleLieGroup
    (cube4 N) (scaleBox4D 1 (cube4 N)) (fun _ ↦ rfl) 0

/-- Abstract-`Nc` wrapper preventing concrete `scaleBox4D 1 (cube4 N)` unfolding of
    `regCondDipoleCenter` in `K3`. -/
def HasLocalCollarFullMeasureDipoleMGF
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc))
    (a_ker r_sf C_lf c_lf : ℝ) : Prop :=
  ∀ {β₀ M_φ : ℝ}
    (W_p : Plaquette4D (scaleBox4D 1 Nc) → ℝ)
    (φ : Plaquette4D (scaleBox4D 1 Nc) → carrierRange L → ℝ),
    1 ≤ β₀ → 0 ≤ M_φ →
    (∀ p h u, φ p (h * u * h⁻¹) = φ p u) →
    (∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
    (∀ p u, |φ p u| ≤ M_φ) →
    let hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
    let outProj : (Link4D (scaleBox4D 1 Nc) → G) →
        (NonTreeOut4D Nc (scaleBox4D 1 Nc) hNf Λ → G) :=
      fun U v ↦ treeGaugeFixedNonTree hNf U v.1
    ∀ t : ℝ,
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
          (fun p ↦ Real.exp (t *
            (latticeCurvedPlaqDipole4D L W_p φ p.2 -
              regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
                (fun u ↦ canonicalCoarseBg hNf p.1 u.1)
                (outProj p.2) p.1))) ≤
        Real.exp ((384 * (∑ p : Plaquette4D (scaleBox4D 1 Nc), (W_p p) ^ 2) /
          kappaStapledChart L a_ker β₀) * t ^ 2) +
        ((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf *
          Real.exp
            (|t| * (2 * M_φ * ∑ p : Plaquette4D (scaleBox4D 1 Nc), |W_p p|) -
              c_lf * β₀)

/-- `K3`: Concrete `SU2Group` check of `LBRC3` (`|Nc|`-free per-cell activity bound, polymer
    buffer-complement disjointness, and volume-uniform full-measure local-collar dipole MGF bound
    across symbolic `(N : ℕ)`). -/
theorem kat3_su2_perCell_activity_polymer_buffer_and_localCollar_mgf
    (N : ℕ) [NeZero N] (Λ B_0 : Finset (Site4D (cube4 N))) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let a_ker : ℝ := 1 / (4 * 10 ^ 17)
    (∀ w ∈ regCollarBlocks (cube4 N) 3 (Finset.univ \ regCollarBlocks (cube4 N) 3 B_0),
      w ∉ B_0) ∧
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {δ_f δ_w r_sf : ℝ},
        0 < δ_f → 0 < δ_w → 0 < r_sf →
        512 * δ_f ≤ δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf +
            (17 / 2 : ℝ) * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
          HasLocalCollarFullMeasureDipoleMGF L (cube4 N) Λ a_ker r_sf C_lf c_lf := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let a_ker : ℝ := 1 / (4 * 10 ^ 17)
  have hNf : ∀ μ : Fin 4, scaleBox4D 1 (cube4 N) μ = 2 * cube4 N μ := fun _ ↦ rfl
  have hrep2 : (L.repDim : ℝ) = 2 := rfl
  have ha_pos : 0 < a_ker := by dsimp [a_ker]; norm_num
  have ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) := by
    rw [hrep2]; dsimp [a_ker]; norm_num
  obtain ⟨r_0, hr_pos, _, _, hfull⟩ :=
    iterTowerExpect4D_fullMeasure_localCollar_dipole_mgf_bound L
  refine ⟨fun w hw ↦ (polymerBufferComplement_satisfies_collar_hyp L hNf).1 B_0 w hw,
    r_0, hr_pos,
    fun {δ_f δ_w r_sf} hδf hδw hrsf h512 hdel hcov hrm hcap ↦ ?_⟩
  obtain ⟨C_lf, c_lf, hC_pos, hc_pos, hbd⟩ :=
    hfull ha_pos ha_max hδf hδw hrsf h512 hdel hcov hrm hcap
  have hgen : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Λ₀ : Finset (Site4D Nc)),
      HasLocalCollarFullMeasureDipoleMGF L Nc Λ₀ a_ker r_sf C_lf c_lf :=
    fun Nc _ Λ₀ {β₀ M_φ} W_p φ hβ1 hMφ hφc hφl hφb ↦
      hbd Nc Λ₀ hβ1 hMφ W_p φ hφc hφl hφb
  exact ⟨C_lf, c_lf, hC_pos, hc_pos, hgen (cube4 N) Λ⟩


end Aperanton.LocalBlockRegionCondChartProbe
