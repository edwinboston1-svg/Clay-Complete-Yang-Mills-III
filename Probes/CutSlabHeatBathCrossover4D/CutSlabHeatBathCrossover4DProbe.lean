/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D

/-! # Positive Probe for `Aperanton.CutSlabHeatBathCrossover4D` (`K1`–`K6`) -/

set_option autoImplicit false

namespace Aperanton.CutSlabHeatBathCrossover4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientDatumLabelGuard4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.TorusH2ExactClassification4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.UnboundedCold
open Aperanton.CutSlabHeatBathCrossover4D

/-- `K1`: Bulk coexistence `log 2` and `L^4` slope (`CSH1a`) + single-coupling cut/mid-slab
    zero-defect identities and covariance bounds (`CSH1b`–`CSH1c`). -/
theorem probe_K1
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Δe : ℝ} (hΔe : 0 < Δe) (β_bulk : ℝ)
    {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β C_cov : ℝ} (hβ : 0 ≤ β) (hC_nn : 0 ≤ C_cov)
    (τ : ℝ) {p₀ : Plaquette4D (boxHalf4D L)} (hp₀ : p₀ ∈ cutPlaquettes4D (boxHalf4D L) L)
    (hcov_half : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ' u')
          (fun U ↦ s (plaquetteHolonomy4D U p))
          (fun U ↦ s (plaquetteHolonomy4D U q))| ≤ C_cov)
    (hcov_full : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ' u')
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))
          (fun V ↦ s (plaquetteHolonomy4D V q))| ≤ C_cov) :
    (bulkCoexistenceDefect Δe β_bulk β_bulk L = Real.log 2 ∧
      (1 / 80 : ℝ) < Real.log 2) ∧
    (2 * Real.log (∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 U
          ∂(linkHaar4D G (boxHalf4D L))) -
        Real.log (∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0 V
          ∂(linkHaar4D G (boxFull4D L))) = 0) ∧
    (Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ 0)
        (fun U ↦ s (plaquetteHolonomy4D U p₀)) =
      Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ 0)
        (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p₀.1, p₀.2)))) ∧
    swapDefect4D G s β L ≤ 3456 * β ^ 2 * (L : ℝ) ^ 6 * C_cov := by
  have hbulk := bulkCoexistenceDefect_bar_and_quartic_slope hΔe β_bulk (by omega : 1 ≤ L)
  exact ⟨hbulk.1,
    cutOpened_swapDefect_eq_zero G L hs hb β,
    cutMidSlab_zero_expect_eq hL hs hb β τ hp₀,
    swapDefect4D_le_of_cutMidSlab_cov hL hs hb hβ hC_nn hcov_half hcov_full⟩

/-- `K2`: `CSH2` `β`-free lazy heat-bath Lieb–Robinson decay and `swapDefect4D ≤ 1/80`. -/
theorem probe_K2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 6 ≤ L)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hlen : 16000 * Real.log (Real.exp 1 + b * β * (L : ℝ) ^ 3) ≤ (L : ℝ))
    (hgap_scale : 30000 * Real.log (Real.exp 1 + b * β * (L : ℝ) ^ 3) / (L : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f) :
    swapDefect4D G s β L ≤ 1 / 80 :=
  swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap hL hs hs_conj hb hβ hγ0 hlen hgap_scale
    hpoinc_half hpoinc_full

/-- `K3`: `CSH3` `(1 - α) * gibbsVar ≤ heatBathDirichlet` and Dobrushin supplier. -/
theorem probe_K3
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β τ u γ₀ : ℝ} (hβ : 0 ≤ β)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1) (hwin : 18 * b * β ≤ 1 - γ₀)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) h ≤
      heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) h :=
  wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
    hN2 L hs hb hβ hτ hu hγ₀_0 hγ₀_1 hwin hh

/-- `K4`: `CSH4a` linear Maxwell `O(1/L^2)` + `Circle` cylinder-sheet `Δ_e = 0` vs simple Lie
    `φ = 1`. -/
theorem probe_K4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (φ : G →* Circle) (hcont : Continuous φ)
    (L : ℕ) [NeZero L] :
    transverseFourierMode L (transverseTestPotential L) = 1 ∧
    (∑ e : Link4D (boxFull4D L), (linearMaxwellLinkCoeff L e) ^ 2 ≤
      16 * Real.pi ^ 2 / (L : ℝ) ^ 2) ∧
    (∀ U : Link4D (boxFull4D L) → Circle,
      circleCylinderSheet U 0 0 0 L =
        polyakovLoop0 U 0 0 0 * (polyakovLoop0 U (L : ZMod (boxFull4D L 1)) 0 0)⁻¹) ∧
    (0 < killingRatio L_grp ∧ φ = 1) := by
  have hmax := linearMaxwell_fourierMode_dirichlet_le_inv_sq L
  have hcir := circle_cylinderSheet_interior_osc_zero (N := boxFull4D L) 0 0 0 L
  refine ⟨hmax.2.1, hmax.2.2.2.2, ?_, simpleLie_continuous_circleHom_eq_one L_grp φ hcont⟩
  intro U
  simpa using hcir.2.1 U

/-- `K5`: `CSH4b` `so3Relabelled` & chiral `Spin(4k)` vs `[SimplyConnectedSpace G]` + `F`. -/
theorem probe_K5
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {k : ℕ} (hk : 2 ≤ k) (M : ℕ) [NeZero M] :
    so3Relabelled.quotientDatum.pi1Order = 1 ∧
    Nat.card (TorusH2 (boxFull4D M) (ZMod 2)) = 64 ∧
    Subsingleton (BoxH2 (boxFull4D M) (ZMod 2)) ∧
    (∀ g : G, F.wilsonPlaq g = (d : ℝ) ↔ g = 1) ∧
    ColdAt G (dobrushinCarrierClass G (continuous_charPlaq G F.rep) d) 13728 := by
  have h := so3_and_chiral_cocycle_vs_simplyConnected_faithful G L_grp F hk (boxFull4D M)
  exact ⟨h.1.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- `K6`: `CSH5` UV-exit Form-B and `UnboundedCold` bridge. -/
theorem probe_K6
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 6 ≤ M₀)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (β_exit γ_exit : ℕ → ℝ)
    (hβ_exit_nn : ∀ m : ℕ, 0 ≤ β_exit m)
    (hγ_exit_nn : ∀ m : ℕ, 0 ≤ γ_exit m)
    (hblock_le : ∀ m : ℕ,
      theoryDefect G
        (blockAlong G (continuous_charPlaq G F.rep) (as m)
          (wilsonTheory G (continuous_charPlaq G F.rep)
            (faithfulTwoLoopBetaSchedule F β_cross δβ m))) M₀ ≤
        swapDefect4D G F.wilsonPlaq (β_exit m) M₀)
    (hlen_exit : ∀ m : ℕ,
      16000 * Real.log (Real.exp 1 + (d : ℝ) * β_exit m * (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      30000 * Real.log (Real.exp 1 + (d : ℝ) * β_exit m * (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        γ_exit m)
    (hpoinc_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ_exit m * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f)
    (hpoinc_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ_exit m * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f) :
    (∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have h := faithfulFormB_of_uvExit_cutMidSlab_heatBath_gap G L_grp F hM₀ hβc hδ_lo hδ_zero
    as has_len β_exit γ_exit hβ_exit_nn hγ_exit_nn hblock_le hlen_exit hgap_exit
    hpoinc_half hpoinc_full
  exact ⟨h.2.2.1, h.2.2.2⟩

end Aperanton.CutSlabHeatBathCrossover4DProbe
