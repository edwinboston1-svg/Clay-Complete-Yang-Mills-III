import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
  PinnedCosetTwistCovarianceAndSectorSlope4DProbe2.lean (written 2026-12-02).

  A second positive text for `PinnedCosetTwistCovarianceAndSectorSlope4D`. The landing's probe
  holds instances of `PCTC1a`, `PCTC2c`, `PCTC3a`, `PCTC3b`, `PCTC4b`; it holds no instance of
  `PCTC3c`, `PCTC4a`, `PCTC4c`. This text holds the UNBENT copies of the four controls of the
  landing (the same statements and the same calls, with the hypothesis as the module's row asks
  it), and `PCTC4c` kept whole: the unbent copy of the control written with this text
  (`Forged5`, which bends the rate of the hypothesis `hneut` of the (UNB) bridge).

  Nothing here proves (UNB): `PCTC4c` takes `hneut`, `hvort_half`, `hvort_full` as given.
-/

set_option autoImplicit false

namespace Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DProbe2

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.ColdBoxSectorMeans4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D
open Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-- The unbent copy of `Forged1`: `PCTC2c` with the invariance of `F` under the pinned fields. -/
theorem unbent_forged1 (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → SU2Group) {F : (Link4D N → SU2Group) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → SU2Group),
      F (pinnedLinkAct SU2Group S m U) = F U) :
    ymCov4D SU2Group s β N (twRatio s β ζ) F =
      ymCov4D SU2Group s β N (pinnedCosetTwistRatio SU2Group C S s β ζ) F :=
  ymCov4D_twRatio_eq_pinnedCosetTwistRatio SU2Group C (N := N) S (s := s) hs β ζ
    (F := F) hF_cont hF_inv

/-- The unbent copy of `Forged2`: `PCTC3b` with the one-sided bound on the cutoff. -/
theorem unbent_forged2 (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : SU2Group, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → SU2Group) (hz : ∀ ν, z ν ∈ Subgroup.center SU2Group)
    {χ : (Link4D N → SU2Group) → ℝ} (hχ_cont : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo : ∀ U,
      χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U) :
    ymExpect4D SU2Group s β N
        (fun U ↦ |pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U - 1|) ≤
      2 * η + 2 * ymExpect4D SU2Group s β N (fun U ↦ 1 - χ U) :=
  ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le SU2Group C (N := N) (n := n) hN0 hn S
    (s := s) hs hs_conj hs_inv β z hz (χ := χ) hχ_cont hχ0 hχ1 (η := η) hη h_lo

/-- The unbent copy of `Forged3`: `PCTC3c` with the bound `|F U| ≤ B_F`. -/
theorem unbent_forged3 (C : Subgroup SU2Group) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : SU2Group, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → SU2Group) (hz : ∀ ν, z ν ∈ Subgroup.center SU2Group)
    {F : (Link4D N → SU2Group) → ℝ} (hF_cont : Continuous F)
    {B_F : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → SU2Group),
      F (pinnedLinkAct SU2Group S m U) = F U)
    {χ : (Link4D N → SU2Group) → ℝ} (hχ_cont : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo : ∀ U,
      χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio SU2Group C S s β (timeTwist 0 z) U) :
    |ymCov4D SU2Group s β N (twRatio s β (timeTwist 0 z)) F| ≤
      4 * B_F * (η + ymExpect4D SU2Group s β N (fun U ↦ 1 - χ U)) :=
  abs_ymCov4D_twRatio_le_of_oneSided_pinned SU2Group C (N := N) (n := n) hN0 hn S
    (s := s) hs hs_conj hs_inv β z hz (F := F) hF_cont (B_F := B_F) hBF_nn hF_bd hF_inv
    (χ := χ) hχ_cont hχ0 hχ1 (η := η) hη h_lo

/-- The unbent copy of `Forged4`: `PCTC4a` with the anchor `τ 0 = 1`. -/
theorem unbent_forged4 {A : Type} [AddCommGroup A] [Fintype A]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → SU2Group} (hτ0 : τ 0 = 1)
    {F : (Link4D N → SU2Group) → ℝ} (hF : Continuous F) :
    |sectorMean SU2Group s β N τ (0 : AddChar A ℂ) F - ymExpect4D SU2Group s β N F| ≤
      ∑ a : A, |ymCov4D SU2Group s β N (twRatio s β (timeTwist 0 (τ a))) F| :=
  @abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    A inferInstance inferInstance N inferInstance s hs β τ hτ0 F hF

/-- The unbent copy of `Forged5`: `PCTC4c` kept whole, with its three hypotheses as the module's
row asks them. -/
theorem unbent_forged5
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    (C : Subgroup G) [Fintype C]
    {A : Type} [AddCommGroup A] [Fintype A]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {C_neut C_vort : ℝ → ℝ} (hCn_cont : Continuous C_neut) (hCv_cont : Continuous C_vort)
    (hneut : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      sectorMean G L₀.carrier.wilsonPlaq β (boxHalf4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) -
        sectorMean G L₀.carrier.wilsonPlaq β (boxFull4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) ≤
        C_neut β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))
    (hvort_half : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxHalf4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxHalf4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))
    (hvort_full : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxFull4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxFull4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  @unboundedCold_of_neutralShift_and_oneSided_pinnedCoset G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    L₀ C inferInstance A inferInstance inferInstance τ hτ0 hτc M₀ hM₀
    C_neut C_vort hCn_cont hCv_cont hneut hvort_half hvort_full

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5

end Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DProbe2
