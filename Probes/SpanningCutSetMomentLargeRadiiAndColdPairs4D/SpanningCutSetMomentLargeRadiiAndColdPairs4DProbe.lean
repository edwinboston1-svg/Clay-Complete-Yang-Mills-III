/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D`

- `K1`: `H1` with `C_ann₀ = 1` and `M_mgf = exp (2 * R ^ 4 / c_R)`: the bound holds at the radius
  `R` with no hypothesis at all.
- `K2`: known answer for `H2`: its conclusion is accepted in the slot of the `hmgf` conjunct of
  `CoverSpanningCutSetLayer2AHyp` (the bundle is rebuilt with that slot filled by `H2`).
- `K3`: known answer for `H4`: with `η = 1 / (16 * ℓ_conf)` the cold-pair form and a schedule
  that is eventually cold fill the same slot (`δ_uv ≤ 1` is the bundle's own conjunct).
- `K4`: `H5` at the empty set: the chart identity holds there, and the single-shell bound
  follows from the tail bound alone.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DProbe

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

noncomputable section

/-- `K1`: at `M_mgf = exp (2 * R ^ 4 / c_R)` the bound at the radius `R` is free. -/
theorem probe_k1_h1_free_at_its_own_constant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ β : ℝ) (N : ℕ) [NeZero N] (R : ℕ) :
    ymExpect4D G F.wilsonPlaq β (cube4 N)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ N R)
        (fun U ↦ Real.exp (((F.c_R * 1)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β N R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ Real.exp (2 * (R : ℝ) ^ 4 / F.c_R) := by
  refine spanningCutSet_mgf_small_radii F ε₀ one_pos (Real.exp_pos _) β N R ?_
  rw [Real.log_exp]
  have hc := F.hc_R_pos.ne'
  have h : F.c_R * 1 * (2 * (R : ℝ) ^ 4 / F.c_R) = 2 * (R : ℝ) ^ 4 := by
    field_simp
  exact h.ge

/-- `K2`: `H2` fills the `hmgf` slot of the Layer-2A bundle. -/
theorem probe_k2_h2_fills_the_bundle_slot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : CoverSpanningCutSetLayer2AHyp L F ℓ_conf M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L F ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    hmgf, hmid, hcoarse, hUrs⟩ := h
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    spanningCutSet_hmgf_of_large_radii F (C_ann₀ := C_ann₀) (M_mgf := M_mgf) (ε₀ := ε₀)
      (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) (by linarith) (by linarith) K β_sc
      (hmgf.mono fun _ hm R hR1 _ hRa ↦ hm R hR1 hRa), hmid, hcoarse, hUrs⟩

/-- `K3`: `H4` fills the same slot from the cold-pair form and a schedule eventually cold. -/
theorem probe_k3_h4_fills_the_bundle_slot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : CoverSpanningCutSetLayer2AHyp L F ℓ_conf M₁ K β_sc)
    (hpairs : ∀ C_ann₀ M_mgf ε₀ : ℝ,
      ColdPairSpanningCutSetMGFHyp F (1 / (16 * ℓ_conf)) C_ann₀ M_mgf ε₀)
    (hcold : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) :
    CoverSpanningCutSetLayer2AHyp L F ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    _, hmid, hcoarse, hUrs⟩ := h
  have hη : δ_uv ≤ 16 * (1 / (16 * ℓ_conf)) * ℓ_conf := by
    have hne := hℓ.ne'
    have h1 : 16 * (1 / (16 * ℓ_conf)) * ℓ_conf = 1 := by
      field_simp
    linarith
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    spanningCutSet_hmgf_of_coldPairs F (η := 1 / (16 * ℓ_conf)) (C_ann₀ := C_ann₀)
      (M_mgf := M_mgf) (ε₀ := ε₀) (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hℓ hη
      (hpairs C_ann₀ M_mgf ε₀) K β_sc hcold, hmid, hcoarse, hUrs⟩

/-- `K4`: at the empty set the chart identity holds and the single-shell bound follows from the
    tail bound. -/
theorem probe_k4_h5_empty_set
    (D : ℕ) {r_sf κ L_lip : ℝ} (hr_sf : 0 < r_sf) (hκ : 0 < κ)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
    {F : (Link4D (cube4 M) → SUNGroup N) → ℝ} (hF_cont : Continuous F)
    {B_F ε_lf : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
    (hμK_bd : |cubeBoltzmannExpect D (-r_sf) r_sf W f| ≤ B_F)
    (hlf : wilsonProb4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
      (∅ : Set (Link4D (cube4 M) → SUNGroup N))ᶜ ≤ ε_lf)
    (hmean : ymExpect4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
      ((∅ : Set (Link4D (cube4 M) → SUNGroup N)).indicator
        (fun U ↦ F U - cubeBoltzmannExpect D (-r_sf) r_sf W f)) = 0) (t : ℝ) :
    ymExpect4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (t * (F U -
          ymExpect4D (SUNGroup N)
            (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M) F))) ≤
      Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) +
        ε_lf * Real.exp (2 * B_F * |t|) :=
  sun_single_shell_mgf_of_cubeChartIdentity D hr_sf hκ hW_cont hf_cont hW_sc hf_lip N hN M β ∅
    MeasurableSet.empty hF_cont hBF_nn hF_bd hμK_bd hlf hmean
    (cubeChartMGFIdentityHyp_empty N hN M β D r_sf W f F) t

end

end Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DProbe
