import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Probe 2 of `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D` (round R10; rows `K8`, `K9`)

- `K8`: the exponent of `linearOPERemainderExponent4D` is `K - 5`, by `rfl`.
- `K9`: `MCUV4c` (`lattice_shortDistance_ope_of_siteCorr_ope_kernel`) as it was stated before
  round R10 (the remainder with the exponent `K - 5`), proved from the theorem as it is now at
  `E_ope := linearOPERemainderExponent4D`. The statement is the text the library held before
  the round. So the round lost nothing.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D Cube4D torusD1 torusD2 torusD2_comp_torusD1)
open Aperanton.TorusH2ExactClassification4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4
  (ofPerm reflAxis toOrthogonal toOrthogonal_mulVec toMatrix smul_apply ofPerm_perm
   reflAxis_perm reflAxis_neg_apply card_signedPerm4)
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

namespace Aperanton.Probes.MultiChannelCurvedUVAndOPEDischarge4D.Probe2

noncomputable section

/-- `K8`: the linear member carries the exponent the route fixed until round R10. -/
theorem k8_linear_exponent (K : ℕ) : linearOPERemainderExponent4D.M K = (K : ℝ) - 5 := rfl

/-- `K9`: the statement of `MCUV4c` before round R10, from `MCUV4c` at the linear member. -/
theorem k9_mcuv4c_at_the_linear_exponent
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ_G : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_G (αs i) m) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) F_s.1) atTop (𝓝 0))
    (r_base : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → FullChannelIdx4D)
    (cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 ((K : ℝ) - 5)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((N_lat m_idx : ℝ) * a_lat m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                  (a_lat m_idx) (n + 2)
                  (fun i ↦ φ_sc ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx)
                  x : ℝ) : ℂ) -
              (cid_G a b z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                    (a_lat m_idx) n (fun j ↦ φ_sc (γs j) m_idx)
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K, wilsonC a b K k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                    (a_lat m_idx) (n + 1)
                    (fun i ↦ φ_sc ((Fin.cons (opeBasis a b K k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i) m_idx)
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K n γs x₀ δ_spec) * (euclidNorm4 z) ^ ((K : ℝ) - 5) +
                |ε_ope m_idx|)
    :
    let remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ :=
      fun a b K n γs x₀ δ_spec g ↦
        max 0 (C_ope a b K n γs x₀ δ_spec) *
          ∏ j : Fin n, ∫ y : Spacetime4, ‖g j y‖
    ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 ((K : ℝ) - 5)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            S_mix n γs F_spec +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K k_idx) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ ((K : ℝ) - 5) :=
  lattice_shortDistance_ope_of_siteCorr_ope_kernel (E_ope := linearOPERemainderExponent4D)
    F_sc L N_lat a_lat β_G β_sc hIR φ_G φ_sc S_mix hLat_mix hmixed_schwinger_diff r_base opeBasis
    cid_G wilsonC C_ope hsite_ope_sc

end

end Aperanton.Probes.MultiChannelCurvedUVAndOPEDischarge4D.Probe2
