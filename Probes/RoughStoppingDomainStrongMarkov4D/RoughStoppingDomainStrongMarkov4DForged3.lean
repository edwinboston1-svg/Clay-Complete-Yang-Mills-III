import Aperanton.RoughStoppingDomainStrongMarkov4D

-- Forged control 3 of `Aperanton.RoughStoppingDomainStrongMarkov4D`, written 2026-11-30.

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D

namespace Aperanton.Probes.RoughStoppingDomainStrongMarkov4D

/-- **Forged3:** the `k`-th moment bound `M_mgf * k! * θ⁻¹ ^ k` on the good event claimed from an
    exponential moment of `ymExpect4D` at the HALVED rate `θ / 2` (the theorem asks the moment at
    the rate `θ` that appears in the bound). Must be rejected. -/
theorem forged3_moment_from_half_rate
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (hk : 1 ≤ k)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (z v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (z + v) (shiftConfig v U) = ψ z U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      ψ z U₁ = ψ z U₂)
    {B_raw θ M_mgf : ℝ} (hB_nn : 0 ≤ B_raw) (hψ_bdd : ∀ U, |ψ 0 U| ≤ B_raw) (hθ : 0 < θ)
    (hmgf_half : ymExpect4D G s β (cube4 M)
      (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
        (fun U ↦ Real.exp (θ / 2 * |stopCondCentred G s β δ₀ M 0 R ψ U|))) ≤ M_mgf) :
    ymExpect4D G s β (cube4 M)
        (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
          (fun U ↦ |stopCondCentred G s β δ₀ M 0 R ψ U| ^ k)) ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k ∧
      |ymExpect4D G s β (cube4 M)
          (fun U ↦ (⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, centred s β (cube4 M) ψ (x i) U)| ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k :=
  ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf hs β δ₀ hR hM hk x hsep ψ hψ_cont
    hψ_shift hψ_loc hB_nn hψ_bdd hθ hmgf_half

end Aperanton.Probes.RoughStoppingDomainStrongMarkov4D
