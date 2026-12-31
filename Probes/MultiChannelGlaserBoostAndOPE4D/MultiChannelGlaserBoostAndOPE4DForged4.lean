/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelGlaserBoostAndOPE4D`

Bends the non-vanishing quantum trace anomaly hypothesis `c_trace_anom ≠ 0` of
`buildConservedStressTensorClause4D_reehSchlieder` on `SU2Group` to `hc_bad : 0 ≤ c_trace_anom`
(allowing `c_trace_anom = 0`, which violates `ConservedContinuumStressTensorClause4D`). Lean must
refuse `hc_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGlaserBoostAndOPE4DForged4

open Filter Topology Finset
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

theorem forged4_reehSchlieder_stress_clause_with_vanishing_trace_anomaly
    (core : GroundedYangMills4DCore SU2Group su2IsCompactConnectedSimpleLieGroup)
    (jw1 : MultiChannelCurvatureFieldSystem4D SU2Group su2IsCompactConnectedSimpleLieGroup core)
    (cp10 : ForwardTubeHolomorphyClause4D SU2Group su2IsCompactConnectedSimpleLieGroup core jw1)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0)
    (hW_symm : ∀ (n : ℕ) (ξ : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (a b : Fin 4),
      jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp a b))) =
        jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp b a))))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (ν : Fin 4) (F : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        jw1.wightman_mixed (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
          (schwartzStarRevProd r (s + 1) F
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    (c_trace_anom : ℝ) (hc_bad : 0 ≤ c_trace_anom)
    (hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f)
    (hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0)
    (hLocal_noether :
      ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν : Fin 4),
        let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs
              (schwartzProdOfCpt s R₀ g hR₀ hg)⟩⟫_ℂ)
          atTop (𝓝 ⟪φ_g, P_borchers jw1 ν
            ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs
              (schwartzProdOfCpt s R₀ g hR₀ hg)⟩⟫_ℂ)) :
    Nonempty (ConservedContinuumStressTensorClause4D SU2Group
      su2IsCompactConnectedSimpleLieGroup core jw1) :=
  ⟨@buildConservedStressTensorClause4D_reehSchlieder SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2IsCompactConnectedSimpleLieGroup core jw1 cp10 hSchw1_zero hW_symm hW_div
    c_trace_anom hc_bad hQuantum_trace_anomaly hStress00_nonzero hLocal_noether⟩

end Aperanton.MultiChannelGlaserBoostAndOPE4DForged4
