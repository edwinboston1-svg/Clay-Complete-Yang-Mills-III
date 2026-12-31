/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelGlaserBoostAndOPE4D`

Bends the Wick–reflection phase duality hypothesis
`hw_dual : ∀ α, star (w α) * (θ_sign α : ℂ) = w α` of `mcBoundaryDist_borchersPosDef` to unit norm
`hw_norm : ∀ α, ‖w α‖ = 1` alone (passing `hw_norm` in the `hw_dual` slot). For an odd-reflection
channel (`θ_sign α = -1`, such as `.pseudoscalar0mp`), `w α = 1` has `‖w α‖ = 1` yet
`star 1 * (-1) = -1 ≠ 1`, destroying sesquilinear Borchers positivity. Lean must refuse `hw_norm`
in the `hw_dual` slot with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGlaserBoostAndOPE4DForged2

open MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OSRealTime
open Aperanton.MellinGap (ConeDecay)
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

theorem forged2_borchersPosDef_without_wick_theta_duality
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hmc : MCOffDiagOSHyp S_mix θ_sign)
    (hPerm : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hReal : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0)
    (w : FullChannelIdx4D → ℂ)
    (hw_norm : ∀ α : FullChannelIdx4D, ‖w α‖ = 1)
    (C_chan : FullChannelIdx4D → ℝ) (hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α)
    (p_chan : FullChannelIdx4D → ℕ)
    (hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖)
    (V : (Fin 3 → ℝ) → OSHilbertC (mcOSData hmc) →L[ℂ] OSHilbertC (mcOSData hmc))
    (hV_comm : ∀ {t : ℝ}, 0 < t → ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)),
      osSemigroupC (mcOSData hmc) t (V y v) = V y (osSemigroupC (mcOSData hmc) t v))
    (hV_wick : ∀ (y : Fin 3 → ℝ) (Q : MCPChain FullChannelIdx4D),
      V y (mcWickVec hmc w Q) = mcWickVec hmc w (mcStransChain y Q))
    (hV_cont : ∀ v : OSHilbertC (mcOSData hmc), Continuous (fun y : Fin 3 → ℝ ↦ V y v))
    (hV_norm : ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)), ‖V y v‖ ≤ ‖v‖)
    (hcone : ConeDecay (osSemigroupC (mcOSData hmc)) V) :
    ∃ W_mix : (∀ n : ℕ, (Fin n → FullChannelIdx4D) → TemperedDistribution (SpacetimeN n) ℂ),
      MCBorchersPosDef W_mix :=
  ⟨_, @mcBoundaryDist_borchersPosDef S_mix θ_sign hmc hPerm hTimeRefl hReal
      w hw_norm hw_norm C_chan hC_ge1 p_chan hShell_growth V (fun {t} ht ↦ hV_comm ht)
      hV_wick hV_cont hV_norm hcone⟩

end Aperanton.MultiChannelGlaserBoostAndOPE4DForged2
