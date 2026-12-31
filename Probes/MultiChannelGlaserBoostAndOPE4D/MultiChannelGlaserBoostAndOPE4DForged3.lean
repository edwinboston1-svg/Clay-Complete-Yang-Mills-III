/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelGlaserBoostAndOPE4D`

Bends the strict spacelike support condition `minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0` of
`mc_boundaryDist_locality` to weak causal/null inequality `minkowskiSq4 (x 0 - x 1) ≤ 0` (`hF_bad`).
On the light cone `minkowskiSq4 = 0`, Wightman commutators do not vanish. Lean must refuse `hF_bad`
with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGlaserBoostAndOPE4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

theorem forged3_locality_on_null_cone
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D (canonicalWickPhaseInr θ_sign) (αs i)) *
          S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (αs : Fin 2 → FullChannelIdx4D) (hi : (0 : Fin 2).1 + 1 < 2)
    (F_s : SchwartzMap (SpacetimeN 2) ℂ)
    (hF_bad : ∀ x : SpacetimeN 2, F_s x ≠ 0 → minkowskiSq4 (x 0 - x ⟨(0 : Fin 2).1 + 1, hi⟩) ≤ 0) :
    boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 2
        (αs ∘ Equiv.swap (0 : Fin 2) ⟨(0 : Fin 2).1 + 1, hi⟩)
        (schwartzPermN 2 (Equiv.swap (0 : Fin 2) ⟨(0 : Fin 2).1 + 1, hi⟩) F_s) =
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 2 αs F_s :=
  @mc_boundaryDist_locality S S_mix θ_sign sys tubeFn_mixed hHolo hPoly hBridge
    2 αs 0 hi F_s hF_bad

end Aperanton.MultiChannelGlaserBoostAndOPE4DForged3
