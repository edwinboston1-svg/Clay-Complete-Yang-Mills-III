/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MassGapChainContinuumInterfaces4D

/-!
# Forged Control 4: Non-Vanishing `η_vol → 1` Refused in `interfaceIState_of_thermo_limit`
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4DForged4

open Filter Topology
open Aperanton Aperanton.MassGapChainContinuumInterfaces4D

noncomputable section

theorem forged_thermo_err_nonzero_refused
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ)
    (𝔇 : EuclideanDatum)
    (evThermo : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ)
    (evVol : ℕ → ℕ → 𝔇.Obs →ₗ[ℝ] ℝ)
    (Ksup : 𝔇.Obs → ℕ → ℝ)
    (η_vol : 𝔇.Obs → ℕ → ℕ → ℝ)
    (hthermo : ∀ (m : ℕ) (a : 𝔇.Obs),
      Tendsto (fun K : ℕ ↦ evVol m K a) atTop (𝓝 (evThermo m a)))
    (hη_bad : ∀ x ∈ 𝔇.Pos, ∀ m : ℕ, Tendsto (η_vol x m) atTop (𝓝 (1 : ℝ)))
    (hvol_cluster : ∀ x ∈ 𝔇.Pos, ∀ m R : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
      ∀ᶠ K : ℕ in atTop,
        |evVol m K (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
            (evVol m K x) ^ 2| ≤
          Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) +
            η_vol x m K) :
    InterfaceIState A a_UV β M 𝔇 evThermo Ksup :=
  interfaceIState_of_thermo_limit A a_UV β M 𝔇 evThermo evVol Ksup η_vol
    hthermo hη_bad hvol_cluster

end

end Aperanton.MassGapChainContinuumInterfaces4DForged4
