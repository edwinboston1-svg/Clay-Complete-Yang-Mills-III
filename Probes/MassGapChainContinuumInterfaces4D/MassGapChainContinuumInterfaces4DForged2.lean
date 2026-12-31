/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MassGapChainContinuumInterfaces4D

/-!
# Forged Control 2: `swapDefect4D ≤ 1 / 40` Cold Bar Weakened on `SU2Group` Periodicity Obstruction
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MassGapChainContinuumInterfaces4D

noncomputable section

theorem forged_periodic_cold_bar_weakened
    (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (m : ℕ)
    (hA_nn : 0 ≤ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β m) (rungN M m))
    (hcold_bad : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β m) (rungN M m) ≤ 1 / 40)
    (x : 𝔇.Obs) (hx : x ∈ 𝔇.Pos)
    (P : ℕ) (hP : 0 < P)
    (hper : ∀ k : ℕ,
      evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * ((k * P : ℕ) : ℝ)) x) =
        evLat m (𝔇.refl x * x))
    (hvar : 0 < evLat m (𝔇.refl x * x) - (evLat m x) ^ 2) :
    ¬ InterfaceIState (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)
        a_UV β M 𝔇 evLat Ksup :=
  not_interfaceIState_of_periodic_posVar
    (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) a_UV β M hM 𝔇 evLat Ksup
    m hA_nn hcold_bad x hx P hP hper hvar

end

end Aperanton.MassGapChainContinuumInterfaces4DForged2
