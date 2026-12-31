/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-!
# Forged Control 1 for `Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D`

Drops the interior-support hypothesis `hΦ_int` (`∀ u_in W₁ W₂, Φ (patchDomLinks M D u_in W₁) =
Φ (patchDomLinks M D u_in W₂)`) in `freeSeam_zero_decoupling_and_exact_ftc_diff`, replacing it
with single-configuration reflexivity at `W`. Falsified by `Φ(U) = s(U_p)` for any exterior
plaquette `p ∈ domExtPlaqs M D`, where `domSeamCondExpect ... 0 Φ W = s(W_p)` varies with `W`
while `fullSeamInterpExpect ... 0 Φ` is independent of `W`.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

namespace Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-- **Forged1:** claims `freeSeam_zero_decoupling_and_exact_ftc_diff` without exterior
    independence `hΦ_int` of `Φ`. Must be rejected by the kernel. -/
theorem forged1_missing_interior_support_of_obs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_refl : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      Φ (patchDomLinks M D u_in W) = Φ (patchDomLinks M D u_in W)) :
    domSeamCondExpect G s β M D 1 Φ W = domCondExpect G s β M D Φ W ∧
    fullSeamInterpExpect G s β M D 1 Φ = ymExpect4D G s β (cube4 M) Φ ∧
    domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ ∧
    domSeamCondExpect G s β M D 0 Φ W - fullSeamInterpExpect G s β M D 0 Φ = 0 ∧
    domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ =
      (∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))))) ∧
    (0 < β →
      |domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
        β * ∑ p ∈ domSeamPlaqs M D,
          sSup ((fun t : ℝ ↦
            |domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
              |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) ''
            Set.Icc 0 1)) :=
  @freeSeam_zero_decoupling_and_exact_ftc_diff G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β M inferInstance D Φ hΦ W hΦ_refl

end Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
