/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D

/-!
# Negative Control G3 for `Aperanton.QuotientCoverAndUVEquiv4D`

Weakens the strict sub-box non-wraparound bound `∀ μ, L μ < N μ` to `∀ μ, L μ ≤ N μ`
(allowing `L = N` where periodic 4-torus cohomology `H²(T⁴; Z) ≠ 0` obstructs lifting)
in `cq2_torus_subBox_small_plaquette_lift` (must be refused with one `Application type mismatch`
at `hLN_bad`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCoverAndUVEquiv4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientCoverAndUVEquiv4D

theorem forged_cq_g3
    {Gc H : Type*} [Group Gc] [Group H]
    (π : Gc →* H) (hπ_surj : Function.Surjective π)
    (hker_cent : π.ker ≤ Subgroup.center Gc)
    {V₁ V₆ : Set Gc} {locLift : H → Gc}
    (h1V₁ : (1 : Gc) ∈ V₁)
    (hV₁_symm : ∀ x ∈ V₁, x⁻¹ ∈ V₁)
    (hV₁_conj : ∀ (g : Gc) {x : Gc}, x ∈ V₁ → g * x * g⁻¹ ∈ V₁)
    (hprod6 : ∀ x₁ ∈ V₁, ∀ x₂ ∈ V₁, ∀ x₃ ∈ V₁, ∀ x₄ ∈ V₁, ∀ x₅ ∈ V₁, ∀ x₆ ∈ V₁,
      x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ∈ V₆)
    (hV₆_ker : ∀ z ∈ π.ker, z ∈ V₆ → z = 1)
    (hloc_1 : locLift 1 = 1)
    (hloc_uniq : ∀ u ∈ π '' V₁, ∀ w ∈ V₁, π w = u ↔ w = locLift u)
    {N L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hLN_bad : ∀ μ : Fin 4, L μ ≤ N μ)
    (x₀ : Site4D N)
    (U : Link4D N → H)
    (hsmall : ∀ (y : BoxSite L) (μ ν : Fin 4),
      (y μ).val < L μ → (y ν).val < L ν →
      orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν ∈ π '' V₁) :
    ∃ U_lift : Link4D N → Gc,
      (∀ e : Link4D N, π (U_lift e) = U e) ∧
      ∀ (y : BoxSite L) (μ ν : Fin 4),
        (y μ).val < L μ → (y ν).val < L ν →
        orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν ∈ V₁ ∧
        orientedPlaqHolonomy4D U_lift (subBoxSite x₀ y) μ ν =
          locLift (orientedPlaqHolonomy4D U (subBoxSite x₀ y) μ ν) :=
  cq2_torus_subBox_small_plaquette_lift π hπ_surj hker_cent h1V₁ hV₁_symm hV₁_conj
    hprod6 hV₆_ker hloc_1 hloc_uniq hLN_bad x₀ U hsmall

end Aperanton.QuotientCoverAndUVEquiv4DForged3
