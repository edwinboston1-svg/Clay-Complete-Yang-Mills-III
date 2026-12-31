/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Bends the `cellRefl0` parity involution hypothesis `θ * θ = 1` in
`cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos` to `hθ_bad : 0 ≤ θ` (for `θ ∉ {-1, 1}`,
`cellRefl0SymPartner θ φ` does not satisfy `ψ(cellRefl0 x, U) = θ * ψ(x, Θ_0 U)`). Lean must
refuse `hθ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged4

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

theorem forged4_reflPair_twoPoint_with_nonneg_theta_instead_of_sq_eq_one
    {G : Type*} [iG : Group G] [iT : TopologicalSpace G] [iTG : IsTopologicalGroup G]
    [iC : CompactSpace G] [iT2 : T2Space G] [iSC : SecondCountableTopology G]
    [iM : MeasurableSpace G] [iB : BorelSpace G]
    (n_half : ℕ) [in_half : NeZero n_half] [NeZero (2 * n_half)]
    (s : G → ℝ) (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β a : ℝ) (ha : 0 < a)
    (θ : ℝ) (hθ_bad : 0 ≤ θ)
    (φ : Site4D (cube4 (2 * n_half)) → (Link4D (cube4 (2 * n_half)) → G) → ℝ)
    (hφ_cont : ∀ x : Site4D (cube4 (2 * n_half)), Continuous (φ x))
    (r_loc : ℕ)
    (hφ_local : ∀ (x : Site4D (cube4 (2 * n_half))) (U V : Link4D (cube4 (2 * n_half)) → G),
      (∀ e : Link4D (cube4 (2 * n_half)),
        SiteNear4D (cube4 (2 * n_half)) r_loc x e.1 → U e = V e) →
      φ x U = φ x V)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((r_loc + 1 : ℕ) : ℝ) * a ≤ t₀)
    (hhigh : R + ((r_loc + 1 : ℕ) : ℝ) * a < (n_half : ℝ) * a) :
    0 ≤ θ * (latticeSchwinger s β (cube4 (2 * n_half)) a (cellRefl0SymPartner θ φ) 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re :=
  (@cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos G
    iG iT iTG iC iT2 iSC iM iB n_half in_half s hs hs_conj hs_inv β a ha θ hθ_bad
    φ hφ_cont r_loc hφ_local R hR t₀ ht₀ f hf_bdd hf_pos hlow hhigh).2.1

end Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged4
