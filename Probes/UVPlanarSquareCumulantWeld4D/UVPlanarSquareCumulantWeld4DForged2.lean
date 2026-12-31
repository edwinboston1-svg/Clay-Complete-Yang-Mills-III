/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Forged Probe 2: Non-Zero Mean `ymExpect4D G s β N (φ x) = 1` in OS Skewness Bound (`LEAN_RC=1`)

Hands `hmean_bad : ∀ x, ymExpect4D G s β N (φ x) = 1` where `= 0` is required in
`os_refl_skewness_sq_le_ursellCumulant4` (must fail with a type mismatch at `hmean_bad`).
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagOSDatum
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D

theorem forged2_nonzero_mean_os_skewness_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (hmean_bad : ∀ x, ymExpect4D G s β N (φ x) = 1)
    (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) :
    let T_refl := osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁
    let S_lat := latS s β N a φ
    0 ≤ (S_lat 2 (T_refl.subProd (quadEmb2 0 2 (by decide)))).re :=
  (os_refl_skewness_sq_le_ursellCumulant4 hN0 hs hs_conj hs_inv β ha hcont hmean_bad
    r hloc hcell x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hlow hhigh).1
