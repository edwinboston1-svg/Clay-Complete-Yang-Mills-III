/-
  OptionsForged150.lean -- forgery G150 (the Clay spec page's section 107, there G-LC2).
  (ii) (`layer_refl_cov_sq_le`) handed, for the support of `H`, the support of `F`.
  Expected: not compiled; the first error an application type mismatch at the fifth hypothesis
  on the two functions (`hFs` where `ReadsHalf m H` is asked).
-/
import Aperanton.LayerReflectionConfig4D

open Aperanton.LatticeGaugeModel4D Aperanton.LayerReflectionConfig4D

theorem g150 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) (hHg : EndInv m H) :
    (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * H U) -
        ymExpect4D G s β N F * ymExpect4D G s β N H) ^ 2 ≤
      (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2) *
        (ymExpect4D G s β N (fun U ↦ H (layerRefl U) * H U) -
          ymExpect4D G s β N H ^ 2) :=
  layer_refl_cov_sq_le hN hm hs hconj hb hfeat hβ hF hH hFs hFg hFs hHg
