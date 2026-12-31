/-
  OptionsForged149.lean -- forgery G149 (the Clay spec page's section 107, there G-LC1).
  (i) (`layer_refl_var_nonneg`) handed the support of the SITE reflection: `ReadsHalf (m + 1) F`
  where `ReadsHalf m F` is asked.  On the time extent `2 (m + 1)` the half of the site
  reflection holds the layer of time-like links based at the time `m` and the slice `m + 1`;
  the half of the reflection through a layer does not, and a function of those links has no
  reflection positivity through the layer.
  Expected: not compiled; the first error an application type mismatch at the argument `hFsite`.
-/
import Aperanton.LayerReflectionConfig4D

open Aperanton.LatticeGaugeModel4D Aperanton.LayerReflectionConfig4D

theorem g149 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hFsite : ReadsHalf (m + 1) F) (hFg : EndInv m F) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2 :=
  layer_refl_var_nonneg hN hm hs hconj hb hfeat hβ hF hFsite hFg
