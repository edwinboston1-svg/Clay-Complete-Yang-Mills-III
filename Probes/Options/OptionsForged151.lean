/-
  OptionsForged151.lean -- forgery G151 (the Clay spec page's section 107, there G-LC3).
  (iii) (`layer_refl_plaq_cov_sq_le`) handed a plaquette based at the time `1`: `p.1 0 = 1`
  where `p.1 0 = 0` is asked.  The shift inequality is for a plaquette of the slice next to the
  plane of the reflection, the slice `0`.
  Expected: not compiled; the first error an application type mismatch at the argument `hpone`.
-/
import Aperanton.LayerReflectionConfig4D

open Aperanton.LatticeGaugeModel4D Aperanton.PositiveFormShift
open Aperanton.LayerReflectionConfig4D

theorem g151 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) (h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ N μ)
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u)
    {J : Type*} [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {Bd : ℝ}
    (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 < β) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    (hplaq : ∀ u : Fin 4 → G,
      s (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) = ∑ a, lam a * ∏ i, b (ι a i) (u i))
    (p : Plaquette4D N) (hpone : p.1 0 = 1) (hp1 : p.2.1.1 ≠ 0) {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    (ymExpect4D G s β N (fun U ↦ F U * s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β N F * ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p))) ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2) :=
  layer_refl_plaq_cov_sq_le hN hm h2 hs hconj hb hfeat hsB hβ hι lam hplaq p hpone hp1 hF hFs hFg
