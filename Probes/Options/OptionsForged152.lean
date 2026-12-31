/-
  OptionsForged152.lean -- forgery G152 (the Clay spec page's section 107, there G-LX).
  (iii) for a character (`layer_refl_plaq_cov_sq_le_char`) handed sides of space of length at
  least one: `1 ≤ N μ` where `2 ≤ N μ` is asked.  On a side of length one the four links of a
  plaquette of space are not four different links, and the four-link expansion is not an
  expansion in four independent variables.
  Expected: not compiled; the first error an application type mismatch at the argument `hone`.
-/
import Aperanton.LayerReflectionChar4D

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.PositiveFormShift
open Aperanton.LayerReflectionConfig4D Aperanton.LayerReflectionChar4D

theorem g152 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) (hone : ∀ μ : Fin 4, μ ≠ 0 → 1 ≤ N μ)
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (p : Plaquette4D N)
    (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    (ymExpect4D G (charPlaq G R) β N (fun U ↦ F U * charPlaq G R (plaquetteHolonomy4D U p)) -
        ymExpect4D G (charPlaq G R) β N F *
          ymExpect4D G (charPlaq G R) β N
            (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p))) ^ 2 ≤
      (8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))) *
        (ymExpect4D G (charPlaq G R) β N (fun U ↦ F (layerRefl U) * F U) -
          ymExpect4D G (charPlaq G R) β N F ^ 2) :=
  layer_refl_plaq_cov_sq_le_char hN hm hone R hβ p hp0 hp1 hF hFs hFg
