/-
  OptionsForged144.lean -- forgery G144 (the Clay spec page's section 101, there G-LF1).
  LF1 (`halfW_gaugeBot`) handed a weight with no conjugation invariance: the invariance under
  the inversion stands in the place where the invariance under conjugation is asked.
  Expected: not compiled; the first error an application type mismatch at the argument `hinv`.
-/
import Aperanton.LayerReflectionForm4D

open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LayerReflectionForm4D

theorem g144 {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {w : Plane4 → G → ℝ} (hinv : ∀ p (u : G), w p u⁻¹ = w p u) (hm : 0 < m)
    (g : Site3D Ms → G) (x : Block G Ms m) : halfW w (gaugeBot hm g x) = halfW w x :=
  halfW_gaugeBot hinv hm g x
