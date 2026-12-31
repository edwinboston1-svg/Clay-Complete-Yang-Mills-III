/-
  TargetForged134.lean -- G134 (the Clay spec page's section 78): the contraction of row TF7
  claimed for a family that is only known to satisfy the group law.  `degTube_massGap` asks that
  the family preserves inner products; here the proof of the group law is handed in its place.
  Expected: REFUSED, one error, an application type mismatch at `hmul`.
-/
import Aperanton.ClaySpecTubeFieldsFree4D

open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecTubeFieldsFree4D

theorem forged134 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : PoincareProper4D → H →L[ℂ] H)
    (hmul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (Δ : ℝ) (x y : Spacetime4) (ψ : H) :
    ‖degTube U x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ :=
  degTube_massGap (U := U) hmul Δ x y ψ
