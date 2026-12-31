/-
  OptionsForged147.lean -- forgery G147 (the Clay spec page's section 101, there G-LF5).
  LF5 (`ymExpect4D_layer_shift`) handed `0 ≤ β` where `0 < β` is asked: the constant has no
  value at `β = 0`.
  Expected: not compiled; the first error an application type mismatch at the argument `hβ`.
-/
import Aperanton.LayerReflectionForm4D

open MeasureTheory Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D

theorem g147 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ}
    (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J]
    {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {Bd : ℝ}
    (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 ≤ β) (hm : 0 < m)
    {ℓ : Fin 4 → Link3D Ms} (hℓ : Function.Injective ℓ) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    {A : Block G Ms m → ℝ} (hA : Continuous A) (hAb : BotInv hm A)
    (hAt : BotInv hm (fun x ↦ A (revBlock x))) {Mo : Block G Ms m → ℝ} (hMob : BotInv hm Mo)
    (hMo : ∀ x, Mo x = ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i)))
    {H F2 : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hH : ∀ x x' : Block G Ms m, H (blockEquiv G Ms m (x, x')) = A x * Mo x)
    (hF2 : ∀ x x' : Block G Ms m, F2 (blockEquiv G Ms m (x, x')) = A x * A (revBlock x')) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) H ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) F2 :=
  ymExpect4D_layer_shift hs hconj hb hfeat hsB hβ hm hℓ hι lam hA hAb hAt hMob hMo hH hF2
