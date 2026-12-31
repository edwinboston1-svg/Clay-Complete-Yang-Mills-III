/-
  OptionsForged146.lean -- forgery G146 (the Clay spec page's section 101, there G-LF2b).
  LF2 (`integral_wilson_eq_form`) at halves of one slice: `0 ≤ m` handed where `0 < m` is
  asked.  At the time extent two the two cut layers join the same two slices and the identity
  is false (seat `iii-44`'s hole).
  Expected: not compiled; the first error an application type mismatch at the argument `hm'`.
-/
import Aperanton.LayerReflectionForm4D

open MeasureTheory Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D

theorem g146 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ}
    (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u)
    (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (hm : 0 < m) (hm' : 0 ≤ m)
    {A B : Block G Ms m → ℝ} (hA : Continuous A) (hB : Continuous B) (hAb : BotInv hm A)
    (hBt : BotInv hm (fun x ↦ B (revBlock x)))
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hF : ∀ x x' : Block G Ms m, F (blockEquiv G Ms m (x, x')) = A x * B (revBlock x')) :
    ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ A x * halfW (wilsonP s β) x) (fun x ↦ B x * halfW (wilsonP s β) x) :=
  integral_wilson_eq_form hs hconj hinv β hm' hA hB hAb hBt hF
