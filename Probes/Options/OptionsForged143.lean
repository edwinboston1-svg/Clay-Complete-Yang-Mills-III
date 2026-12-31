/-
  OptionsForged143.lean -- forgery G143 (the Clay spec page's section 101, there G-LB).
  LB4 (`integral_wilson_blocks`) handed a function of the configurations of a torus whose time
  extent is `2 m + 1`: an odd circle is not two blocks of `m + 1` slices.  (In the module the
  time extent `2 (m + 1)` stands in the type of the torus, so the forged datum is the torus.)
  Expected: not compiled; the first error an application type mismatch at the argument `F`.
-/
import Aperanton.LayerBlockSplit4D

open MeasureTheory Aperanton.LatticeGaugeModel4D Aperanton.LayerBlockSplit4D

theorem g143 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (F : (Link4D (cons4 (2 * m + 1) Ms) → G) → ℝ) :
    ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (2 * m + 1) Ms)) =
      ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (2 * m + 1) Ms)) := by
  rw [integral_wilson_blocks s β Ms m F]
