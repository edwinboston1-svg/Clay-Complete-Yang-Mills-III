import Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D

/-!
# A forged claim, staked to be refused

`slabTwoSliceFn_pullConfig` called for a slab of `w` layers on a circle `L'` with `w ≤ L'` in
the place of `w + 1 ≤ L'`: on a circle of exactly `w` stops the two boundary slices of the slab
are one slice. Staked before the run: `LEAN_RC=1`, one error (a type mismatch at the argument
`hw'`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L L' : ℕ} [NeZero L] [NeZero L'] {Ms : Fin 3 → ℕ}
    [∀ a, NeZero (Ms a)] (s : G → ℝ) (β : ℝ) (a : ZMod L) (a' : ZMod L') {w : ℕ}
    (hw1 : 1 ≤ w) (hw : w + 1 ≤ L) (hw' : w ≤ L')
    {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a w e → U₁ e = U₂ e) → F U₁ = F U₂)
    (Va Vb : Link3D Ms → G) :
    slabTwoSliceFn G s β a' w (fun U ↦ F (pullConfig a a' U)) Va Vb =
      slabTwoSliceFn G s β a w F Va Vb :=
  slabTwoSliceFn_pullConfig G s β a a' hw1 hw hw' hF_loc Va Vb
