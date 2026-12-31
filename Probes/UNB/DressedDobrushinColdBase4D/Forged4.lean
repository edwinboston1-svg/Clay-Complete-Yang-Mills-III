/-
  Forged4.lean -- Bent conclusion check: demands `theoryDefect G T 512 ≤ 0` instead of `≤ 1 / 80`
  from `coldAt_dressedTiltColdClass` (must fail with `LEAN_RC=1`).
-/
import Aperanton.DressedDobrushinColdBase4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton
open Aperanton.DressedDobrushinColdBase4D

theorem forged4_zero_defect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) {T : GradedBridgeReduction4D.SideTheory G}
    (hT : T ∈ DressedTiltColdClass G d 2 512) :
    GradedBridgeReduction4D.theoryDefect G T 512 ≤ 0 :=
  coldAt_dressedTiltColdClass (d := d) (r₀ := 2) (L_min := 512) (L := 512)
    le_rfl (by decide) le_rfl T hT
