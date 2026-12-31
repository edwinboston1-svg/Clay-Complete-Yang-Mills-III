import Aperanton.HilbertSchmidtThermalShift4D

/-! Known answers of `HilbertSchmidtThermalShift4D`: HS3 at one monomial of the plaquettes of one
slice (`w = 0`, no gap) and at one monomial of the plaquettes with a time side of one layer
(`w = 1`, no gap); HS1 at the matrix `Y = T ^ h`, where its left side is zero. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D

/-- One monomial of the plaquettes of space of a slice. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (q : Plaquette3D Ms → ℕ) (L : ℕ) [NeZero L] [NeZero (2 * L)] [NeZero (3 * L)]
    (hL : 2 * (0 + (0 + 1) + 0) = L) :
    (meanE G R β (2 * L) Ms (fun _ : Unit ↦ (([] : SlabTail Ms), q)) (fun _ ↦ 1)
          (3 * (0 + 1) + 4 * 0 + 4 * 0) -
        meanE G R β L Ms (fun _ : Unit ↦ (([] : SlabTail Ms), q)) (fun _ ↦ 1)
          ((0 + 1) + 2 * 0 + 2 * 0)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms (fun _ : Unit ↦ (([] : SlabTail Ms), q)) (fun _ ↦ 1) (2 * 0) (2 * 0) -
          meanE G R β L Ms (fun _ : Unit ↦ (([] : SlabTail Ms), q)) (fun _ ↦ 1)
            ((0 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  wilson_hilbertSchmidt_shift G R hβ Ms (fun _ : Unit ↦ (([] : SlabTail Ms), q)) (fun _ ↦ 1) 0
    (fun _ ↦ rfl) 0 0 L hL

/-- One monomial of the plaquettes with a time side of a layer: a slab of two slices. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (tl : Link3D Ms → ℕ) (L : ℕ) [NeZero L] [NeZero (2 * L)] [NeZero (3 * L)]
    (hL : 2 * (0 + (1 + 1) + 0) = L) :
    (meanE G R β (2 * L) Ms
          (fun _ : Unit ↦ (([(tl, 0)] : SlabTail Ms), (0 : Plaquette3D Ms → ℕ))) (fun _ ↦ 1)
          (3 * (1 + 1) + 4 * 0 + 4 * 0) -
        meanE G R β L Ms
          (fun _ : Unit ↦ (([(tl, 0)] : SlabTail Ms), (0 : Plaquette3D Ms → ℕ))) (fun _ ↦ 1)
          ((1 + 1) + 2 * 0 + 2 * 0)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms
            (fun _ : Unit ↦ (([(tl, 0)] : SlabTail Ms), (0 : Plaquette3D Ms → ℕ))) (fun _ ↦ 1)
            (2 * 0) (2 * 0) -
          meanE G R β L Ms
            (fun _ : Unit ↦ (([(tl, 0)] : SlabTail Ms), (0 : Plaquette3D Ms → ℕ))) (fun _ ↦ 1)
            ((1 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  wilson_hilbertSchmidt_shift G R hβ Ms
    (fun _ : Unit ↦ (([(tl, 0)] : SlabTail Ms), (0 : Plaquette3D Ms → ℕ))) (fun _ ↦ 1) 1
    (fun _ ↦ rfl) 0 0 L hL

/-- HS1 at `Y = T ^ h`: both normalised traces are `1`, the left side is zero, and the theorem
returns that the right side is nonnegative. -/
example {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) (hT : Tᵀ = T) (h : ℕ)
    (hZ : 0 < (T ^ (2 * h)).trace) :
    ((T ^ (2 * h)).trace * (T ^ h * T ^ (3 * h)).trace -
        (T ^ (4 * h)).trace * (T ^ h * T ^ h).trace) ^ 2 ≤
      ((T ^ (2 * h)).trace * (T ^ (6 * h)).trace - (T ^ (4 * h)).trace ^ 2) *
        ((T ^ (2 * h)).trace * ((T ^ h)ᵀ * T ^ h).trace - (T ^ h * T ^ h).trace ^ 2) :=
  trace_shift_sq_le T (T ^ h) hT h hZ
