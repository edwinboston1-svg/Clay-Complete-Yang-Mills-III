import Aperanton.RoughCellSetJointBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.RoughCellSetJointBound4D

/- FORGED CONTROL. It must fail on its claim: the weight of a set of rough cells is claimed
   without the factor `c ^ B.card` (the number of choices of one plaquette in each cell). A cell
   is rough when ANY of its plaquettes is; the count of the choices is part of the weight. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β)
    (hε : (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) ≤ 1)
    {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (cellP : ι → Finset (Plaquette4D N)) {c : ℕ} (hcard : ∀ x ∈ B, (cellP x).card ≤ c)
    (hdisj : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → Disjoint (cellP x) (cellP x')) :
    wilsonProb4D G s β N
        {U | ∀ x ∈ B, ∃ p ∈ cellP x, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ ((B.card + 23) / 24) :=
  wilsonProb4D_roughCells_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ hε B hB cellP
    hcard hdisj
