import Aperanton.PlaquetteClassJointLargeFieldBound4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.PlaquetteChessboard4D
open Aperanton.PlaquetteClassJointLargeFieldBound4D

/- FORGED CONTROL. It must fail on its claim: the weight `K ^ Y.card` is claimed for a set of
   sites fixed by ONE of the two transverse parities only (the parity of the coordinate `σ 3`
   left free). A class of places is fixed by BOTH parities; a set of mixed classes has the
   weight of its largest class and no more. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) {a b : Fin 4} (hab : a < b)
    (σ : Equiv.Perm (Fin 4)) (hσ1 : σ 1 = a) (hσ0 : σ 0 = b) {e₂ e₃ : ℕ} (he₂ : e₂ < 2)
    (he₃ : e₃ < 2) (Y : Finset (Site4D N))
    (hY2 : ∀ y ∈ Y, (y (σ 2)).val % 2 = e₂)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hrough : ∀ U ∈ E, ∀ y ∈ Y, δ ≤ s 1 - plaqVal s a b hab U y) :
    wilsonProb4D G s β N E ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ Y.card :=
  wilsonProb4D_le_of_planeClass_rough n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ hab σ
    hσ1 hσ0 he₂ he₃ Y hY2 hE hrough
