/-
  Aperanton.RoughCellSetJointBound4D
  The joint bound for a set of rough CELLS: for any family of pairwise disjoint sets of
  plaquettes (the cells), the probability that every cell holds a rough plaquette. (UNB) is not
  proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D

/-!
# The joint bound for a set of rough cells

WHY. Root 860 is the weight of a set of rough PLAQUETTES. The sum over the rough regions on the
line that gives `hoffB` runs over sets of rough CELLS, a cell being rough when one of its
plaquettes is. The event that every cell of a set is rough is the union, over the choices of
one plaquette in each cell, of the events that the chosen plaquettes are rough; when the cells
are pairwise disjoint a choice has as many plaquettes as there are cells.

WHAT THE MODULE HOLDS.

* `RCS0` (`roughCells_iff_exists_choice`, `card_choice_image`). The event as a union over the
  choices; a choice in pairwise disjoint cells has `B.card` plaquettes.
* `RCS1` (`wilsonProb4D_roughCells_le`). On a box with `N μ = 2 n μ` whose four half sides are
  even, with a floor of the plaquette at `δ / 96` on an open `W ∋ 1`, at every `β ≥ 0` at which
  the one-plaquette weight `ε = (probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))` is at most `1`: for
  every nonempty finite set `B` of cells whose sets of plaquettes are pairwise disjoint and
  have at most `c` plaquettes each,
  `wilsonProb4D {every cell of B holds a plaquette of deficit at least δ} ≤
    c ^ B.card * ε ^ ((B.card + 23) / 24)`.

WHAT IT IS NOT. The cells are any pairwise disjoint finite sets of plaquettes; the statement
that the `2^4` blocks of the library (`cellPlaqFinset`) are pairwise disjoint is not in this
module. It is a bound of rough plaquettes of the bare Wilson measure; the bad cells of one block
step of the tower (root 852) also ask the block kernel. No sum over the sets `B` is in it. It
binds `wilsonProb4D`; it holds for every compact group.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

namespace Aperanton.RoughCellSetJointBound4D

noncomputable section

/-! ## Section 0 (`RCS0`). Choices of one element in each cell -/

/-- Every cell of `B` holds an element with the property `R` if and only if some choice of one
    element in each cell has the property at every chosen element. -/
theorem roughCells_iff_exists_choice {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B : Finset ι) (cellP : ι → Finset α) (R : α → Prop) :
    (∀ x ∈ B, ∃ p ∈ cellP x, R p) ↔
      ∃ φ ∈ B.pi cellP, ∀ p ∈ B.attach.image (fun x ↦ φ x.1 x.2), R p := by
  constructor
  · intro h
    choose φ hφ using h
    refine ⟨φ, Finset.mem_pi.mpr fun x hx ↦ (hφ x hx).1, fun p hp ↦ ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hφ x.1 x.2).2
  · rintro ⟨φ, hφ, hR⟩ x hx
    exact ⟨φ x hx, Finset.mem_pi.mp hφ x hx,
      hR _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)⟩

/-- A choice of one element in each of pairwise disjoint cells has as many elements as there
    are cells. -/
theorem card_choice_image {ι α : Type*} [DecidableEq α] (B : Finset ι)
    (cellP : ι → Finset α)
    (hdisj : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → Disjoint (cellP x) (cellP x'))
    (φ : (x : ι) → x ∈ B → α) (hφ : ∀ x (hx : x ∈ B), φ x hx ∈ cellP x) :
    (B.attach.image (fun x ↦ φ x.1 x.2)).card = B.card := by
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro x x' h
  by_contra hne
  have hne' : x.1 ≠ x'.1 := fun h' ↦ hne (Subtype.ext h')
  have hd := hdisj x.1 x.2 x'.1 x'.2 hne'
  have h1 := hφ x.1 x.2
  have h2 := hφ x'.1 x'.2
  have heq : φ x.1 x.2 = φ x'.1 x'.2 := h
  rw [heq] at h1
  exact (Finset.disjoint_left.mp hd h1) h2

/-! ## Section 1 (`RCS1`). The joint bound for a set of rough cells -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [T2Space G] in
/-- The event that every plaquette of a finite set has the deficit at least `δ` is measurable. -/
theorem measurableSet_allRough {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (δ : ℝ)
    (P : Finset (Plaquette4D N)) :
    MeasurableSet {U : Link4D N → G | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := by
  have hEq : {U : Link4D N → G | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} =
      ⋂ p, ⋂ (_ : p ∈ P), {U : Link4D N → G | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hEq]
  exact (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const
      (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet

/-- The weight of one choice of a plaquette in each cell of a set of pairwise disjoint cells. -/
theorem wilsonProb4D_choice_rough_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β)
    (hε : (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) ≤ 1)
    {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (Q : Finset (Plaquette4D N))
    (hQ : Q.card = B.card) :
    wilsonProb4D G s β N {U : Link4D N → G | ∀ p ∈ Q,
        δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^
        ((B.card + 23) / 24) := by
  have hne : Q.Nonempty := by
    rw [← Finset.card_pos, hQ]
    exact Finset.card_pos.mpr hB
  have h := wilsonProb4D_plaquetteSet_rough_le_pow n hN n' hn' hs hs_conj hs_inv hmax hW h1W
    hm hβ Q hne hε
  rwa [hQ] at h

/-- **`RCS1` (`wilsonProb4D_roughCells_le`).** THE JOINT BOUND FOR A SET OF ROUGH CELLS. For
    every nonempty finite set `B` of cells whose sets of plaquettes are pairwise disjoint and
    have at most `c` plaquettes each, the probability that every cell of `B` holds a plaquette
    of deficit at least `δ` is at most `c ^ B.card` times the one-plaquette weight to the power
    `(B.card + 23) / 24`. -/
theorem wilsonProb4D_roughCells_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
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
      (c : ℝ) ^ B.card *
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ ((B.card + 23) / 24) := by
  classical
  have hε0 : 0 ≤ (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) _) (Real.exp_pos _).le
  obtain ⟨E, hE⟩ : ∃ E : ((x : ι) → x ∈ B → Plaquette4D N) → Set (Link4D N → G),
      E = fun φ ↦ {U : Link4D N → G | ∀ p ∈ B.attach.image (fun x ↦ φ x.1 x.2),
        δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := ⟨_, rfl⟩
  have hset : {U : Link4D N → G |
      ∀ x ∈ B, ∃ p ∈ cellP x, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} =
      {U | ∃ φ ∈ B.pi cellP, U ∈ E φ} := by
    rw [hE]
    exact Set.ext fun U ↦ roughCells_iff_exists_choice B cellP
      (fun p ↦ δ ≤ s 1 - s (plaquetteHolonomy4D U p))
  have hmeas : ∀ φ ∈ B.pi cellP, MeasurableSet (E φ) := fun φ _ ↦ by
    rw [hE]
    exact measurableSet_allRough hs δ _
  have hterm : ∀ φ ∈ B.pi cellP, wilsonProb4D G s β N (E φ) ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^
        ((B.card + 23) / 24) := fun φ hφ ↦ by
    rw [hE]
    exact wilsonProb4D_choice_rough_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ hε B hB
      _ (card_choice_image B cellP hdisj φ (Finset.mem_pi.mp hφ))
  have hnat : (B.pi cellP).card ≤ c ^ B.card := by
    rw [Finset.card_pi]
    exact Finset.prod_le_pow_card B (fun x ↦ (cellP x).card) c hcard
  have hreal : ((B.pi cellP).card : ℝ) ≤ (c : ℝ) ^ B.card := by exact_mod_cast hnat
  rw [hset]
  calc wilsonProb4D G s β N {U | ∃ φ ∈ B.pi cellP, U ∈ E φ}
      ≤ ∑ φ ∈ B.pi cellP, wilsonProb4D G s β N (E φ) :=
        wilsonProb4D_biUnion_le hs β (B.pi cellP) E hmeas
    _ ≤ ∑ _φ ∈ B.pi cellP,
          ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^
            ((B.card + 23) / 24) := Finset.sum_le_sum hterm
    _ = ((B.pi cellP).card : ℝ) *
          ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^
            ((B.card + 23) / 24) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c : ℝ) ^ B.card *
          ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^
            ((B.card + 23) / 24) :=
        mul_le_mul_of_nonneg_right hreal (pow_nonneg hε0 _)

end Main

end

end Aperanton.RoughCellSetJointBound4D
