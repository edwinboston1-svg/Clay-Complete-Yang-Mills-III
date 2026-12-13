/-
  Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D
  The large-field bound for an arbitrary set of plaquettes in the form of a weight PER
  PLAQUETTE: on a box whose four half sides are even, the probability that every plaquette of a
  set `P` has a deficit of at least `δ` is at most `(C exp (-(β δ / 96))) ^ P.card`.
  (UNB) is not proved; (A) is not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.RoughCellSetJointBound4D

/-!
# The large-field bound for a set of plaquettes, as a weight per plaquette

WHY. Root 860 bounds the probability that every plaquette of a set `P` is rough by the
one-plaquette weight `ε = K exp (-(β δ / 4))` to the power `(P.card + 23) / 24` (one class out
of 24 holds a twenty-fourth of the set). A sum over sets of rough cells that is carried out cell
by cell (the choice of one rough plaquette or one misaligned coarse link in each cell, a product
of weights) asks the bound in the form `q ^ P.card`. With `q = ε ^ (1/24)` the two forms are one:
`q ^ 24 = ε`, and `24 * ((n + 23) / 24) ≥ n`.

WHAT THE MODULE HOLDS.

* `PPW0` (`wilsonProb4D_le_one`, `perPlaquetteWeight_pow_24`, `le_perPlaquetteWeight_pow`).
  The Wilson probability of a measurable event is at most `1`; the twenty-fourth power of
  `K ^ (1/24) * exp (-(β δ / 96))` is `K * exp (-(β δ / 4))`; and the passage between the two
  forms for real numbers (no condition on the size of the weight: when `q ≥ 1` the bound
  `q ^ n ≥ 1` is the bound of a probability).
* `PPW1` (`wilsonProb4D_plaquetteSet_rough_le_perPlaquette`). On a box with `N μ = 2 n μ` whose
  four half sides are even, with a floor of the plaquette at `δ / 96` on an open `W ∋ 1`, at
  every `β ≥ 0` and for EVERY finite set `P` of plaquettes (the empty set included),
  `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
    (((probHaar G W)⁻¹ ^ 16) ^ (1/24) * exp (-(β δ / 96))) ^ P.card`.
* `PPW2` (`plaquetteSet_largeField_perPlaquette_bound`). For every deficit `δ > 0` a constant
  `C > 0`, free of the box, of the set and of the coupling, with
  `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
    (C * exp (-(β δ / 96))) ^ P.card`.
* `PPW3` (`simpleLie_plaquetteSet_largeField_perPlaquette_bound`). The same for the plaquette
  function of a compact connected simple Lie group, the deficit read from `L.repDim`.

WHAT IT IS NOT. The rate is `δ / 96` per plaquette, a twenty-fourth of the rate `δ / 4` of one
plaquette: the exact exponent `P.card` at the rate `δ / 4` is proved for a set inside ONE
reflection orbit (root 858) and is not proved for a set of plaquettes of several classes. It is
a bound of rough plaquettes of the bare Wilson measure; the bad cells of one block step of the
tower (root 852) also ask the block kernel. It binds `wilsonProb4D`.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
open Aperanton.RoughCellSetJointBound4D

namespace Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D

noncomputable section

/-! ## Section 0 (`PPW0`). The two forms of the weight -/

/-- The twenty-fourth power of the weight per plaquette is the weight of one plaquette. -/
theorem perPlaquetteWeight_pow_24 {K : ℝ} (hK : 0 ≤ K) (β δ : ℝ) :
    (K ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(β * δ / 96))) ^ 24 =
      K * Real.exp (-(β * δ / 4)) := by
  have he : ((24 : ℕ) : ℝ) * (-(β * δ / 96)) = -(β * δ / 4) := by
    push_cast
    ring
  rw [mul_pow, Real.rpow_inv_natCast_pow hK (by norm_num), ← Real.exp_nat_mul, he]

/-- The passage from the power `(n + 23) / 24` of the weight of one plaquette to the power `n`
    of the weight per plaquette, for a number `p ≤ 1`. No condition on the size of the weight. -/
theorem le_perPlaquetteWeight_pow {p K β δ : ℝ} {n : ℕ} (hK : 0 ≤ K) (hp1 : p ≤ 1)
    (hpow : n ≠ 0 → K * Real.exp (-(β * δ / 4)) ≤ 1 →
      p ≤ (K * Real.exp (-(β * δ / 4))) ^ ((n + 23) / 24)) :
    p ≤ (K ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(β * δ / 96))) ^ n := by
  have hq0 : 0 ≤ K ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(β * δ / 96)) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.exp_pos _).le
  have hq24 := perPlaquetteWeight_pow_24 hK β δ
  rcases le_or_gt 1 (K ^ (((24 : ℕ) : ℝ)⁻¹) * Real.exp (-(β * δ / 96))) with hq1 | hq1
  · exact hp1.trans (one_le_pow₀ hq1)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [pow_zero]
      exact hp1
    · have hε : K * Real.exp (-(β * δ / 4)) ≤ 1 := by
        rw [← hq24]
        exact pow_le_one₀ hq0 hq1.le
      have h := hpow (Nat.pos_iff_ne_zero.mp hn) hε
      rw [← hq24, ← pow_mul] at h
      exact h.trans (pow_le_pow_of_le_one hq0 hq1.le (by omega))

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Wilson probability of a measurable event is at most `1`. -/
theorem wilsonProb4D_le_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {E : Set (Link4D N → G)} (hE : MeasurableSet E) :
    wilsonProb4D G s β N E ≤ 1 := by
  have h := wilsonProb4D_le_ymExpect4D G hs β N hE (F := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  rwa [Aperanton.LatticeGaugeModel4D.ymExpect4D_one G hs β N] at h

/-! ## Section 1 (`PPW1`, `PPW2`). The weight per plaquette -/

/-- **`PPW1` (`wilsonProb4D_plaquetteSet_rough_le_perPlaquette`).** THE LARGE-FIELD BOUND FOR
    AN ARBITRARY SET OF PLAQUETTES, AS A WEIGHT PER PLAQUETTE. On a box whose four half sides
    are even, at every `β ≥ 0`, for every finite set `P` of plaquettes, the probability that
    every plaquette of `P` has the deficit at least `δ` is at most the weight
    `((probHaar G W)⁻¹ ^ 16) ^ (1/24) * exp (-(β δ / 96))` to the power `P.card`. -/
theorem wilsonProb4D_plaquetteSet_rough_le_perPlaquette {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaquette4D N)) :
    wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      (((((probHaar G) W).toReal)⁻¹ ^ 16) ^ (((24 : ℕ) : ℝ)⁻¹) *
        Real.exp (-(β * δ / 96))) ^ P.card :=
  le_perPlaquetteWeight_pow (pow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) _)
    (wilsonProb4D_le_one hs β (measurableSet_allRough hs δ P))
    (fun hne hε ↦ wilsonProb4D_plaquetteSet_rough_le_pow n hN n' hn' hs hs_conj hs_inv hmax hW
      h1W hm hβ P (Finset.card_ne_zero.mp hne) hε)

/-- **`PPW2` (`plaquetteSet_largeField_perPlaquette_bound`).** For every deficit `δ > 0` there
    is a constant `C > 0`, free of the box, of the set and of the coupling, such that at every
    `β ≥ 0`, on every box with `N μ = 2 n μ` whose four half sides are even, and for every
    finite set `P` of plaquettes,
    `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
      (C * exp (-(β δ / 96))) ^ P.card`. -/
theorem plaquetteSet_largeField_perPlaquette_bound {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (n : Fin 4 → ℕ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      (∀ μ, n μ = 2 * n' μ) → ∀ P : Finset (Plaquette4D N),
        wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
          (C * Real.exp (-(β * δ / 96))) ^ P.card := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨((((probHaar G) W).toReal)⁻¹ ^ 16) ^ (((24 : ℕ) : ℝ)⁻¹),
    Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr hv) _) _, ?_⟩
  intro β hβ N _ n _ n' hN hn' P
  exact wilsonProb4D_plaquetteSet_rough_le_perPlaquette n hN n' hn' hs hs_conj hs_inv hmax hW
    h1W hm hβ P

/-! ## Section 2 (`PPW3`). The plaquette function of a compact connected simple Lie group -/

/-- **`PPW3` (`simpleLie_plaquetteSet_largeField_perPlaquette_bound`).** For a compact connected
    simple Lie group and every deficit `δ > 0` there is a constant `C > 0`, free of the box, of
    the set and of the coupling, such that at every `β ≥ 0`, on every box with `N μ = 2 n μ`
    whose four half sides are even, and for every finite set `P` of plaquettes,
    `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
      (C * exp (-(β δ / 96))) ^ P.card`, the deficit read from `L.repDim`. -/
theorem simpleLie_plaquetteSet_largeField_perPlaquette_bound
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (n : Fin 4 → ℕ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      (∀ μ, n μ = 2 * n' μ) → ∀ P : Finset (Plaquette4D N),
        wilsonProb4D G L.carrier.wilsonPlaq β N
            {U | ∀ p ∈ P,
              δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          (C * Real.exp (-(β * δ / 96))) ^ P.card := by
  have hplaq_eq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have h1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := by
    rw [hplaq_eq]
    exact Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim L.carrier.rep
  have hmax : ∀ g, L.carrier.wilsonPlaq g ≤ L.carrier.wilsonPlaq 1 := fun g ↦ by
    rw [h1, hplaq_eq]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep g)
  obtain ⟨C, hC, h⟩ := plaquetteSet_largeField_perPlaquette_bound
    L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv hmax hδ
  refine ⟨C, hC, fun β hβ N _ n _ n' hN hn' P ↦ ?_⟩
  have hP := h β hβ N n n' hN hn' P
  rwa [h1] at hP

end Main

end

end Aperanton.PlaquetteSetLargeFieldPerPlaquetteWeight4D
