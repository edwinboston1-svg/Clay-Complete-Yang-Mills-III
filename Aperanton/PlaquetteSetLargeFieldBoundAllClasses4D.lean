/-
  Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
  The large-field bound for an ARBITRARY set of plaquettes, on a box whose four half sides are
  even: the probability that every plaquette of the set has a deficit of at least `δ` is at
  most `(C exp (-(β δ / 4))) ^ k` for a `k` with `card ≤ 24 k`. (UNB) is not proved; (A) is not
  proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.PlaquetteClassJointLargeFieldBound4D

/-!
# The large-field bound for an arbitrary set of plaquettes

WHY. Root 859 bounds an event on which the plaquettes of ONE class (one plane, one pair of
parities of the transverse coordinates) are rough. A set of rough cells holds plaquettes of all
`24` classes. One class holds at least a twenty-fourth of the set (a count), and the event that
the whole set is rough is an event on which that class is rough.

WHAT THE MODULE HOLDS.

* `PSA0` (`planePerm`, `plaqClass`, `card_plaqClass`). The class of a plaquette; there are `24`
  classes.
* `PSA1` (`wilsonProb4D_plaquetteSet_rough_le`). On a box with `N μ = 2 n μ` whose four half
  sides are even, with a floor of the plaquette at `δ / 96` on an open `W ∋ 1`, at every
  `β ≥ 0`: for every set `P` of plaquettes that is not empty there is `k` with
  `P.card ≤ 24 k`, `1 ≤ k ≤ P.card`, and
  `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
    ((probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))) ^ k`.
* `PSA2` (`plaquetteSet_largeField_bound_allClasses`). For every deficit `δ > 0` there is
  `C > 0`, free of the box, of the set and of the coupling, with that bound for `C`; and
  (`wilsonProb4D_plaquetteSet_rough_le_pow`) when `C exp (-(β δ / 4)) ≤ 1` the bound
  `(C exp (-(β δ / 4))) ^ ((P.card + 23) / 24)`.

WHAT IT IS NOT. The exponent is a twenty-fourth of the number of plaquettes, not the number
(the product over the classes is not proved: it asks Hölder's inequality over the classes). It
is a bound of rough PLAQUETTES of the bare Wilson measure; the bad cells of one block step of
the tower (root 852) also ask the block kernel. It binds `wilsonProb4D`; it holds for every
compact group.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteClassJointLargeFieldBound4D

namespace Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D

noncomputable section

/-! ## Section 0 (`PSA0`). The class of a plaquette -/

/-- A permutation of the axes that carries the axis `1` to the first direction of the plane and
    the axis `0` to the second. -/
def planePerm (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) : Equiv.Perm (Fin 4) :=
  Classical.choose (exists_perm_plane pq.1.1 pq.1.2 pq.2)

theorem planePerm_spec (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    planePerm pq 1 = pq.1.1 ∧ planePerm pq 0 = pq.1.2 :=
  Classical.choose_spec (exists_perm_plane pq.1.1 pq.1.2 pq.2)

/-- The class of a plaquette: its plane, and the parities of its two transverse coordinates. -/
def plaqClass {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2 :=
  (p.2, ⟨(p.1 (planePerm p.2 2)).val % 2, Nat.mod_lt _ two_pos⟩,
    ⟨(p.1 (planePerm p.2 3)).val % 2, Nat.mod_lt _ two_pos⟩)

/-- There are `24` classes. -/
theorem card_plaqClass :
    Fintype.card ({pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2) = 24 := by
  have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  rw [Fintype.card_prod, Fintype.card_prod, h6, Fintype.card_fin]

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`PSA1`). An arbitrary set of plaquettes -/

/-- **`PSA1` (`wilsonProb4D_plaquetteSet_rough_le`).** For every set `P` of plaquettes that is
    not empty there is `k` with `P.card ≤ 24 k` and `1 ≤ k ≤ P.card` such that the probability
    that every plaquette of `P` has the deficit at least `δ` is at most the one-plaquette weight
    to the power `k`. -/
theorem wilsonProb4D_plaquetteSet_rough_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaquette4D N)) (hP : P.Nonempty) :
    ∃ k : ℕ, P.card ≤ 24 * k ∧ 1 ≤ k ∧ k ≤ P.card ∧
      wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ k := by
  classical
  have hcardT : (Finset.univ :
      Finset ({pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2)).card = 24 := by
    rw [Finset.card_univ]
    exact card_plaqClass
  have hpos : 0 < P.card := Finset.card_pos.mpr hP
  have hlt : (Finset.univ :
      Finset ({pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 2 × Fin 2)).card *
        ((P.card - 1) / 24) < P.card := by
    rw [hcardT]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := P) (t := Finset.univ) (f := plaqClass) (fun p _ ↦ Finset.mem_univ _) hlt
  obtain ⟨cpq, c2, c3⟩ := c
  have hmem : ∀ p ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)),
      p ∈ P ∧ p.2 = cpq ∧ (p.1 (planePerm cpq 2)).val % 2 = c2.val ∧
        (p.1 (planePerm cpq 3)).val % 2 = c3.val := by
    intro p hp
    obtain ⟨hpP, hcl⟩ := Finset.mem_filter.mp hp
    obtain ⟨y, pq⟩ := p
    have h1 : pq = cpq := congrArg Prod.fst hcl
    subst h1
    exact ⟨hpP, rfl, congrArg (fun t ↦ t.2.1.val) hcl, congrArg (fun t ↦ t.2.2.val) hcl⟩
  have hinj : ∀ p₁ ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)),
      ∀ p₂ ∈ P.filter (fun p ↦ plaqClass p = (cpq, c2, c3)), p₁.1 = p₂.1 → p₁ = p₂ :=
    fun p₁ h₁ p₂ h₂ h ↦ Prod.ext h ((hmem p₁ h₁).2.1.trans (hmem p₂ h₂).2.1.symm)
  have hcardY : ((P.filter (fun p ↦ plaqClass p = (cpq, c2, c3))).image Prod.fst).card =
      (P.filter (fun p ↦ plaqClass p = (cpq, c2, c3))).card :=
    Finset.card_image_of_injOn hinj
  have hE : MeasurableSet {U : Link4D N → G |
      ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := by
    have hEq : {U : Link4D N → G | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} =
        ⋂ p, ⋂ (_ : p ∈ P), {U : Link4D N → G | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    exact (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hbound := wilsonProb4D_le_of_planeClass_rough n hN n' hn' hs hs_conj hs_inv hmax hW h1W
    hm hβ cpq.2 (planePerm cpq) (planePerm_spec cpq).1 (planePerm_spec cpq).2 c2.isLt c3.isLt
    ((P.filter (fun p ↦ plaqClass p = (cpq, c2, c3))).image Prod.fst)
    (fun y hy ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hmem p hp).2.2.1, (hmem p hp).2.2.2⟩)
    hE
    (fun U hU y hy ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have h := hU p (hmem p hp).1
      have hp_eq : p = (p.1, cpq) := Prod.ext rfl (hmem p hp).2.1
      rw [hp_eq] at h
      exact h)
  rw [hcardY] at hbound
  exact ⟨(P.filter (fun p ↦ plaqClass p = (cpq, c2, c3))).card, by omega, by omega,
    Finset.card_filter_le _ _, hbound⟩

/-- **`PSA2`, with a weight at most one (`wilsonProb4D_plaquetteSet_rough_le_pow`).** When the
    one-plaquette weight is at most `1`, the probability that every plaquette of `P` has the
    deficit at least `δ` is at most that weight to the power `(P.card + 23) / 24`. -/
theorem wilsonProb4D_plaquetteSet_rough_le_pow {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ)
    (hn' : ∀ μ, n μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaquette4D N)) (hP : P.Nonempty)
    (hε : (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) ≤ 1) :
    wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4))) ^ ((P.card + 23) / 24) := by
  obtain ⟨k, hk24, -, -, hk⟩ := wilsonProb4D_plaquetteSet_rough_le n hN n' hn' hs hs_conj
    hs_inv hmax hW h1W hm hβ P hP
  have hε0 : 0 ≤ (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) _) (Real.exp_pos _).le
  exact hk.trans (pow_le_pow_of_le_one hε0 hε (by omega))

/-- **`PSA2` (`plaquetteSet_largeField_bound_allClasses`).** THE LARGE-FIELD BOUND FOR AN
    ARBITRARY SET OF PLAQUETTES. For every deficit `δ > 0` there is a constant `C > 0`, free of
    the box, of the set and of the coupling, such that at every `β ≥ 0`, on every box with
    `N μ = 2 n μ` whose four half sides are even, and for every set `P` of plaquettes that is
    not empty, there is `k` with `P.card ≤ 24 k`, `1 ≤ k ≤ P.card` and
    `wilsonProb4D {every plaquette of P has the deficit at least δ} ≤
      (C * exp (-(β δ / 4))) ^ k`. -/
theorem plaquetteSet_largeField_bound_allClasses {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (n : Fin 4 → ℕ) [∀ μ, NeZero (n μ)] (n' : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      (∀ μ, n μ = 2 * n' μ) → ∀ P : Finset (Plaquette4D N), P.Nonempty →
      ∃ k : ℕ, P.card ≤ 24 * k ∧ 1 ≤ k ∧ k ≤ P.card ∧
        wilsonProb4D G s β N {U | ∀ p ∈ P, δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
          (C * Real.exp (-(β * δ / 4))) ^ k := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨(((probHaar G) W).toReal)⁻¹ ^ 16, pow_pos (inv_pos.mpr hv) _, ?_⟩
  intro β hβ N _ n _ n' hN hn' P hP
  exact wilsonProb4D_plaquetteSet_rough_le n hN n' hn' hs hs_conj hs_inv hmax hW h1W hm hβ P hP

end Main

end

end Aperanton.PlaquetteSetLargeFieldBoundAllClasses4D
