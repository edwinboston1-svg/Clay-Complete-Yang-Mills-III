/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
import Aperanton.LatticeGaugeModel4D

/-!
# The comparison of the two boxes of the Wilson lattice as a sum over the sets of links that do
# not fit inside one window

Namespace `Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D`.

The links of the full box `(2L, 2L, 2L, 2L)` lie over the links of the half box
`(L, 2L, 2L, 2L)`, two over each, by the reduction of the first coordinate of the site modulo
`L`; the slab of a link is the first coordinate of its site. The weight of a plaquette is
`exp (β s (U_p))`, a function of its four links. The total of a set `T` of links is the integral,
against the product of the Haar probability measures, of the product of the weights of the
plaquettes inside `T`. Then, at every coupling, `swapDefect4D` is twice the sum of the connected
coefficients of the totals of the half box over the sets of links that meet every slab, minus
the sum of the connected coefficients of the totals of the full box over the sets of links
outside the windows.

## The statements
* `eq_or_eq_add_of_castHom_eq`, `castHom_injective_of_eq`.
* `redSite`, `swapSite`, `redSite_shift`, `redSite_swap`, `swapSite_shift`,
  `eq_or_eq_swapSite_of_redSite_eq`, `redSite_surjective`.
* `redLink`, `swapLink`, `slabFull`, `slabHalf`, `slabCover_links`: the links of the full box
  are a double cover with slabs of the links of the half box.
* `plaqLinks`, `redPlaq`, `swapPlaq`, `plaqCover_links`, `near_of_mem_plaqLinks`.
* `plaqWeight`, `localWeights_plaq`, `plaqWeight_redPlaq`,
  `wilsonPartition4D_eq_integral_prod`.
* `swapDefect4D_eq_sum_conn`: the exact formula.
* `abs_swapDefect4D_le`: the bound from the sums of the connected coefficients of the sets of at
  least `L` links through one link.
-/

set_option autoImplicit false

namespace Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D

open MeasureTheory
open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
open Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D

noncomputable section

/-! ## Section 1. Residues -/

/-- Two residues modulo `k = 2 m` with one reduction modulo `m` are equal or differ by `m`. -/
theorem eq_or_eq_add_of_castHom_eq {m k : ℕ} (hk : k = 2 * m) (hd : m ∣ k) {p q : ZMod k}
    (h : ZMod.castHom hd (ZMod m) p = ZMod.castHom hd (ZMod m) q) :
    q = p ∨ q = p + (m : ZMod k) := by
  subst hk
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (q - p)
  have h1 : ((j : ℤ) : ZMod m) = 0 := by
    rw [← map_intCast (ZMod.castHom hd (ZMod m)) j, hj, map_sub, h, sub_self]
  obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j m).mp h1
  rcases Int.even_or_odd' t with ⟨r, rfl | rfl⟩
  · left
    have h2 : q - p = 0 := by
      rw [← hj]
      have e : ((m : ℤ) * (2 * r) : ℤ) = ((2 * m : ℕ) : ℤ) * r := by
        push_cast
        ring
      rw [e, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    exact sub_eq_zero.mp h2
  · right
    have h2 : q - p = (m : ZMod (2 * m)) := by
      rw [← hj]
      have e : ((m : ℤ) * (2 * r + 1) : ℤ) = ((2 * m : ℕ) : ℤ) * r + (m : ℤ) := by
        push_cast
        ring
      rw [e, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add, Int.cast_natCast]
    rw [← h2]
    ring

/-- The reduction between equal moduli is injective. -/
theorem castHom_injective_of_eq {m k : ℕ} (hk : k = m) (hd : m ∣ k) :
    Function.Injective (ZMod.castHom hd (ZMod m)) := by
  subst hk
  intro p q h
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (p - q)
  have h1 : ((j : ℤ) : ZMod k) = 0 := by
    rw [← map_intCast (ZMod.castHom hd (ZMod k)) j, hj, map_sub, h, sub_self]
  rw [hj] at h1
  exact sub_eq_zero.mp h1

/-! ## Section 2. The sites of the two boxes -/

section Sites

variable (L : ℕ)

theorem boxHalf_dvd_boxFull (μ : Fin 4) : boxHalf4D L μ ∣ boxFull4D L μ := by
  fin_cases μ
  · exact dvd_mul_left L 2
  · exact dvd_refl (2 * L)
  · exact dvd_refl (2 * L)
  · exact dvd_refl (2 * L)

theorem boxFull_eq_boxHalf_of_ne {μ : Fin 4} (hμ : μ ≠ 0) : boxFull4D L μ = boxHalf4D L μ := by
  fin_cases μ
  · exact absurd rfl hμ
  · rfl
  · rfl
  · rfl

/-- The reduction of a site of the full box to a site of the half box: the first coordinate
    modulo `L`. -/
def redSite (x : Site4D (boxFull4D L)) : Site4D (boxHalf4D L) := fun μ ↦
  ZMod.castHom (boxHalf_dvd_boxFull L μ) (ZMod (boxHalf4D L μ)) (x μ)

/-- The shift of a site of the full box by `L` in the first direction. -/
def swapSite (x : Site4D (boxFull4D L)) : Site4D (boxFull4D L) :=
  Function.update x 0 (x 0 + (L : ZMod (boxFull4D L 0)))

theorem redSite_shift (x : Site4D (boxFull4D L)) (μ : Fin 4) :
    redSite L (shiftSite4D x μ) = shiftSite4D (redSite L x) μ := by
  funext ν
  unfold redSite shiftSite4D
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self, Function.update_self, map_add, map_one]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem redSite_swap (x : Site4D (boxFull4D L)) : redSite L (swapSite L x) = redSite L x := by
  funext ν
  unfold redSite swapSite
  by_cases h : ν = 0
  · subst h
    have e : ((L : ℕ) : ZMod (boxHalf4D L 0)) = 0 := ZMod.natCast_self L
    rw [Function.update_self, map_add, map_natCast, e, add_zero]
  · rw [Function.update_of_ne h]

theorem swapSite_shift (x : Site4D (boxFull4D L)) (μ : Fin 4) :
    swapSite L (shiftSite4D x μ) = shiftSite4D (swapSite L x) μ := by
  unfold swapSite shiftSite4D
  by_cases h : μ = 0
  · subst h
    rw [Function.update_self, Function.update_self, Function.update_idem,
      Function.update_idem]
    congr 1
    ring
  · rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

/-- **Two sites of the full box with one reduction are equal or differ by `L` in the first
    direction.** -/
theorem eq_or_eq_swapSite_of_redSite_eq {x x' : Site4D (boxFull4D L)}
    (h : redSite L x = redSite L x') : x' = x ∨ x' = swapSite L x := by
  have hne : ∀ μ : Fin 4, μ ≠ 0 → x' μ = x μ := fun μ hμ ↦
    (castHom_injective_of_eq (boxFull_eq_boxHalf_of_ne L hμ) (boxHalf_dvd_boxFull L μ)
      (congrFun h μ)).symm
  have h0 := eq_or_eq_add_of_castHom_eq (m := boxHalf4D L 0) (k := boxFull4D L 0) rfl
    (boxHalf_dvd_boxFull L 0) (congrFun h 0)
  rcases h0 with h0 | h0
  · left
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      exact h0
    · exact hne μ hμ
  · right
    funext μ
    unfold swapSite
    by_cases hμ : μ = 0
    · subst hμ
      rw [Function.update_self]
      exact h0
    · rw [Function.update_of_ne hμ]
      exact hne μ hμ

theorem redSite_surjective : Function.Surjective (redSite L) := by
  intro y
  choose k hk using fun μ ↦ ZMod.intCast_surjective (y μ)
  refine ⟨fun μ ↦ ((k μ : ℤ) : ZMod (boxFull4D L μ)), ?_⟩
  funext μ
  unfold redSite
  rw [map_intCast, hk]

end Sites

/-! ## Section 3. The links: a double cover with slabs -/

section Links

variable (L : ℕ)

/-- The reduction of a link of the full box. -/
def redLink (ℓ : Link4D (boxFull4D L)) : Link4D (boxHalf4D L) := (redSite L ℓ.1, ℓ.2)

/-- The shift of a link of the full box by `L` in the first direction. -/
def swapLink (ℓ : Link4D (boxFull4D L)) : Link4D (boxFull4D L) := (swapSite L ℓ.1, ℓ.2)

/-- The slab of a link of the full box: the first coordinate of its site. -/
def slabFull (ℓ : Link4D (boxFull4D L)) : ZMod (2 * L) := ℓ.1 0

/-- The slab of a link of the half box: the first coordinate of its site. -/
def slabHalf (ℓ : Link4D (boxHalf4D L)) : ZMod L := ℓ.1 0

/-- **The links of the full box are a double cover with slabs of the links of the half
    box.** -/
theorem slabCover_links :
    SlabCover L (redLink L) (swapLink L) (slabHalf L) (slabFull L) where
  proj_tau := fun ℓ ↦ Prod.ext (redSite_swap L ℓ.1) rfl
  fib := fun ℓ ℓ' h ↦ by
    have h1 : redSite L ℓ.1 = redSite L ℓ'.1 :=
      (congrArg Prod.fst h : (redLink L ℓ).1 = (redLink L ℓ').1)
    have h2 : ℓ.2 = ℓ'.2 := (congrArg Prod.snd h : (redLink L ℓ).2 = (redLink L ℓ').2)
    rcases eq_or_eq_swapSite_of_redSite_eq L h1 with k | k
    · exact Or.inl (Prod.ext k h2.symm)
    · exact Or.inr (Prod.ext k h2.symm)
  sur := fun y ↦ by
    obtain ⟨x, hx⟩ := redSite_surjective L y.1
    exact ⟨(x, y.2), Prod.ext hx rfl⟩
  slab_tau := fun ℓ ↦ by
    change (swapSite L ℓ.1) 0 = ℓ.1 0 + (L : ZMod (boxFull4D L 0))
    unfold swapSite
    rw [Function.update_self]
  slab_proj := fun ℓ k h ↦ by
    have e : redSite L ℓ.1 0 = ((k : ℤ) : ZMod (boxHalf4D L 0)) := by
      unfold redSite
      rw [show ℓ.1 0 = ((k : ℤ) : ZMod (boxFull4D L 0)) from h, map_intCast]
    exact e

end Links

/-! ## Section 4. The plaquettes -/

section Plaquettes

/-- The four links of a plaquette. -/
def plaqLinks {N : Fin 4 → ℕ} (p : Plaquette4D N) : Finset (Link4D N) :=
  {(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)}

theorem mem_plaqLinks {N : Fin 4 → ℕ} (p : Plaquette4D N) (ℓ : Link4D N) :
    ℓ ∈ plaqLinks p ↔ ℓ = (p.1, p.2.1.1) ∨ ℓ = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
      ℓ = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ ℓ = (p.1, p.2.1.2) := by
  unfold plaqLinks
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

variable (L : ℕ)

/-- The reduction of a plaquette of the full box. -/
def redPlaq (p : Plaquette4D (boxFull4D L)) : Plaquette4D (boxHalf4D L) := (redSite L p.1, p.2)

/-- The shift of a plaquette of the full box by `L` in the first direction. -/
def swapPlaq (p : Plaquette4D (boxFull4D L)) : Plaquette4D (boxFull4D L) :=
  (swapSite L p.1, p.2)

/-- **The plaquettes of the full box are a double cover of the plaquettes of the half box, and
    their links follow the cover of the links.** -/
theorem plaqCover_links :
    PlaqCover (redLink L) (swapLink L) (plaqLinks (N := boxHalf4D L))
      (plaqLinks (N := boxFull4D L)) (redPlaq L) (swapPlaq L) where
  supp_proj := fun p ↦ by
    unfold plaqLinks
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    change _ = ({(redSite L p.1, p.2.1.1), (redSite L (shiftSite4D p.1 p.2.1.1), p.2.1.2),
      (redSite L (shiftSite4D p.1 p.2.1.2), p.2.1.1), (redSite L p.1, p.2.1.2)} :
        Finset (Link4D (boxHalf4D L)))
    rw [redSite_shift, redSite_shift]
    rfl
  supp_tau := fun p ↦ by
    unfold plaqLinks
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    change _ = ({(swapSite L p.1, p.2.1.1), (swapSite L (shiftSite4D p.1 p.2.1.1), p.2.1.2),
      (swapSite L (shiftSite4D p.1 p.2.1.2), p.2.1.1), (swapSite L p.1, p.2.1.2)} :
        Finset (Link4D (boxFull4D L)))
    rw [swapSite_shift, swapSite_shift]
    rfl
  proj_tau := fun p ↦ Prod.ext (redSite_swap L p.1) rfl
  fib := fun p p' h ↦ by
    have h1 : redSite L p.1 = redSite L p'.1 :=
      (congrArg Prod.fst h : (redPlaq L p).1 = (redPlaq L p').1)
    have h2 : p.2 = p'.2 := (congrArg Prod.snd h : (redPlaq L p).2 = (redPlaq L p').2)
    rcases eq_or_eq_swapSite_of_redSite_eq L h1 with k | k
    · exact Or.inl (Prod.ext k h2.symm)
    · exact Or.inr (Prod.ext k h2.symm)
  sur := fun q ↦ by
    obtain ⟨x, hx⟩ := redSite_surjective L q.1
    exact ⟨(x, q.2), Prod.ext hx rfl⟩

/-- The first coordinate of a shifted site is that of the site, or one more. -/
theorem shift_zero_eq {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    ∃ δ : ℤ, 0 ≤ δ ∧ δ ≤ 1 ∧ shiftSite4D x μ 0 = x 0 + (δ : ZMod (N 0)) := by
  unfold shiftSite4D
  by_cases h : μ = 0
  · subst h
    exact ⟨1, by norm_num, le_rfl, by rw [Function.update_self, Int.cast_one]⟩
  · exact ⟨0, le_rfl, by norm_num, by
      rw [Function.update_of_ne (Ne.symm h), Int.cast_zero, add_zero]⟩

/-- **The links of one plaquette lie in equal or neighbouring slabs.** -/
theorem near_of_mem_plaqLinks (p : Plaquette4D (boxFull4D L)) {a b : Link4D (boxFull4D L)}
    (ha : a ∈ plaqLinks p) (hb : b ∈ plaqLinks p) :
    Near (2 * L) (slabFull L a) (slabFull L b) := by
  have key : ∀ c ∈ plaqLinks p, ∃ δ : ℤ, 0 ≤ δ ∧ δ ≤ 1 ∧
      slabFull L c = slabFull L (p.1, p.2.1.1) + (δ : ZMod (2 * L)) := by
    intro c hc
    rw [mem_plaqLinks] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, by norm_num, by rw [Int.cast_zero, add_zero]⟩
    · obtain ⟨δ, h0, h1, hδ⟩ := shift_zero_eq p.1 p.2.1.1
      exact ⟨δ, h0, h1, hδ⟩
    · obtain ⟨δ, h0, h1, hδ⟩ := shift_zero_eq p.1 p.2.1.2
      exact ⟨δ, h0, h1, hδ⟩
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      rw [Int.cast_zero, add_zero]
      rfl
  obtain ⟨δa, ha0, ha1, hδa⟩ := key a ha
  obtain ⟨δb, hb0, hb1, hδb⟩ := key b hb
  refine ⟨δa - δb, by omega, by omega, ?_⟩
  rw [hδa, hδb]
  push_cast
  ring

end Plaquettes

/-! ## Section 5. The weights of the plaquettes and the totals of the sets of links -/

section Weights

/-- The weight of a plaquette: `exp (β s (U_p))`. -/
def plaqWeight (G : Type*) [Group G] {N : Fin 4 → ℕ} (s : G → ℝ) (β : ℝ) (p : Plaquette4D N)
    (U : Link4D N → G) : ℝ :=
  Real.exp (β * s (plaquetteHolonomy4D U p))

/-- **The weights of the plaquettes are local weights** on the links, for a continuous `s`. -/
theorem localWeights_plaq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    LocalWeights (plaqLinks (N := N)) (plaqWeight G (N := N) s β) where
  nonempty := fun p ↦ ⟨(p.1, p.2.1.1), (mem_plaqLinks p _).mpr (Or.inl rfl)⟩
  meas := fun p ↦ (Real.continuous_exp.comp
    (continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurable
  dep := fun p U U' hU ↦ by
    have h1 := hU (p.1, p.2.1.1) ((mem_plaqLinks p _).mpr (Or.inl rfl))
    have h2 := hU (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      ((mem_plaqLinks p _).mpr (Or.inr (Or.inl rfl)))
    have h3 := hU (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      ((mem_plaqLinks p _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have h4 := hU (p.1, p.2.1.2) ((mem_plaqLinks p _).mpr (Or.inr (Or.inr (Or.inr rfl))))
    change Real.exp (β * s (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹)) =
      Real.exp (β * s (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹))
    rw [h1, h2, h3, h4]
  pos := fun _ _ ↦ Real.exp_pos _
  bdd := fun p ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
    refine ⟨Real.exp (|β| * C), fun U ↦ Real.exp_le_exp.mpr ?_⟩
    have h1 : |s (plaquetteHolonomy4D U p)| ≤ C := by
      have h2 := hC (plaquetteHolonomy4D U p) (Set.mem_univ _)
      rwa [Real.norm_eq_abs] at h2
    calc β * s (plaquetteHolonomy4D U p) ≤ |β * s (plaquetteHolonomy4D U p)| := le_abs_self _
      _ = |β| * |s (plaquetteHolonomy4D U p)| := abs_mul _ _
      _ ≤ |β| * C := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)

/-- **The weight of a plaquette of the full box is the weight of its reduction at the vector
    that it reads.** -/
theorem plaqWeight_redPlaq (G : Type*) [Group G] (L : ℕ) (s : G → ℝ) (β : ℝ)
    (p : Plaquette4D (boxFull4D L))
    (U : Link4D (boxFull4D L) → G) (V : Link4D (boxHalf4D L) → G)
    (h : ∀ i ∈ plaqLinks p, V (redLink L i) = U i) :
    plaqWeight G s β p U = plaqWeight G s β (redPlaq L p) V := by
  have h1 : V (redSite L p.1, p.2.1.1) = U (p.1, p.2.1.1) :=
    h (p.1, p.2.1.1) ((mem_plaqLinks p _).mpr (Or.inl rfl))
  have h2 : V (shiftSite4D (redSite L p.1) p.2.1.1, p.2.1.2) =
      U (shiftSite4D p.1 p.2.1.1, p.2.1.2) := by
    rw [← redSite_shift]
    exact h (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      ((mem_plaqLinks p _).mpr (Or.inr (Or.inl rfl)))
  have h3 : V (shiftSite4D (redSite L p.1) p.2.1.2, p.2.1.1) =
      U (shiftSite4D p.1 p.2.1.2, p.2.1.1) := by
    rw [← redSite_shift]
    exact h (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      ((mem_plaqLinks p _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have h4 : V (redSite L p.1, p.2.1.2) = U (p.1, p.2.1.2) :=
    h (p.1, p.2.1.2) ((mem_plaqLinks p _).mpr (Or.inr (Or.inr (Or.inr rfl))))
  change Real.exp (β * s (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹)) =
    Real.exp (β * s (V (redSite L p.1, p.2.1.1) *
      V (shiftSite4D (redSite L p.1) p.2.1.1, p.2.1.2) *
      (V (shiftSite4D (redSite L p.1) p.2.1.2, p.2.1.1))⁻¹ * (V (redSite L p.1, p.2.1.2))⁻¹))
  rw [h1, h2, h3, h4]

/-- **The partition function is the integral of the product of the weights of the
    plaquettes.** -/
theorem wilsonPartition4D_eq_integral_prod (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β N =
      ∫ U, ∏ p : Plaquette4D N, plaqWeight G s β p U
        ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) := by
  unfold wilsonPartition4D linkHaar4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change Real.exp (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) =
    ∏ p : Plaquette4D N, Real.exp (β * s (plaquetteHolonomy4D U p))
  rw [Finset.mul_sum, Real.exp_sum]

/-- **THE COMPARISON OF THE TWO BOXES AS A SUM OVER THE SETS OF LINKS THAT DO NOT FIT INSIDE ONE
    WINDOW.** For a continuous `s`, every `β` and every `L > 0`: `swapDefect4D G s β L` is twice
    the sum of the connected coefficients of the totals of the half box over the sets of links
    that meet every slab, minus the sum of the connected coefficients of the totals of the full
    box over the sets of links outside the windows. -/
theorem swapDefect4D_eq_sum_conn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] :
    swapDefect4D G s β L =
      2 * ∑ X ∈ wrapSets L (slabHalf L),
          conn (setZ (probHaar G) plaqLinks (plaqWeight G (N := boxHalf4D L) s (max β 0))) X -
        ∑ Y ∈ Finset.univ \ windowSets L (slabFull L),
          conn (setZ (probHaar G) plaqLinks (plaqWeight G (N := boxFull4D L) s (max β 0))) Y := by
  have hL : 0 < L := NeZero.pos L
  have h := log_integral_cover_sub_two_mul_log_integral_base_eq (probHaar G) hL
    (slabCover_links L) (plaqCover_links L) (localWeights_plaq G hs (max β 0))
    (localWeights_plaq G hs (max β 0))
    (fun p U V hV ↦ plaqWeight_redPlaq G L s (max β 0) p U V hV)
    (fun p a ha b hb ↦ near_of_mem_plaqLinks L p ha hb)
  rw [← wilsonPartition4D_eq_integral_prod G s (max β 0) (boxFull4D L),
    ← wilsonPartition4D_eq_integral_prod G s (max β 0) (boxHalf4D L)] at h
  unfold swapDefect4D
  rw [dite_eq_left hL]
  change 2 * Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
    Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L)) = _
  linarith

/-- **THE BOUND OF THE COMPARISON OF THE TWO BOXES.** If the sums of the absolute values of the
    connected coefficients of the totals over the sets of at least `L` links through one link
    are at most `εh` in the half box and `εf` in the full box, then
    `|swapDefect4D G s β L| ≤ |links of the full box| εf + 2 |links of the half box| εh`. -/
theorem abs_swapDefect4D_le (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] {εh εf : ℝ}
    (hh : ∀ b : Link4D (boxHalf4D L),
      ∑ X ∈ (Finset.univ : Finset (Finset (Link4D (boxHalf4D L)))).filter
        (fun X ↦ b ∈ X ∧ L ≤ X.card),
        |conn (setZ (probHaar G) plaqLinks (plaqWeight G (N := boxHalf4D L) s (max β 0))) X| ≤
        εh)
    (hf : ∀ b : Link4D (boxFull4D L),
      ∑ Y ∈ (Finset.univ : Finset (Finset (Link4D (boxFull4D L)))).filter
        (fun Y ↦ b ∈ Y ∧ L ≤ Y.card),
        |conn (setZ (probHaar G) plaqLinks (plaqWeight G (N := boxFull4D L) s (max β 0))) Y| ≤
        εf) :
    |swapDefect4D G s β L| ≤
      (Fintype.card (Link4D (boxFull4D L)) : ℝ) * εf +
        2 * ((Fintype.card (Link4D (boxHalf4D L)) : ℝ) * εh) := by
  have hL : 0 < L := NeZero.pos L
  have h := abs_log_integral_cover_sub_two_mul_log_integral_base_le (probHaar G) hL
    (slabCover_links L) (plaqCover_links L) (localWeights_plaq G hs (max β 0))
    (localWeights_plaq G hs (max β 0))
    (fun p U V hV ↦ plaqWeight_redPlaq G L s (max β 0) p U V hV)
    (fun p a ha b hb ↦ near_of_mem_plaqLinks L p ha hb) hh hf
  rw [← wilsonPartition4D_eq_integral_prod G s (max β 0) (boxFull4D L),
    ← wilsonPartition4D_eq_integral_prod G s (max β 0) (boxHalf4D L)] at h
  unfold swapDefect4D
  rw [dite_eq_left hL]
  change |2 * Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
    Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L))| ≤ _
  rw [abs_sub_comm]
  exact h

end Weights

end

end Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D
