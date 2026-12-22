/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfAWordOfMutuallyFreeLinksUnderTheLawOfTheSliceOneLinkAtATime4D
import Aperanton.MeanOfATiltedLinkInEveryIrreducibleRepresentation4D
import Aperanton.Su2OneLinkSharpRow4D
import Aperanton.LayerBlockSplit4D

/-!
# The mean of a link of SU(2) on the slice at Wilson's weight is a level times a member

## What it binds
`spatW`, `sliceHaar3D`, `plaquetteHolonomy3D` (the law of the slice); `wilsonP` of
`Aperanton.LayerBlockSplit4D` and `charPlaq SU2Group su2FundRep` (Wilson's weight of SU(2), the
weight of the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`, root 1976); `starW`,
`starSet`, `condLink` of root 1978; `linkMean`, `ScaledUnitary`,
`norm_integral_wordProd_le_pow` of root 1979; `tiltLevel`, `tilted_link_mean` of root 1974;
`pr`, `qn`, `exists_polar` of `Aperanton.Su2OneLinkSharpRow4D`.

## The statement it supplies
The hypothesis of root 1979 on the one-link means, for SU(2) at Wilson's weight: on a slice of
even sides, given the other links, the weight of a link `x` is `exp (β r χ(x u))` with `u` a
member of SU(2) and `0 ≤ r ≤` the number of squares that hold the link; by Lemma V (root 1974)
the mean of the matrix of the link is `su2Level (β r)` times the matrix of `u⁻¹`. With it Lemma
F (b) of `hand_20261210b/d2_1221/PROOF.md` (section 2) holds for SU(2) in its second bound:
`su2_norm_integral_wordProd_le`.

## What it proves
* `exists_staple3D`: for a class function `s` with `s u⁻¹ = s u` and a square that holds the
  link `e`, the value of `s` at the holonomy of the square, as a function of the value `x` of
  the link, is `s (v x)` for a member `v`.
* `starW_wilsonP`, `su2_exists_link_tilt`: the weight of a link at Wilson's weight.
* `su2Level`, `su2_linkMean_eq`: the mean of the matrix of a link.
* `condLink_star`, `linkMean_conjTranspose`: the mean of the conjugate transpose.
* `su2_scaledUnitary_linkMean`: both means are scalars of size at most `u` times unitary
  matrices, for `u` a bound of `‖su2Level κ‖` on `0 ≤ κ ≤ β n`, `n` a bound of the number of
  squares that hold the link.
* `su2_norm_integral_wordProd_le`: the bound `u ^ r 2` for a word of `r` mutually free links.

## From which hypotheses
The sides of the slice are even; `β ≥ 0`; the slots of the word hold the defining
representation or its conjugate transpose; `n` bounds the number of squares that hold a link of
the word; `u` bounds `‖su2Level κ‖` on `0 ≤ κ ≤ β n`.

## The domain of the theorems
SU(2) with the defining representation; every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.LinkOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.MeanOfATiltedLink4D (tiltLevel tilted_link_mean)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_sum pr_smul qn qn_rho qn_sum_le qShape_rho
  exists_polar)
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)

noncomputable section

/-! ## Section 1. The staple of a square -/

section Staple

variable {M : Fin 3 → ℕ} {H : Type*} [Group H]

theorem class_comm' {s : H → ℝ} (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u) (a b : H) :
    s (a * b) = s (b * a) := by
  have h := hconj b (a * b)
  rw [show b * (a * b) * b⁻¹ = b * a by group] at h
  exact h.symm

theorem staple_case0 {s : H → ℝ} (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u) (a1 a2 a3 x : H) :
    s (x * a1 * a2⁻¹ * a3⁻¹) = s (a1 * a2⁻¹ * a3⁻¹ * x) := by
  have h := class_comm' hconj x (a1 * a2⁻¹ * a3⁻¹)
  rw [show x * a1 * a2⁻¹ * a3⁻¹ = x * (a1 * a2⁻¹ * a3⁻¹) by group]
  exact h

theorem staple_case1 {s : H → ℝ} (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u) (a0 a2 a3 x : H) :
    s (a0 * x * a2⁻¹ * a3⁻¹) = s (a2⁻¹ * a3⁻¹ * a0 * x) := by
  have h := class_comm' hconj (a0 * x) (a2⁻¹ * a3⁻¹)
  rw [show a0 * x * a2⁻¹ * a3⁻¹ = a0 * x * (a2⁻¹ * a3⁻¹) by group,
    show a2⁻¹ * a3⁻¹ * a0 * x = a2⁻¹ * a3⁻¹ * (a0 * x) by group]
  exact h

theorem staple_case2 {s : H → ℝ} (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u)
    (hinv : ∀ u : H, s u⁻¹ = s u) (a0 a1 a3 x : H) :
    s (a0 * a1 * x⁻¹ * a3⁻¹) = s (a1⁻¹ * a0⁻¹ * a3 * x) := by
  have h := class_comm' hconj (a3 * x) (a1⁻¹ * a0⁻¹)
  rw [← hinv (a0 * a1 * x⁻¹ * a3⁻¹),
    show (a0 * a1 * x⁻¹ * a3⁻¹)⁻¹ = a3 * x * (a1⁻¹ * a0⁻¹) by group,
    show a1⁻¹ * a0⁻¹ * a3 * x = a1⁻¹ * a0⁻¹ * (a3 * x) by group]
  exact h

theorem staple_case3 {s : H → ℝ} (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u)
    (hinv : ∀ u : H, s u⁻¹ = s u) (a0 a1 a2 x : H) :
    s (a0 * a1 * a2⁻¹ * x⁻¹) = s (a2 * a1⁻¹ * a0⁻¹ * x) := by
  have h := class_comm' hconj x (a2 * a1⁻¹ * a0⁻¹)
  rw [← hinv (a0 * a1 * a2⁻¹ * x⁻¹),
    show (a0 * a1 * a2⁻¹ * x⁻¹)⁻¹ = x * (a2 * a1⁻¹ * a0⁻¹) by group]
  exact h

/-- The four links of a square of a slice of even sides are different. -/
theorem plaqLinks3D_injective (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) :
    Function.Injective (plaqLinks3D p) := by
  intro i j hij
  exact linkColour_injective_on_plaquette hM p
    (show linkColour hM (plaqLinks3D p i) = linkColour hM (plaqLinks3D p j) by rw [hij])

/-- **The staple of a square.** For a class function `s` with `s u⁻¹ = s u` and a square that
holds the link `e`: the value of `s` at the holonomy of the square, as a function of the value
`x` of the link, is `s (v x)` for a member `v`. -/
theorem exists_staple3D (hM : ∀ a, 2 ∣ M a) {s : H → ℝ}
    (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u) (hinv : ∀ u : H, s u⁻¹ = s u)
    (V : Link3D M → H) {e : Link3D M} {p : Plaquette3D M} (hp : ∃ i, plaqLinks3D p i = e) :
    ∃ v : H, ∀ x : H, s (plaquetteHolonomy3D (Function.update V e x) p) = s (v * x) := by
  obtain ⟨i, hi⟩ := hp
  have hinj := plaqLinks3D_injective hM p
  have hne : ∀ j, j ≠ i → plaqLinks3D p j ≠ e := fun j hj h ↦ hj (hinj (h.trans hi.symm))
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> simp
  rcases h4 with rfl | rfl | rfl | rfl
  · subst hi
    refine ⟨V (plaqLinks3D p 1) * (V (plaqLinks3D p 2))⁻¹ * (V (plaqLinks3D p 3))⁻¹,
      fun x ↦ ?_⟩
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 1 (by decide)), Function.update_of_ne (hne 2 (by decide)),
      Function.update_of_ne (hne 3 (by decide))]
    exact staple_case0 hconj _ _ _ x
  · subst hi
    refine ⟨(V (plaqLinks3D p 2))⁻¹ * (V (plaqLinks3D p 3))⁻¹ * V (plaqLinks3D p 0),
      fun x ↦ ?_⟩
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 2 (by decide)),
      Function.update_of_ne (hne 3 (by decide))]
    exact staple_case1 hconj _ _ _ x
  · subst hi
    refine ⟨(V (plaqLinks3D p 1))⁻¹ * (V (plaqLinks3D p 0))⁻¹ * V (plaqLinks3D p 3),
      fun x ↦ ?_⟩
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 1 (by decide)),
      Function.update_of_ne (hne 3 (by decide))]
    exact staple_case2 hconj hinv _ _ _ x
  · subst hi
    refine ⟨V (plaqLinks3D p 2) * (V (plaqLinks3D p 1))⁻¹ * (V (plaqLinks3D p 0))⁻¹,
      fun x ↦ ?_⟩
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 1 (by decide)),
      Function.update_of_ne (hne 2 (by decide))]
    exact staple_case3 hconj hinv _ _ _ x

/-- The weight of a link at Wilson's weight. -/
theorem starW_wilsonP [∀ a, NeZero (M a)] (s : H → ℝ) (β : ℝ) (V : Link3D M → H)
    (e : Link3D M) :
    starW (wilsonP s β) V e =
      Real.exp (β * ∑ p ∈ starSet e, s (plaquetteHolonomy3D V p)) := by
  unfold starW
  rw [Finset.mul_sum, Real.exp_sum]

end Staple

/-! ## Section 2. The mean of the conjugate transpose -/

section Conj

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean over a link of the conjugate is the conjugate of the mean. -/
theorem condLink_star (w : Plane4 → G → ℝ) (e : Link3D M) (X : (Link3D M → G) → ℂ)
    (V : Link3D M → G) :
    condLink G w e (fun V ↦ star (X V)) V = star (condLink G w e X V) := by
  unfold condLink
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (starRingEnd ℂ) (X (Function.update V e x)) *
      ((starW w (Function.update V e x) e : ℝ) : ℂ) =
    (starRingEnd ℂ) (X (Function.update V e x) *
      ((starW w (Function.update V e x) e : ℝ) : ℂ))
  rw [map_mul, Complex.conj_ofReal]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of the conjugate transpose of the matrix of a link is the conjugate transpose of
the mean. -/
theorem linkMean_conjTranspose (w : Plane4 → G → ℝ) (ρ : G → Matrix (Fin d) (Fin d) ℂ)
    (e : Link3D M) (V : Link3D M → G) :
    linkMean G w (fun g ↦ (ρ g)ᴴ) e V = (linkMean G w ρ e V)ᴴ := by
  ext i j
  change condLink G w e (fun V ↦ star (ρ (V e) j i)) V =
    star (condLink G w e (fun V ↦ ρ (V e) j i) V)
  exact condLink_star G w e _ V

end Conj

/-! ## Section 3. The link of SU(2) at Wilson's weight -/

section SU2

local notation "χ" => charPlaq SU2Group su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The level of the weight `exp (κ χ)` of SU(2) in the defining representation. -/
def su2Level (κ : ℝ) : ℂ :=
  tiltLevel su2FundRep (fun g : SU2Group ↦ Real.exp (κ * χ g))

/-- **The weight of a link of SU(2) at Wilson's weight**, the other links given, is
`exp (β r χ(x u))` with `u` a member and `0 ≤ r ≤` the number of squares that hold the link. -/
theorem su2_exists_link_tilt (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ (starSet e).card ∧
      ∀ x : SU2Group, starW (wilsonP χ β) (Function.update V e x) e =
        Real.exp (β * r * χ (x * u)) := by
  have hconj : ∀ h u : SU2Group, χ (h * u * h⁻¹) = χ u := fun h u ↦
    charPlaq_conj SU2Group su2FundRep h u
  have hinv : ∀ u : SU2Group, χ u⁻¹ = χ u := fun u ↦ charPlaq_inv SU2Group su2FundRep u
  have hex : ∀ p ∈ starSet e, ∃ v : SU2Group, ∀ x : SU2Group,
      χ (plaquetteHolonomy3D (Function.update V e x) p) = χ (v * x) :=
    fun p hp ↦ exists_staple3D hM hconj hinv V (mem_starSet.mp hp)
  choose! v hv using hex
  have hQ : QShape (∑ p ∈ starSet e, su2FundRep.ρ (v p)) :=
    qShape_sum _ _ fun p _ ↦ qShape_rho (v p)
  obtain ⟨r, u, hr, hr2, hMu⟩ := exists_polar hQ
  refine ⟨r, u, hr, ?_, fun x ↦ ?_⟩
  · have h1 : qn (∑ p ∈ starSet e, su2FundRep.ρ (v p)) ≤
        ((starSet e).card : ℝ) * ∑ p ∈ starSet e, qn (su2FundRep.ρ (v p)) := qn_sum_le _ _
    have h2 : ∑ p ∈ starSet e, qn (su2FundRep.ρ (v p)) = ((starSet e).card : ℝ) := by
      simp only [qn_rho, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, ← hr2] at h1
    have hc : (0 : ℝ) ≤ ((starSet e).card : ℝ) := Nat.cast_nonneg _
    by_contra hlt
    have hlt' := not_le.mp hlt
    have h3 : 0 < (r - (starSet e).card) * (r + (starSet e).card) :=
      mul_pos (sub_pos.mpr hlt') (by linarith)
    nlinarith [h3]
  · rw [starW_wilsonP]
    have hsum : ∑ p ∈ starSet e, χ (plaquetteHolonomy3D (Function.update V e x) p) =
        r * χ (x * u) := by
      calc ∑ p ∈ starSet e, χ (plaquetteHolonomy3D (Function.update V e x) p)
          = ∑ p ∈ starSet e, pr (su2FundRep.ρ (v p)) x :=
            Finset.sum_congr rfl fun p hp ↦ by rw [hv p hp x, pr_rho]
        _ = pr (∑ p ∈ starSet e, su2FundRep.ρ (v p)) x := (pr_sum _ _ x).symm
        _ = r * χ (u * x) := by rw [hMu, pr_smul, pr_rho]
        _ = r * χ (x * u) := by rw [class_comm' hconj u x]
    rw [hsum, mul_assoc]

/-- **The mean of the matrix of a link of SU(2) at Wilson's weight** is the level at
`κ = β r` times the matrix of a member, with `0 ≤ κ ≤ β` times the number of squares that hold
the link. -/
theorem su2_linkMean_eq (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ (κ : ℝ) (u : SU2Group), 0 ≤ κ ∧ κ ≤ β * (starSet e).card ∧
      linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V = su2Level κ • su2FundRep.ρ u⁻¹ := by
  obtain ⟨r, u, hr, hrc, hstar⟩ := su2_exists_link_tilt hM β e V
  refine ⟨β * r, u, mul_nonneg hβ hr, mul_le_mul_of_nonneg_left hrc hβ, ?_⟩
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hfc : Continuous fun g : SU2Group ↦ Real.exp (β * r * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul hχc)
  have hfclass : ∀ h g : SU2Group,
      Real.exp (β * r * χ (h * g * h⁻¹)) = Real.exp (β * r * χ g) := fun h g ↦ by
    rw [charPlaq_conj SU2Group su2FundRep h g]
  have hfpos : 0 < ∫ g, Real.exp (β * r * χ g) ∂(probHaar SU2Group) := by
    refine (integral_pos_iff_support_of_nonneg (fun g ↦ (Real.exp_pos _).le)
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
    have hsupp : Function.support (fun g : SU2Group ↦ Real.exp (β * r * χ g)) = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ (Real.exp_pos _).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  ext i j
  have key := tilted_link_mean (by norm_num : 0 < 2) su2FundRep
    su2FundRep_isSubspaceIrreducible.toIsSchurIrreducible hfc hfclass hfpos.ne' u 1 1 i j
  simp only [Matrix.one_mul, Matrix.mul_one] at key
  change condLink SU2Group (wilsonP χ β) e (fun V ↦ su2FundRep.ρ (V e) i j) V =
    (su2Level (β * r) • su2FundRep.ρ u⁻¹) i j
  unfold condLink linkTotal
  simp only [Function.update_self, hstar]
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold su2Level
  rw [← key]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact mul_comm _ _

/-- **The one-link means of SU(2) at Wilson's weight are scalars times unitary matrices.**
For `n` a bound of the number of squares that hold the link and `u` a bound of
`‖su2Level κ‖` on `0 ≤ κ ≤ β n`. -/
theorem su2_scaledUnitary_linkMean (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (e : Link3D M)
    (V : Link3D M → SU2Group) {n : ℕ} (hn : (starSet e).card ≤ n) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ β * n → ‖su2Level κ‖ ≤ u) :
    ScaledUnitary u (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V) ∧
      ScaledUnitary u
        (linkMean SU2Group (wilsonP χ β) (fun g ↦ (su2FundRep.ρ g)ᴴ) e V) := by
  obtain ⟨κ, g, hκ0, hκ, hmean⟩ := su2_linkMean_eq hM hβ e V
  have hκn : κ ≤ β * n :=
    le_trans hκ (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hβ)
  refine ⟨⟨su2Level κ, su2FundRep.ρ g⁻¹, su2FundRep.ρ_unitary g⁻¹, hu κ hκ0 hκn, hmean⟩,
    ⟨star (su2Level κ), (su2FundRep.ρ g⁻¹)ᴴ, ?_, ?_, ?_⟩⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact su2FundRep.ρ_conjTranspose_mul g⁻¹
  · rw [norm_star]
    exact hu κ hκ0 hκn
  · rw [linkMean_conjTranspose, hmean, Matrix.conjTranspose_smul]

/-- **Lemma F (b) for SU(2), the bound.** On a slice of even sides at Wilson's weight with
`β ≥ 0`: for a word of `r` different links of a mutually free set `T`, each slot the defining
representation or its conjugate transpose, with `A` and the matrices between the links unitary
and, with `Φ`, free of the links of `T`: the integral of `tr (A word) Φ` against the weight of
the slice is at most `u ^ r 2` times the integral of `‖Φ‖` against the weight. -/
theorem su2_norm_integral_wordProd_le (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {Φ : (Link3D M → SU2Group) → ℂ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V)
    (l : List (Slot SU2Group M 2)) (hnd : (l.map Prod.fst).Nodup)
    (hl : SlotsOver SU2Group T l)
    (hρ : ∀ s ∈ l, s.2.1 = su2FundRep.ρ ∨ s.2.1 = fun g ↦ (su2FundRep.ρ g)ᴴ)
    {A : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ} (hA : MatCont A)
    (hAf : MatFree T A) (hAu : ∀ V : Link3D M → SU2Group, A V * (A V)ᴴ = 1)
    (hW : ∀ s ∈ l, ∀ V : Link3D M → SU2Group, s.2.2 V * (s.2.2 V)ᴴ = 1)
    {n : ℕ} (hn : ∀ s ∈ l, (starSet s.1).card ≤ n) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ β * n → ‖su2Level κ‖ ≤ u) :
    ‖∫ V, (A V * wordProd SU2Group l V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ l.length * ((2 : ℕ) : ℝ) *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  norm_integral_wordProd_le_pow SU2Group hM
    (fun _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)))
    (fun _ _ ↦ Real.exp_pos _) hT hΦc hΦ l hnd hl hA hAf hAu
    (fun s hs V ↦ by
      rcases hρ s hs with h | h
      · rw [h]
        exact (su2_scaledUnitary_linkMean hM hβ s.1 V (hn s hs) hu).1
      · rw [h]
        exact (su2_scaledUnitary_linkMean hM hβ s.1 V (hn s hs) hu).2)
    hW

end SU2

end

end Aperanton.LinkOfSU2OnTheSlice4D
