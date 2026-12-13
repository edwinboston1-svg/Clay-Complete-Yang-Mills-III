/-
  Aperanton/PlaquetteSliceCumulant4D.lean -- the average of the plaquette field of Wilson's SU(2)
  theory over a set of plaquettes, in particular over a time slice, at `β = 0`: its fourth cumulant
  is exactly `-1/n³`.

  The field at the plaquette `p` is `charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)`, the
  expectation is the tree's `ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N`.  For a finite
  set `S` of `n` plaquettes the averaged field is `Y = n⁻¹ ∑_{p ∈ S} X_p`.

    1. `su2_plaquette_average_fourth_cumulant_beta_zero`: on a box with all sides `≥ 3`, for ANY
       nonempty `S`, `E₀[(Y - E₀ Y)⁴] - 3 (E₀[(Y - E₀ Y)²])² = -1/n³`
       (`..._neg`: it is negative).  `su2_plaquette_average_variance_beta_zero`: the variance is
       `1/n` (all sides `≥ 2`).
    2. `su2_slice_average_fourth_cumulant_beta_zero`, `..._neg`, `..._explicit`: the same for
       `slicePlaquettes N t`, the spatial plaquettes of the time slice `t`, whose number is
       `3 N₁ N₂ N₃` (`card_slicePlaquettes`): the cumulant is `-1/(3 N₁ N₂ N₃)³`.
    3. `su2_plaquette_average_fourth_cumulant_neg_near_zero`: for each box and each `S` there is
       `β₀ > 0` with a negative cumulant for `|β| < β₀`.  This `β₀` comes from continuity in `β`
       (`continuous_ymExpect4D_param`, `continuous_fourthCumulant`): it depends on the box, it is
       not explicit, and nothing here bounds it from below as the box grows.

  How.  At `β = 0` the measure is the product Haar measure.
    * Geometry (Sections 1-2): a plaquette containing a link `(z, ρ)` lies in a plane `{ρ, σ}` and
      is based at `z` or `z - e_σ`; the first or the fourth link of a plaquette is not in a second
      plaquette (`first_or_fourth_not_linkIn`, sides `≥ 2`); two distinct plaquettes share at most
      one link (`linkIn_unique_of_ne`, sides `≥ 3`); hence a plaquette keeps a link that three
      other plaquettes do not have (`exists_link_only_in_first`).
    * A free first or fourth link makes a plaquette independent of what does not feel that link
      (`integral_plaquette_mul_of_link`, `integral_two_plaquettes`, every compact group).
    * The central element `-1` of SU(2) on one link flips the sign of exactly the plaquette fields
      through that link (`plaqField_linkMul_su2NegOne`), so a product of plaquette fields with a
      link in an odd number of its plaquettes has integral zero.
    * `twoPoint_eq`: `∫ X_a X_b = δ_{ab}`.  `fourPoint_eq`:
      `∫ X_a X_b X_c X_d = δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc} - δ_{ab} δ_{bc} δ_{cd}`.
      Summed over `S⁴`: `3 n² - n`.

  Serves: `DOCS/III-PLAQUETTE-SLICE-CUMULANT-4D-THE-SLICE-AVERAGE-OF-THE-PLAQUETTE-FIELD-AT-BETA-ZERO.md`
  (lane A13, 2026-11-15; item 3 of the lane's brief).
  Honest scope boundary.
    * The exact statement is at `β = 0` only.  A negative cumulant of the slice average on an
      interval of couplings that does not depend on the box is NOT proved: the quantity is of
      size `1/n³`, and the one-plaquette comparison of `PlaquetteFourthCumulant4D` cannot see it.
    * All sides `≥ 3` is used: on a side of length two, two distinct plaquettes can share two
      links and four plaquettes can close into a torus.
    * The normalised cumulant `κ₄ / Var² = -1/n` tends to `0` as the slice grows: at `β = 0` the
      slice average is Gaussian in the limit of a large slice.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.PlaquetteFourthCumulant4D

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.PlaquetteSliceCumulant4D

open Filter Set Topology MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.PlaquetteFourthCumulant4D

noncomputable section

/-! ## Section 1. Backward shifts -/

lemma shiftSite4D_unshiftSite4D {N : Fin 4 → ℕ} (z : Site4D N) (σ : Fin 4) :
    shiftSite4D (unshiftSite4D z σ) σ = z := by
  unfold shiftSite4D unshiftSite4D
  rw [Function.update_self, Function.update_idem, sub_add_cancel, Function.update_eq_self]

lemma unshiftSite4D_injective {N : Fin 4 → ℕ} {z z' : Site4D N} {σ : Fin 4}
    (h : unshiftSite4D z σ = unshiftSite4D z' σ) : z = z' := by
  have h1 := congrArg (fun w ↦ shiftSite4D w σ) h
  simpa only [shiftSite4D_unshiftSite4D] using h1

lemma unshiftSite4D_ne_self {N : Fin 4 → ℕ} (z : Site4D N) (σ : Fin 4) (hσ : 1 < N σ) :
    unshiftSite4D z σ ≠ z := by
  intro h
  have h1 := shiftSite4D_unshiftSite4D z σ
  rw [h] at h1
  exact shiftSite4D_ne_self z σ hσ h1

/-- Backward shifts in two directions agree only if the directions agree. -/
lemma unshiftSite4D_eq_unshiftSite4D {N : Fin 4 → ℕ} (z : Site4D N) {σ τ : Fin 4}
    (hσ : 1 < N σ) (h : unshiftSite4D z σ = unshiftSite4D z τ) : σ = τ := by
  by_contra hne
  have h1 := congrFun h σ
  simp only [unshiftSite4D, Function.update_self, Function.update_of_ne hne] at h1
  have : Fact (1 < N σ) := ⟨hσ⟩
  exact one_ne_zero (sub_eq_self.mp h1)

/-- Two backward shifts never return to the start when all sides are at least three. -/
lemma unshiftSite4D_unshiftSite4D_ne {N : Fin 4 → ℕ} (z : Site4D N) (σ τ : Fin 4)
    (hN : ∀ μ : Fin 4, 3 ≤ N μ) : unshiftSite4D (unshiftSite4D z σ) τ ≠ z := by
  intro h
  have h1 := congrFun h τ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [unshiftSite4D, Function.update_self] at h1
    have h2 : (2 : ZMod (N σ)) = 0 := by
      have e : z σ - 1 - 1 = z σ - 2 := by ring
      rw [e] at h1
      exact sub_eq_self.mp h1
    have h3 : ((2 : ℕ) : ZMod (N σ)) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have h4 := Nat.le_of_dvd (by norm_num) h3
    have h5 := hN σ
    omega
  · simp only [unshiftSite4D, Function.update_self] at h1
    rw [Function.update_of_ne (Ne.symm hστ)] at h1
    have : Fact (1 < N τ) := ⟨by have := hN τ; omega⟩
    exact one_ne_zero (sub_eq_self.mp h1)

/-! ## Section 2. The links of a plaquette -/

/-- The link `ℓ` is one of the four links of the plaquette `q`. -/
def LinkIn {N : Fin 4 → ℕ} (ℓ : Link4D N) (q : Plaquette4D N) : Prop :=
  (q.1, q.2.1.1) = ℓ ∨ (shiftSite4D q.1 q.2.1.1, q.2.1.2) = ℓ ∨
    (shiftSite4D q.1 q.2.1.2, q.2.1.1) = ℓ ∨ (q.1, q.2.1.2) = ℓ

lemma linkIn_first {N : Fin 4 → ℕ} (q : Plaquette4D N) : LinkIn (q.1, q.2.1.1) q := Or.inl rfl

lemma linkIn_second {N : Fin 4 → ℕ} (q : Plaquette4D N) :
    LinkIn (shiftSite4D q.1 q.2.1.1, q.2.1.2) q := Or.inr (Or.inl rfl)

lemma linkIn_third {N : Fin 4 → ℕ} (q : Plaquette4D N) :
    LinkIn (shiftSite4D q.1 q.2.1.2, q.2.1.1) q := Or.inr (Or.inr (Or.inl rfl))

lemma linkIn_fourth {N : Fin 4 → ℕ} (q : Plaquette4D N) : LinkIn (q.1, q.2.1.2) q :=
  Or.inr (Or.inr (Or.inr rfl))

/-- A plaquette containing the link `(z, ρ)` lies in a plane `{ρ, σ}` and is based at `z` or at
    `z - e_σ`. -/
lemma linkIn_cases {N : Fin 4 → ℕ} {z : Site4D N} {ρ : Fin 4} {q : Plaquette4D N}
    (h : LinkIn (z, ρ) q) :
    ∃ (σ : Fin 4) (hσ : σ ≠ ρ), q.2 = planeOf ρ σ hσ ∧
      (q.1 = z ∨ q.1 = unshiftSite4D z σ) := by
  obtain ⟨⟨⟨σ, hσ⟩, f⟩, rfl⟩ := exists_plaqThrough_eq (z, ρ) q h
  refine ⟨σ, hσ, rfl, ?_⟩
  cases f
  · left
    rfl
  · right
    rfl

/-- Two planes `{μ, σ}` and `{ν, τ}` agree only as `μ = ν, σ = τ` or `μ = τ, σ = ν`. -/
lemma planeOf_eq {μ σ ν τ : Fin 4} {hσ : σ ≠ μ} {hτ : τ ≠ ν}
    (h : planeOf μ σ hσ = planeOf ν τ hτ) : (μ = ν ∧ σ = τ) ∨ (μ = τ ∧ σ = ν) := by
  unfold planeOf at h
  split_ifs at h with h1 h2 h2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Or.inl h
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Or.inr h
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨h.2, h.1⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2, h.1⟩

/-- **The first or the fourth link of a plaquette is not in a second plaquette** (all sides at
    least two). -/
lemma first_or_fourth_not_linkIn {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    {a b : Plaquette4D N} (hab : a ≠ b) :
    ¬ LinkIn (a.1, a.2.1.1) b ∨ ¬ LinkIn (a.1, a.2.1.2) b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h4⟩ := hcon
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := a
  have hlt' : μ < ν := hlt
  obtain ⟨σ, hσ, hp1, hs1⟩ := linkIn_cases h1
  obtain ⟨τ, hτ, hp4, hs4⟩ := linkIn_cases h4
  rcases planeOf_eq (hp1.symm.trans hp4) with ⟨h, -⟩ | ⟨hμτ, hσν⟩
  · exact absurd h (ne_of_lt hlt')
  · have hplane : b.2 = ⟨(μ, ν), hlt⟩ := by
      rw [hp1]
      subst hσν
      exact planeOf_of_lt hlt'
    rw [hσν] at hs1
    rw [← hμτ] at hs4
    apply hab
    rcases hs1 with h | h
    · exact Prod.ext h.symm hplane.symm
    · rcases hs4 with h' | h'
      · exact Prod.ext h'.symm hplane.symm
      · exact absurd (unshiftSite4D_eq_unshiftSite4D x (hN ν) (h.symm.trans h')) (ne_of_gt hlt')

/-- A plaquette has a link that a second plaquette does not have (all sides at least two). -/
lemma exists_linkIn_not_linkIn {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    {a b : Plaquette4D N} (hab : a ≠ b) : ∃ ℓ, LinkIn ℓ a ∧ ¬ LinkIn ℓ b := by
  rcases first_or_fourth_not_linkIn hN hab with h | h
  · exact ⟨_, linkIn_first a, h⟩
  · exact ⟨_, linkIn_fourth a, h⟩

/-- **Two distinct plaquettes share at most one link** (all sides at least three). -/
lemma linkIn_unique_of_ne {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 3 ≤ N μ) {a b : Plaquette4D N}
    (hab : a ≠ b) {ℓ ℓ' : Link4D N} (ha : LinkIn ℓ a) (ha' : LinkIn ℓ' a) (hb : LinkIn ℓ b)
    (hb' : LinkIn ℓ' b) : ℓ = ℓ' := by
  have hN2 : ∀ μ : Fin 4, 1 < N μ := fun μ ↦ by have := hN μ; omega
  by_contra hne
  obtain ⟨z, ρ⟩ := ℓ
  obtain ⟨z', ρ'⟩ := ℓ'
  obtain ⟨σ, hσ, hpa, hsa⟩ := linkIn_cases ha
  obtain ⟨σ', hσ', hpa', hsa'⟩ := linkIn_cases ha'
  obtain ⟨τ, hτ, hpb, hsb⟩ := linkIn_cases hb
  obtain ⟨τ', hτ', hpb', hsb'⟩ := linkIn_cases hb'
  have e1 := planeOf_eq (hpa.symm.trans hpa')
  have e2 := planeOf_eq (hpb.symm.trans hpb')
  by_cases hρ : ρ = ρ'
  · -- parallel links
    have hσσ' : σ = σ' := by
      rcases e1 with ⟨-, h⟩ | ⟨-, h2⟩
      · exact h
      · exact absurd (h2.trans hρ.symm) hσ
    have hττ' : τ = τ' := by
      rcases e2 with ⟨-, h⟩ | ⟨-, h2⟩
      · exact h
      · exact absurd (h2.trans hρ.symm) hτ
    have hzz' : z ≠ z' := fun h ↦ hne (Prod.ext h hρ)
    rw [← hσσ'] at hsa'
    rw [← hττ'] at hsb'
    have hA : (a.1 = z ∧ z = unshiftSite4D z' σ) ∨ (a.1 = z' ∧ z' = unshiftSite4D z σ) := by
      rcases hsa with h | h <;> rcases hsa' with h' | h'
      · exact absurd (h.symm.trans h') hzz'
      · exact Or.inl ⟨h, h.symm.trans h'⟩
      · exact Or.inr ⟨h', h'.symm.trans h⟩
      · exact absurd (unshiftSite4D_injective (h.symm.trans h')) hzz'
    have hB : (b.1 = z ∧ z = unshiftSite4D z' τ) ∨ (b.1 = z' ∧ z' = unshiftSite4D z τ) := by
      rcases hsb with h | h <;> rcases hsb' with h' | h'
      · exact absurd (h.symm.trans h') hzz'
      · exact Or.inl ⟨h, h.symm.trans h'⟩
      · exact Or.inr ⟨h', h'.symm.trans h⟩
      · exact absurd (unshiftSite4D_injective (h.symm.trans h')) hzz'
    rcases hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;> rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩
    · have hστ : σ = τ := unshiftSite4D_eq_unshiftSite4D z' (hN2 σ) (hA2.symm.trans hB2)
      apply hab
      refine Prod.ext (hA1.trans hB1.symm) ?_
      rw [hpa, hpb]
      subst hστ
      rfl
    · rw [hB2] at hA2
      exact unshiftSite4D_unshiftSite4D_ne z τ σ hN hA2.symm
    · rw [hB2] at hA2
      exact unshiftSite4D_unshiftSite4D_ne z' τ σ hN hA2.symm
    · have hστ : σ = τ := unshiftSite4D_eq_unshiftSite4D z (hN2 σ) (hA2.symm.trans hB2)
      apply hab
      refine Prod.ext (hA1.trans hB1.symm) ?_
      rw [hpa, hpb]
      subst hστ
      rfl
  · -- links in two different directions
    have h1 : ρ = σ' ∧ σ = ρ' := by
      rcases e1 with ⟨h, -⟩ | h
      · exact absurd h hρ
      · exact h
    have h2 : ρ = τ' ∧ τ = ρ' := by
      rcases e2 with ⟨h, -⟩ | h
      · exact absurd h hρ
      · exact h
    have hplane : a.2 = b.2 := by
      rw [hpa, hpb]
      have hστ : σ = τ := h1.2.trans h2.2.symm
      subst hστ
      rfl
    have hsite : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h hplane)
    rw [h1.2] at hsa
    rw [← h1.1] at hsa'
    rw [h2.2] at hsb
    rw [← h2.1] at hsb'
    rcases hsa with ha1 | ha1 <;> rcases hsb with hb1 | hb1
    · exact hsite (ha1.trans hb1.symm)
    · rcases hsa' with ha2 | ha2 <;> rcases hsb' with hb2 | hb2
      · exact hsite (ha2.trans hb2.symm)
      · have hzz : z = z' := ha1.symm.trans ha2
        rw [← hzz] at hb2
        exact hρ (unshiftSite4D_eq_unshiftSite4D z (hN2 ρ) (hb2.symm.trans hb1))
      · have hz' : z' = unshiftSite4D z ρ' := hb2.symm.trans hb1
        have hz : z = unshiftSite4D z' ρ := ha1.symm.trans ha2
        rw [hz'] at hz
        exact unshiftSite4D_unshiftSite4D_ne z ρ' ρ hN hz.symm
      · exact hsite (ha2.trans hb2.symm)
    · rcases hsa' with ha2 | ha2 <;> rcases hsb' with hb2 | hb2
      · exact hsite (ha2.trans hb2.symm)
      · have hz' : z' = unshiftSite4D z ρ' := ha2.symm.trans ha1
        have hz : z = unshiftSite4D z' ρ := hb1.symm.trans hb2
        rw [hz'] at hz
        exact unshiftSite4D_unshiftSite4D_ne z ρ' ρ hN hz.symm
      · have hzz : z = z' := hb1.symm.trans hb2
        rw [← hzz] at ha2
        exact hρ (unshiftSite4D_eq_unshiftSite4D z (hN2 ρ) (ha2.symm.trans ha1))
      · exact hsite (ha2.trans hb2.symm)
    · exact hsite (ha1.trans hb1.symm)

/-- **Among three other plaquettes, a plaquette keeps a link of its own** (all sides at least
    three): each of the others contains at most one of its four links. -/
lemma exists_link_only_in_first {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    {a b c d : Plaquette4D N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∃ ℓ, LinkIn ℓ a ∧ ¬ LinkIn ℓ b ∧ ¬ LinkIn ℓ c ∧ ¬ LinkIn ℓ d := by
  have hN2 : ∀ μ : Fin 4, 1 < N μ := fun μ ↦ by have := hN μ; omega
  by_contra hcon
  push Not at hcon
  have key : ∀ ℓ, LinkIn ℓ a → LinkIn ℓ b ∨ LinkIn ℓ c ∨ LinkIn ℓ d := fun ℓ hℓ ↦ by
    by_contra h
    push Not at h
    exact h.2.2 (hcon ℓ hℓ h.1 h.2.1)
  have hne : a.2.1.1 ≠ a.2.1.2 := ne_of_lt a.2.2
  have hs1 : shiftSite4D a.1 a.2.1.1 ≠ a.1 := shiftSite4D_ne_self a.1 a.2.1.1 (hN2 _)
  have hs2 : shiftSite4D a.1 a.2.1.2 ≠ a.1 := shiftSite4D_ne_self a.1 a.2.1.2 (hN2 _)
  have d12 : ((a.1, a.2.1.1) : Link4D N) ≠ (shiftSite4D a.1 a.2.1.1, a.2.1.2) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2
  have d13 : ((a.1, a.2.1.1) : Link4D N) ≠ (shiftSite4D a.1 a.2.1.2, a.2.1.1) :=
    fun h ↦ hs2 (Prod.ext_iff.mp h).1.symm
  have d14 : ((a.1, a.2.1.1) : Link4D N) ≠ (a.1, a.2.1.2) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2
  have d23 : ((shiftSite4D a.1 a.2.1.1, a.2.1.2) : Link4D N) ≠
      (shiftSite4D a.1 a.2.1.2, a.2.1.1) := fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have d24 : ((shiftSite4D a.1 a.2.1.1, a.2.1.2) : Link4D N) ≠ (a.1, a.2.1.2) :=
    fun h ↦ hs1 (Prod.ext_iff.mp h).1
  have d34 : ((shiftSite4D a.1 a.2.1.2, a.2.1.1) : Link4D N) ≠ (a.1, a.2.1.2) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2
  have l1 := linkIn_first a
  have l2 := linkIn_second a
  have l3 := linkIn_third a
  have l4 := linkIn_fourth a
  have h1 := key _ l1
  have h2 := key _ l2
  have h3 := key _ l3
  have h4 := key _ l4
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    first
    | exact d12 (linkIn_unique_of_ne hN hab l1 l2 h1 h2)
    | exact d12 (linkIn_unique_of_ne hN hac l1 l2 h1 h2)
    | exact d12 (linkIn_unique_of_ne hN had l1 l2 h1 h2)
    | exact d13 (linkIn_unique_of_ne hN hab l1 l3 h1 h3)
    | exact d13 (linkIn_unique_of_ne hN hac l1 l3 h1 h3)
    | exact d13 (linkIn_unique_of_ne hN had l1 l3 h1 h3)
    | exact d14 (linkIn_unique_of_ne hN hab l1 l4 h1 h4)
    | exact d14 (linkIn_unique_of_ne hN hac l1 l4 h1 h4)
    | exact d14 (linkIn_unique_of_ne hN had l1 l4 h1 h4)
    | exact d23 (linkIn_unique_of_ne hN hab l2 l3 h2 h3)
    | exact d23 (linkIn_unique_of_ne hN hac l2 l3 h2 h3)
    | exact d23 (linkIn_unique_of_ne hN had l2 l3 h2 h3)
    | exact d24 (linkIn_unique_of_ne hN hab l2 l4 h2 h4)
    | exact d24 (linkIn_unique_of_ne hN hac l2 l4 h2 h4)
    | exact d24 (linkIn_unique_of_ne hN had l2 l4 h2 h4)
    | exact d34 (linkIn_unique_of_ne hN hab l3 l4 h3 h4)
    | exact d34 (linkIn_unique_of_ne hN hac l3 l4 h3 h4)
    | exact d34 (linkIn_unique_of_ne hN had l3 l4 h3 h4)

/-! ## Section 3. Translating a link by a central involution, or the fourth link -/

section GroupHolonomy

variable {G : Type*} [Group G]

lemma central_pos2 {z : G} (hz : ∀ g : G, z * g = g * z) (u1 u2 u3 u4 : G) :
    u1 * (z * u2) * u3⁻¹ * u4⁻¹ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := by
  calc u1 * (z * u2) * u3⁻¹ * u4⁻¹ = u1 * z * u2 * u3⁻¹ * u4⁻¹ := by group
    _ = z * u1 * u2 * u3⁻¹ * u4⁻¹ := by rw [← hz u1]
    _ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := by group

lemma central_pos3 {z : G} (hz : ∀ g : G, z * g = g * z) (hzinv : z⁻¹ = z) (u1 u2 u3 u4 : G) :
    u1 * u2 * (z * u3)⁻¹ * u4⁻¹ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := by
  calc u1 * u2 * (z * u3)⁻¹ * u4⁻¹ = u1 * u2 * u3⁻¹ * z⁻¹ * u4⁻¹ := by group
    _ = u1 * u2 * u3⁻¹ * z * u4⁻¹ := by rw [hzinv]
    _ = z * (u1 * u2 * u3⁻¹) * u4⁻¹ := by rw [hz (u1 * u2 * u3⁻¹)]
    _ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := by group

lemma central_pos4 {z : G} (hz : ∀ g : G, z * g = g * z) (hzinv : z⁻¹ = z) (u1 u2 u3 u4 : G) :
    u1 * u2 * u3⁻¹ * (z * u4)⁻¹ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := by
  calc u1 * u2 * u3⁻¹ * (z * u4)⁻¹ = u1 * u2 * u3⁻¹ * u4⁻¹ * z⁻¹ := by group
    _ = u1 * u2 * u3⁻¹ * u4⁻¹ * z := by rw [hzinv]
    _ = z * (u1 * u2 * u3⁻¹ * u4⁻¹) := (hz _).symm

/-- **A central involution on one link.**  Translating a link by a central element `z` with
    `z * z = 1` multiplies by `z` the holonomy of every plaquette that contains the link. -/
lemma plaquetteHolonomy4D_linkMul_central {N : Fin 4 → ℕ} {z : G}
    (hz : ∀ g : G, z * g = g * z) (hz2 : z * z = 1) (ℓ : Link4D N) (U : Link4D N → G)
    (q : Plaquette4D N) (h1 : 1 < N q.2.1.1) (h2 : 1 < N q.2.1.2) (h : LinkIn ℓ q) :
    plaquetteHolonomy4D (linkMul ℓ z U) q = z * plaquetteHolonomy4D U q := by
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := q
  have hne : α ≠ β := ne_of_lt hαβ
  have hsα : shiftSite4D y α ≠ y := shiftSite4D_ne_self y α h1
  have hsβ : shiftSite4D y β ≠ y := shiftSite4D_ne_self y β h2
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz2
  have d12 : ((y, α) : Link4D N) ≠ (shiftSite4D y α, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have d13 : ((y, α) : Link4D N) ≠ (shiftSite4D y β, α) :=
    fun h ↦ hsβ (Prod.ext_iff.mp h).1.symm
  have d14 : ((y, α) : Link4D N) ≠ (y, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have d23 : ((shiftSite4D y α, β) : Link4D N) ≠ (shiftSite4D y β, α) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have d24 : ((shiftSite4D y α, β) : Link4D N) ≠ (y, β) := fun h ↦ hsα (Prod.ext_iff.mp h).1
  have d34 : ((shiftSite4D y β, α) : Link4D N) ≠ (y, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
  unfold LinkIn at h
  dsimp only at h
  rcases h with h | h | h | h
  · subst h
    simp only [plaquetteHolonomy4D, linkMul, d12.symm, d13.symm, d14.symm, ↓reduceIte]
    group
  · subst h
    simp only [plaquetteHolonomy4D, linkMul, d12, d23.symm, d24.symm, ↓reduceIte]
    exact central_pos2 hz _ _ _ _
  · subst h
    simp only [plaquetteHolonomy4D, linkMul, d13, d23, d34.symm, ↓reduceIte]
    exact central_pos3 hz hzinv _ _ _ _
  · subst h
    simp only [plaquetteHolonomy4D, linkMul, d14, d24, d34, ↓reduceIte]
    exact central_pos4 hz hzinv _ _ _ _

/-- Translating the first link of a plaquette multiplies its holonomy on the left. -/
lemma plaquetteHolonomy4D_linkMul_first {N : Fin 4 → ℕ} (p : Plaquette4D N)
    (hp : 1 < N p.2.1.2) (c : G) (U : Link4D N → G) :
    plaquetteHolonomy4D (linkMul (p.1, p.2.1.1) c U) p = c * plaquetteHolonomy4D U p := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  exact plaquetteHolonomy4D_linkMul U c x μ ν hlt (shiftSite4D_ne_self x ν hp)

/-- Translating the fourth link of a plaquette multiplies its holonomy on the right by the
    inverse. -/
lemma plaquetteHolonomy4D_linkMul_fourth {N : Fin 4 → ℕ} (p : Plaquette4D N)
    (hp : 1 < N p.2.1.1) (c : G) (U : Link4D N → G) :
    plaquetteHolonomy4D (linkMul (p.1, p.2.1.2) c U) p = plaquetteHolonomy4D U p * c⁻¹ := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hlt
  have hx : shiftSite4D x μ ≠ x := shiftSite4D_ne_self x μ hp
  have h1 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, ν) := fun h ↦ hx (Prod.ext_iff.mp h).1
  have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  simp only [plaquetteHolonomy4D, linkMul, h1, h2, h3, ↓reduceIte]
  group

end GroupHolonomy

/-! ## Section 4. Independence of a plaquette from what does not feel one of its links -/

section Independence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The product Haar integral is invariant under the translation of one link. -/
lemma integral_comp_linkMul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ℓ : Link4D N) (c : G)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D N → G, F (linkMul ℓ c U) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  have hmp := measurePreserving_linkMul (G := G) (N := N) ℓ c
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable (f := F)
    (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **One free link makes a plaquette independent.**  If the translations of the link `ℓ` move
    the holonomy of `p` by a map `φ c` whose average over `c` is the Haar integral, then a
    continuous function of the holonomy of `p` is independent, under the product Haar measure, of
    every continuous function `W` that does not feel the translations of `ℓ`. -/
lemma integral_plaquette_mul_of_link {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    (ℓ : Link4D N) (φ : G → G → G) (hφc : Continuous (fun q : G × G ↦ φ q.1 q.2))
    (hφ : ∀ (c : G) (U : Link4D N → G),
      plaquetteHolonomy4D (linkMul ℓ c U) p = φ c (plaquetteHolonomy4D U p))
    {f : G → ℝ} (hf : Continuous f)
    (hφint : ∀ h : G, ∫ c : G, f (φ c h) ∂(probHaar G) = ∫ g : G, f g ∂(probHaar G))
    {W : (Link4D N → G) → ℝ} (hW : Continuous W)
    (hinv : ∀ (c : G) (U : Link4D N → G), W (linkMul ℓ c U) = W U) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U p) * W U ∂(linkHaar4D G N) =
      (∫ g : G, f g ∂(probHaar G)) * ∫ U : Link4D N → G, W U ∂(linkHaar4D G N) := by
  have hhol := continuous_plaquetteHolonomy4D G p
  have hA : ∀ c : G,
      ∫ U : Link4D N → G, f (φ c (plaquetteHolonomy4D U p)) * W U ∂(linkHaar4D G N) =
        ∫ U : Link4D N → G, f (plaquetteHolonomy4D U p) * W U ∂(linkHaar4D G N) := fun c ↦ by
    have h := integral_comp_linkMul ℓ c
      (F := fun U : Link4D N → G ↦ f (plaquetteHolonomy4D U p) * W U) ((hf.comp hhol).mul hW)
    simp only [hφ, hinv] at h
    exact h
  have hF : Continuous (fun q : G × (Link4D N → G) ↦
      f (φ q.1 (plaquetteHolonomy4D q.2 p)) * W q.2) :=
    (hf.comp (hφc.comp (continuous_fst.prodMk (hhol.comp continuous_snd)))).mul
      (hW.comp continuous_snd)
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Link4D N → G) ↦
        f (φ c (plaquetteHolonomy4D U p)) * W U)
      ((probHaar G).prod (linkHaar4D G N)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  simp_rw [hA] at hswap
  rw [integral_const, probReal_univ, one_smul] at hswap
  rw [hswap]
  have h2 : ∀ U : Link4D N → G,
      ∫ c : G, f (φ c (plaquetteHolonomy4D U p)) * W U ∂(probHaar G) =
        (∫ g : G, f g ∂(probHaar G)) * W U := fun U ↦ by
    rw [integral_mul_const, hφint]
  simp_rw [h2]
  rw [integral_const_mul]

/-- **Two distinct plaquettes are independent at `β = 0`** (all sides at least two): under the
    product Haar measure, `∫ f(U_a) g(U_b) = (∫ f dHaar)(∫ g dHaar)`. -/
theorem integral_two_plaquettes {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a b : Plaquette4D N} (hab : a ≠ b) {f g : G → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ U : Link4D N → G, f (plaquetteHolonomy4D U a) * g (plaquetteHolonomy4D U b)
        ∂(linkHaar4D G N) =
      (∫ x : G, f x ∂(probHaar G)) * ∫ x : G, g x ∂(probHaar G) := by
  have hW : Continuous (fun U : Link4D N → G ↦ g (plaquetteHolonomy4D U b)) :=
    hg.comp (continuous_plaquetteHolonomy4D G b)
  have hWint : ∫ U : Link4D N → G, g (plaquetteHolonomy4D U b) ∂(linkHaar4D G N) =
      ∫ x : G, g x ∂(probHaar G) := integral_plaquette_eq_integral_haar hg b (hN _)
  rcases first_or_fourth_not_linkIn hN hab with h | h
  · have hinv : ∀ (c : G) (U : Link4D N → G),
        g (plaquetteHolonomy4D (linkMul (a.1, a.2.1.1) c U) b) =
          g (plaquetteHolonomy4D U b) := fun c U ↦ by
      unfold LinkIn at h
      push Not at h
      rw [plaquetteHolonomy4D_linkMul_of_not_mem (a.1, a.2.1.1) c U b h.1 h.2.1 h.2.2.1 h.2.2.2]
    have key := integral_plaquette_mul_of_link a (a.1, a.2.1.1) (fun c h ↦ c * h)
      (continuous_fst.mul continuous_snd)
      (fun c U ↦ plaquetteHolonomy4D_linkMul_first a (hN _) c U) hf
      (fun h ↦ integral_mul_right_eq_self (fun x : G ↦ f x) h) hW hinv
    exact key.trans (congrArg (fun t ↦ (∫ x : G, f x ∂(probHaar G)) * t) hWint)
  · have hinv : ∀ (c : G) (U : Link4D N → G),
        g (plaquetteHolonomy4D (linkMul (a.1, a.2.1.2) c U) b) =
          g (plaquetteHolonomy4D U b) := fun c U ↦ by
      unfold LinkIn at h
      push Not at h
      rw [plaquetteHolonomy4D_linkMul_of_not_mem (a.1, a.2.1.2) c U b h.1 h.2.1 h.2.2.1 h.2.2.2]
    have key := integral_plaquette_mul_of_link a (a.1, a.2.1.2) (fun c h ↦ h * c⁻¹)
      (continuous_snd.mul continuous_fst.inv)
      (fun c U ↦ plaquetteHolonomy4D_linkMul_fourth a (hN _) c U) hf
      (fun h ↦ (integral_inv_eq_self (fun c : G ↦ f (h * c)) (probHaar G)).trans
        (integral_mul_left_eq_self (fun x : G ↦ f x) h)) hW hinv
    exact key.trans (congrArg (fun t ↦ (∫ x : G, f x ∂(probHaar G)) * t) hWint)

end Independence

/-! ## Section 5. The centre of SU(2) and the sign flip of the plaquette field -/

/-- The central element `-1` of SU(2). -/
def su2NegOne : SU2Group :=
  ⟨⟨(-1 : Matrix (Fin 2) (Fin 2) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]⟩,
    by
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp [Matrix.det_neg]⟩

lemma su2NegOne_mul_comm (g : SU2Group) : su2NegOne * g = g * su2NegOne := by
  rw [su2_ext_iff, su2_coe_mul, su2_coe_mul]
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * g.1.1 = g.1.1 * (-1)
  rw [neg_one_mul, mul_neg_one]

lemma su2NegOne_mul_self : su2NegOne * su2NegOne = 1 := by
  rw [su2_ext_iff, su2_coe_mul, su2_coe_one]
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  rw [neg_mul_neg, one_mul]

/-- The fundamental character of SU(2) is odd under the centre. -/
lemma charPlaq_su2NegOne_mul (g : SU2Group) :
    charPlaq SU2Group su2FundRep (su2NegOne * g) = -charPlaq SU2Group su2FundRep g := by
  change ((su2NegOne * g : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re =
    -((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re)
  rw [su2_coe_mul]
  change ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * g.1.1).trace.re = _
  rw [neg_one_mul, Matrix.trace_neg, Complex.neg_re]

/-- The plaquette field of Wilson's SU(2) theory: the fundamental character of the holonomy. -/
def plaqField {N : Fin 4 → ℕ} (q : Plaquette4D N) (U : Link4D N → SU2Group) : ℝ :=
  charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)

lemma continuous_plaqField {N : Fin 4 → ℕ} (q : Plaquette4D N) : Continuous (plaqField q) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy4D SU2Group q)

open Classical in
/-- The sign by which the plaquette field of `q` changes when the link `ℓ` is multiplied by the
    central element `-1`. -/
def flipSign {N : Fin 4 → ℕ} (ℓ : Link4D N) (q : Plaquette4D N) : ℝ :=
  if LinkIn ℓ q then -1 else 1

lemma flipSign_of_linkIn {N : Fin 4 → ℕ} {ℓ : Link4D N} {q : Plaquette4D N} (h : LinkIn ℓ q) :
    flipSign ℓ q = -1 := by
  simp only [flipSign, h, ↓reduceIte]

lemma flipSign_of_not_linkIn {N : Fin 4 → ℕ} {ℓ : Link4D N} {q : Plaquette4D N}
    (h : ¬ LinkIn ℓ q) : flipSign ℓ q = 1 := by
  simp only [flipSign, h, ↓reduceIte]

lemma flipSign_mul_self {N : Fin 4 → ℕ} (ℓ : Link4D N) (q : Plaquette4D N) :
    flipSign ℓ q * flipSign ℓ q = 1 := by
  by_cases h : LinkIn ℓ q
  · rw [flipSign_of_linkIn h]
    norm_num
  · rw [flipSign_of_not_linkIn h]
    norm_num

/-- **The centre on one link flips the sign of exactly the plaquette fields through it.** -/
lemma plaqField_linkMul_su2NegOne {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 2 ≤ N μ) (ℓ : Link4D N)
    (q : Plaquette4D N) (U : Link4D N → SU2Group) :
    plaqField q (linkMul ℓ su2NegOne U) = flipSign ℓ q * plaqField q U := by
  by_cases h : LinkIn ℓ q
  · rw [flipSign_of_linkIn h]
    unfold plaqField
    rw [plaquetteHolonomy4D_linkMul_central su2NegOne_mul_comm su2NegOne_mul_self ℓ U q
      (hN _) (hN _) h, charPlaq_su2NegOne_mul]
    ring
  · rw [flipSign_of_not_linkIn h, one_mul]
    unfold plaqField
    unfold LinkIn at h
    push Not at h
    rw [plaquetteHolonomy4D_linkMul_of_not_mem ℓ su2NegOne U q h.1 h.2.1 h.2.2.1 h.2.2.2]

/-- A continuous function that the centre on one link sends to its negative has integral zero. -/
lemma integral_eq_zero_of_flip {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ℓ : Link4D N)
    {F : (Link4D N → SU2Group) → ℝ} (hF : Continuous F)
    (h : ∀ U : Link4D N → SU2Group, F (linkMul ℓ su2NegOne U) = -F U) :
    ∫ U : Link4D N → SU2Group, F U ∂(linkHaar4D SU2Group N) = 0 := by
  have h1 := integral_comp_linkMul ℓ su2NegOne hF
  simp_rw [h] at h1
  rw [integral_neg] at h1
  linarith

/-! ## Section 6. The two-point and four-point functions of the plaquette field at `β = 0` -/

section FourPoint

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma su2_haar_char :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ∂(probHaar SU2Group) = 0 := by
  have h := su2_haar_char_moment_one
  simpa only [pow_one] using h

lemma su2_haar_char_mul_self :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g
      ∂(probHaar SU2Group) = 1 := by
  have h := su2_haar_char_moment_two
  simpa only [pow_two] using h

lemma su2_haar_char_four :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g *
      (charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g)
      ∂(probHaar SU2Group) = 2 := by
  have e : (fun g : SU2Group ↦ charPlaq SU2Group su2FundRep g *
      charPlaq SU2Group su2FundRep g *
      (charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g)) =
      fun g ↦ charPlaq SU2Group su2FundRep g ^ 4 := by
    funext g
    ring
  rw [e]
  exact su2_haar_char_moment_four

/-- The Kronecker delta on plaquettes. -/
def delta (a b : Plaquette4D N) : ℝ := if a = b then 1 else 0

omit [∀ μ, NeZero (N μ)] in
lemma delta_self (a : Plaquette4D N) : delta a a = 1 := by
  simp only [delta, ↓reduceIte]

omit [∀ μ, NeZero (N μ)] in
lemma delta_of_ne {a b : Plaquette4D N} (h : a ≠ b) : delta a b = 0 := by
  simp only [delta, h, ↓reduceIte]

/-- The one-point function vanishes. -/
lemma integral_plaqField (hN : ∀ μ : Fin 4, 2 ≤ N μ) (a : Plaquette4D N) :
    ∫ U : Link4D N → SU2Group, plaqField a U ∂(linkHaar4D SU2Group N) = 0 := by
  have h := integral_plaquette_eq_integral_haar (G := SU2Group) (N := N)
    (continuous_charPlaq SU2Group su2FundRep) a (hN _)
  rw [su2_haar_char] at h
  exact h

/-- **The two-point function at `β = 0`** (all sides at least two): `∫ X_a X_b = δ_{ab}`. -/
theorem twoPoint_eq (hN : ∀ μ : Fin 4, 2 ≤ N μ) (a b : Plaquette4D N) :
    ∫ U : Link4D N → SU2Group, plaqField a U * plaqField b U ∂(linkHaar4D SU2Group N) =
      delta a b := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  by_cases hab : a = b
  · subst hab
    rw [delta_self]
    have h := integral_plaquette_eq_integral_haar (G := SU2Group) (N := N)
      (s := fun g ↦ charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g)
      (hχ.mul hχ) a (hN _)
    rw [su2_haar_char_mul_self] at h
    exact h
  · rw [delta_of_ne hab]
    have h := integral_two_plaquettes (G := SU2Group) hN hab hχ hχ
    rw [su2_haar_char, zero_mul] at h
    exact h

/-- The four-point function of the plaquette field at `β = 0`. -/
def fourPoint (a b c d : Plaquette4D N) : ℝ :=
  ∫ U : Link4D N → SU2Group,
    plaqField a U * plaqField b U * (plaqField c U * plaqField d U) ∂(linkHaar4D SU2Group N)

omit [∀ μ, NeZero (N μ)] in
lemma continuous_fourProd (a b c d : Plaquette4D N) :
    Continuous (fun U : Link4D N → SU2Group ↦
      plaqField a U * plaqField b U * (plaqField c U * plaqField d U)) :=
  ((continuous_plaqField a).mul (continuous_plaqField b)).mul
    ((continuous_plaqField c).mul (continuous_plaqField d))

/-- A link contained in an odd number of the four plaquettes kills the four-point function. -/
lemma fourPoint_eq_zero_of_flip (hN : ∀ μ : Fin 4, 2 ≤ N μ) (ℓ : Link4D N)
    {a b c d : Plaquette4D N}
    (hs : flipSign ℓ a * flipSign ℓ b * (flipSign ℓ c * flipSign ℓ d) = -1) :
    fourPoint a b c d = 0 := by
  unfold fourPoint
  refine integral_eq_zero_of_flip ℓ (continuous_fourProd a b c d) fun U ↦ ?_
  simp only [plaqField_linkMul_su2NegOne hN ℓ]
  linear_combination (plaqField a U * plaqField b U * (plaqField c U * plaqField d U)) * hs

lemma fourPoint_self (hN : ∀ μ : Fin 4, 2 ≤ N μ) (a : Plaquette4D N) :
    fourPoint a a a a = 2 := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have h := integral_plaquette_eq_integral_haar (G := SU2Group) (N := N)
    (s := fun g ↦ charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g *
      (charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g))
    ((hχ.mul hχ).mul (hχ.mul hχ)) a (hN _)
  rw [su2_haar_char_four] at h
  exact h

lemma fourPoint_pair (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a b : Plaquette4D N} (hab : a ≠ b) :
    fourPoint a a b b = 1 := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have h := integral_two_plaquettes (G := SU2Group) hN hab
    (f := fun g ↦ charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g)
    (g := fun g ↦ charPlaq SU2Group su2FundRep g * charPlaq SU2Group su2FundRep g)
    (hχ.mul hχ) (hχ.mul hχ)
  rw [su2_haar_char_mul_self, one_mul] at h
  exact h

lemma fourPoint_cross (a b : Plaquette4D N) : fourPoint a b a b = fourPoint a a b b := by
  unfold fourPoint
  congr 1
  funext U
  ring

lemma fourPoint_cross' (a b : Plaquette4D N) : fourPoint a b b a = fourPoint a a b b := by
  unfold fourPoint
  congr 1
  funext U
  ring

/-- **The four-point function at `β = 0`** (all sides at least three):
    `∫ X_a X_b X_c X_d = δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc} - δ_{ab} δ_{bc} δ_{cd}`:
    two for one plaquette four times, one for two distinct pairs, zero otherwise. -/
theorem fourPoint_eq (hN : ∀ μ : Fin 4, 3 ≤ N μ) (a b c d : Plaquette4D N) :
    fourPoint a b c d = delta a b * delta c d + delta a c * delta b d + delta a d * delta b c -
      delta a b * delta b c * delta c d := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        rw [fourPoint_self hN2]
        simp only [delta_self]
        norm_num
      · rw [fourPoint_pair hN2 hac]
        simp only [delta_self, delta_of_ne hac]
        norm_num
    · obtain ⟨ℓ, hℓc, hℓd⟩ := exists_linkIn_not_linkIn hN2 hcd
      have hQ : fourPoint a a c d = 0 := by
        refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
        rw [flipSign_of_linkIn hℓc, flipSign_of_not_linkIn hℓd]
        linear_combination (-1 : ℝ) * flipSign_mul_self ℓ a
      by_cases hac : a = c
      · subst hac
        simp only [hQ, delta_self, delta_of_ne hcd]
        ring
      · simp only [hQ, delta_self, delta_of_ne hcd, delta_of_ne hac]
        ring
  · by_cases hcd : c = d
    · subst hcd
      obtain ⟨ℓ, hℓa, hℓb⟩ := exists_linkIn_not_linkIn hN2 hab
      have hQ : fourPoint a b c c = 0 := by
        refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
        rw [flipSign_of_linkIn hℓa, flipSign_of_not_linkIn hℓb]
        linear_combination (-1 : ℝ) * flipSign_mul_self ℓ c
      by_cases hac : a = c
      · subst hac
        simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne (Ne.symm hab)]
        ring
      · simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne hac]
        ring
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          rw [fourPoint_cross, fourPoint_pair hN2 hab]
          simp only [delta_self, delta_of_ne hab, delta_of_ne (Ne.symm hab)]
          norm_num
        · obtain ⟨ℓ, hℓb, hℓd⟩ := exists_linkIn_not_linkIn hN2 hbd
          have hQ : fourPoint a b a d = 0 := by
            refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
            rw [flipSign_of_linkIn hℓb, flipSign_of_not_linkIn hℓd]
            linear_combination (-1 : ℝ) * flipSign_mul_self ℓ a
          simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne hbd, delta_of_ne hcd]
          ring
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc
            rw [fourPoint_cross', fourPoint_pair hN2 hab]
            simp only [delta_self, delta_of_ne hab, delta_of_ne (Ne.symm hab)]
            norm_num
          · obtain ⟨ℓ, hℓb, hℓc⟩ := exists_linkIn_not_linkIn hN2 hbc
            have hQ : fourPoint a b c a = 0 := by
              refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
              rw [flipSign_of_linkIn hℓb, flipSign_of_not_linkIn hℓc]
              linear_combination (-1 : ℝ) * flipSign_mul_self ℓ a
            simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne hac, delta_of_ne hbc]
            ring
        · by_cases hbc : b = c
          · subst hbc
            obtain ⟨ℓ, hℓa, hℓd⟩ := exists_linkIn_not_linkIn hN2 had
            have hQ : fourPoint a b b d = 0 := by
              refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
              rw [flipSign_of_linkIn hℓa, flipSign_of_not_linkIn hℓd]
              linear_combination (-1 : ℝ) * flipSign_mul_self ℓ b
            simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne had, delta_of_ne hcd]
            ring
          · by_cases hbd : b = d
            · subst hbd
              obtain ⟨ℓ, hℓa, hℓc⟩ := exists_linkIn_not_linkIn hN2 hac
              have hQ : fourPoint a b c b = 0 := by
                refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
                rw [flipSign_of_linkIn hℓa, flipSign_of_not_linkIn hℓc]
                linear_combination (-1 : ℝ) * flipSign_mul_self ℓ b
              simp only [hQ, delta_self, delta_of_ne hab, delta_of_ne hac, delta_of_ne hbc]
              ring
            · obtain ⟨ℓ, hℓa, hℓb, hℓc, hℓd⟩ := exists_link_only_in_first hN hab hac had
              have hQ : fourPoint a b c d = 0 := by
                refine fourPoint_eq_zero_of_flip hN2 ℓ ?_
                rw [flipSign_of_linkIn hℓa, flipSign_of_not_linkIn hℓb,
                  flipSign_of_not_linkIn hℓc, flipSign_of_not_linkIn hℓd]
                norm_num
              simp only [hQ, delta_of_ne hab, delta_of_ne hac, delta_of_ne had, delta_of_ne hbc,
                delta_of_ne hbd, delta_of_ne hcd]
              ring

/-! ## Section 7. The moments of a sum of plaquette fields at `β = 0` -/

omit [∀ μ, NeZero (N μ)] in
lemma sum_delta_right {S : Finset (Plaquette4D N)} {a : Plaquette4D N} (ha : a ∈ S) :
    ∑ b ∈ S, delta a b = 1 := by
  simp only [delta, Finset.sum_ite_eq, ha, ↓reduceIte]

omit [∀ μ, NeZero (N μ)] in
lemma sum_delta_left {S : Finset (Plaquette4D N)} {a : Plaquette4D N} (ha : a ∈ S) :
    ∑ b ∈ S, delta b a = 1 := by
  simp only [delta, Finset.sum_ite_eq', ha, ↓reduceIte]

omit [∀ μ, NeZero (N μ)] in
lemma sum_delta_mul_delta {S : Finset (Plaquette4D N)} {a : Plaquette4D N} (ha : a ∈ S)
    (c : Plaquette4D N) : ∑ b ∈ S, delta a b * delta b c = delta a c := by
  have h : ∀ b : Plaquette4D N, delta a b * delta b c = if a = b then delta b c else 0 :=
    fun b ↦ by
      by_cases hab : a = b
      · subst hab
        simp only [delta, ↓reduceIte, one_mul]
      · simp only [delta, hab, ↓reduceIte, zero_mul]
  simp only [h, Finset.sum_ite_eq, ha, ↓reduceIte]

omit [∀ μ, NeZero (N μ)] in
/-- The sum over all quadruples of the four-point table: `3 n² - n`. -/
lemma sum_fourPoint_formula (S : Finset (Plaquette4D N)) :
    ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S,
        (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c -
          delta a b * delta b c * delta c d) =
      3 * (S.card : ℝ) ^ 2 - S.card := by
  have step1 : ∀ a ∈ S, ∀ c ∈ S, ∀ b ∈ S,
      ∑ d ∈ S, (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c -
        delta a b * delta b c * delta c d) =
      delta a b + delta a c + delta b c - delta a b * delta b c := fun a ha c hc b hb ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_delta_right hc, sum_delta_right hb, sum_delta_right ha]
    ring
  have step2 : ∀ a ∈ S, ∀ c ∈ S,
      ∑ b ∈ S, (delta a b + delta a c + delta b c - delta a b * delta b c) =
      2 + ((S.card : ℝ) - 1) * delta a c := fun a ha c hc ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_delta_right ha, Finset.sum_const, nsmul_eq_mul, sum_delta_left hc,
      sum_delta_mul_delta ha c]
    ring
  have step3 : ∀ a ∈ S, ∑ c ∈ S, (2 + ((S.card : ℝ) - 1) * delta a c) =
      3 * (S.card : ℝ) - 1 := fun a ha ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      sum_delta_right ha]
    ring
  calc ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S,
        (delta a b * delta c d + delta a c * delta b d + delta a d * delta b c -
          delta a b * delta b c * delta c d)
      = ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S,
          (delta a b + delta a c + delta b c - delta a b * delta b c) :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦
          Finset.sum_congr rfl fun b hb ↦ step1 a ha c hc b hb
    _ = ∑ a ∈ S, ∑ c ∈ S, (2 + ((S.card : ℝ) - 1) * delta a c) :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦ step2 a ha c hc
    _ = ∑ _a ∈ S, (3 * (S.card : ℝ) - 1) := Finset.sum_congr rfl fun a ha ↦ step3 a ha
    _ = 3 * (S.card : ℝ) ^ 2 - S.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- The sum of the plaquette field over a set of plaquettes. -/
def plaqSum (S : Finset (Plaquette4D N)) (U : Link4D N → SU2Group) : ℝ :=
  ∑ p ∈ S, plaqField p U

/-- The first moment of the sum: `0`. -/
lemma integral_plaqSum (hN : ∀ μ : Fin 4, 2 ≤ N μ) (S : Finset (Plaquette4D N)) :
    ∫ U : Link4D N → SU2Group, plaqSum S U ∂(linkHaar4D SU2Group N) = 0 := by
  unfold plaqSum
  rw [integral_finsetSum _ fun p _ ↦
    integrable_continuous_linkHaar4D SU2Group (continuous_plaqField p)]
  exact Finset.sum_eq_zero fun p _ ↦ integral_plaqField hN p

/-- The second moment of the sum: the number of plaquettes. -/
lemma integral_plaqSum_sq (hN : ∀ μ : Fin 4, 2 ≤ N μ) (S : Finset (Plaquette4D N)) :
    ∫ U : Link4D N → SU2Group, plaqSum S U * plaqSum S U ∂(linkHaar4D SU2Group N) =
      S.card := by
  have hexp : ∀ U : Link4D N → SU2Group, plaqSum S U * plaqSum S U =
      ∑ a ∈ S, ∑ b ∈ S, plaqField a U * plaqField b U :=
    fun U ↦ Finset.sum_mul_sum _ _ _ _
  have hc : ∀ a b : Plaquette4D N, Continuous (fun U : Link4D N → SU2Group ↦
      plaqField a U * plaqField b U) :=
    fun a b ↦ (continuous_plaqField a).mul (continuous_plaqField b)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ ↦ integrable_continuous_linkHaar4D SU2Group
    (continuous_finsetSum _ fun b _ ↦ hc a b)]
  have h1 : ∀ a ∈ S, ∫ U : Link4D N → SU2Group, ∑ b ∈ S, plaqField a U * plaqField b U
      ∂(linkHaar4D SU2Group N) = 1 := fun a ha ↦ by
    rw [integral_finsetSum _ fun b _ ↦ integrable_continuous_linkHaar4D SU2Group (hc a b)]
    simp_rw [twoPoint_eq hN]
    exact sum_delta_right ha
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **The fourth moment of the sum at `β = 0`** (all sides at least three): `3 n² - n`. -/
lemma integral_plaqSum_pow_four (hN : ∀ μ : Fin 4, 3 ≤ N μ) (S : Finset (Plaquette4D N)) :
    ∫ U : Link4D N → SU2Group,
        (plaqSum S U * plaqSum S U) * (plaqSum S U * plaqSum S U) ∂(linkHaar4D SU2Group N) =
      3 * (S.card : ℝ) ^ 2 - S.card := by
  have hexp : ∀ U : Link4D N → SU2Group,
      (plaqSum S U * plaqSum S U) * (plaqSum S U * plaqSum S U) =
        ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S,
          plaqField a U * plaqField b U * (plaqField c U * plaqField d U) := fun U ↦ by
    have hP : plaqSum S U * plaqSum S U = ∑ a ∈ S, ∑ b ∈ S, plaqField a U * plaqField b U :=
      Finset.sum_mul_sum _ _ _ _
    rw [hP, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_mul_sum _ _ _ _
  have hg := fun a b c d : Plaquette4D N ↦ continuous_fourProd a b c d
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ ↦ integrable_continuous_linkHaar4D SU2Group
    (continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun d _ ↦ hg a b c d)]
  have h1 : ∀ a ∈ S, ∫ U : Link4D N → SU2Group, ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S,
      plaqField a U * plaqField b U * (plaqField c U * plaqField d U)
      ∂(linkHaar4D SU2Group N) = ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S, fourPoint a b c d := fun a _ ↦ by
    rw [integral_finsetSum _ fun c _ ↦ integrable_continuous_linkHaar4D SU2Group
      (continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun d _ ↦ hg a b c d)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ integrable_continuous_linkHaar4D SU2Group
      (continuous_finsetSum _ fun d _ ↦ hg a b c d)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun d _ ↦ integrable_continuous_linkHaar4D SU2Group (hg a b c d)]
    rfl
  rw [Finset.sum_congr rfl h1]
  simp_rw [fourPoint_eq hN]
  exact sum_fourPoint_formula S

end FourPoint

/-! ## Section 8. The fourth cumulant of the average at `β = 0` -/

section Average

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- At `β = 0` the Wilson expectation is the product Haar integral. -/
lemma ymExpect4D_beta_zero_eq_integral (F : (Link4D N → SU2Group) → ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N F =
      ∫ U : Link4D N → SU2Group, F U ∂(linkHaar4D SU2Group N) := by
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]

/-- **The variance of the average at `β = 0`** (all sides at least two): `1/n`. -/
theorem su2_plaquette_average_variance_beta_zero (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (S : Finset (Plaquette4D N)) (hS : S.Nonempty) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ ((S.card : ℝ)⁻¹ *
            ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ (S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2) =
      1 / (S.card : ℝ) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  simp only [ymExpect4D_beta_zero_eq_integral]
  have hsum : ∫ V : Link4D N → SU2Group,
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)
      ∂(linkHaar4D SU2Group N) = 0 := integral_plaqSum hN S
  have hmean : ∫ V : Link4D N → SU2Group, (S.card : ℝ)⁻¹ *
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)
      ∂(linkHaar4D SU2Group N) = 0 := by
    rw [integral_const_mul, hsum, mul_zero]
  rw [hmean]
  have e : (fun U : Link4D N → SU2Group ↦ ((S.card : ℝ)⁻¹ *
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - 0) ^ 2) =
      fun U ↦ (S.card : ℝ)⁻¹ ^ 2 * (plaqSum S U * plaqSum S U) := by
    funext U
    unfold plaqSum plaqField
    ring
  rw [e, integral_const_mul, integral_plaqSum_sq hN S]
  field_simp

/-- **Item 3 at `β = 0`.**  On a box with all sides at least three, the average of the plaquette
    field of Wilson's SU(2) theory over ANY nonempty set `S` of `n` plaquettes has fourth cumulant
    exactly `-1/n³` at `β = 0`. -/
theorem su2_plaquette_average_fourth_cumulant_beta_zero (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (S : Finset (Plaquette4D N)) (hS : S.Nonempty) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ ((S.card : ℝ)⁻¹ *
            ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ (S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ ((S.card : ℝ)⁻¹ *
            ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ (S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 =
      -(1 / (S.card : ℝ) ^ 3) := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [su2_plaquette_average_variance_beta_zero hN2 S hS]
  simp only [ymExpect4D_beta_zero_eq_integral]
  have hsum : ∫ V : Link4D N → SU2Group,
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)
      ∂(linkHaar4D SU2Group N) = 0 := integral_plaqSum hN2 S
  have hmean : ∫ V : Link4D N → SU2Group, (S.card : ℝ)⁻¹ *
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)
      ∂(linkHaar4D SU2Group N) = 0 := by
    rw [integral_const_mul, hsum, mul_zero]
  rw [hmean]
  have e : (fun U : Link4D N → SU2Group ↦ ((S.card : ℝ)⁻¹ *
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - 0) ^ 4) =
      fun U ↦ (S.card : ℝ)⁻¹ ^ 4 *
        ((plaqSum S U * plaqSum S U) * (plaqSum S U * plaqSum S U)) := by
    funext U
    unfold plaqSum plaqField
    ring
  rw [e, integral_const_mul, integral_plaqSum_pow_four hN S]
  field_simp
  ring

/-- **Item 3 at `β = 0`, the sign.**  The fourth cumulant of the average is negative. -/
theorem su2_plaquette_average_fourth_cumulant_beta_zero_neg (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (S : Finset (Plaquette4D N)) (hS : S.Nonempty) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ ((S.card : ℝ)⁻¹ *
            ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ (S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ ((S.card : ℝ)⁻¹ *
            ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ (S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 <
      0 := by
  rw [su2_plaquette_average_fourth_cumulant_beta_zero hN S hS]
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h3 : (0 : ℝ) < 1 / (S.card : ℝ) ^ 3 := by positivity
  linarith

/-- The spatial plaquettes of the time slice `t`: based at a site of time coordinate `t`, in a
    plane that does not contain the time direction `0`. -/
def slicePlaquettes (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) :
    Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ p.1 0 = t ∧ p.2.1.1 ≠ 0

lemma slicePlaquettes_nonempty (t : ZMod (N 0)) : (slicePlaquettes N t).Nonempty := by
  refine ⟨(Function.update (0 : Site4D N) 0 t, ⟨(1, 2), by decide⟩), ?_⟩
  unfold slicePlaquettes
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · change Function.update (0 : Site4D N) 0 t 0 = t
    exact Function.update_self (0 : Fin 4) t (0 : Site4D N)
  · change (1 : Fin 4) ≠ 0
    decide

/-- The sites of the time slice `t` are the sites of the spatial torus. -/
def sliceSiteEquiv (t : ZMod (N 0)) :
    { x : Site4D N // x 0 = t } ≃ ((i : Fin 3) → ZMod (N i.succ)) where
  toFun x := fun i ↦ x.1 i.succ
  invFun y := ⟨@Fin.cons 3 (fun μ ↦ ZMod (N μ)) t y, rfl⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    subst hx
    exact Subtype.ext (Fin.cons_self_tail x)
  right_inv y := by
    funext i
    rfl

lemma card_spatialPlanes :
    (Finset.univ.filter fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ pq.1.1 ≠ 0).card =
      3 := by
  decide

/-- **The number of plaquettes of a time slice:** three planes at each site of the spatial
    torus. -/
theorem card_slicePlaquettes (t : ZMod (N 0)) :
    (slicePlaquettes N t).card = 3 * (N 1 * N 2 * N 3) := by
  have hprod : slicePlaquettes N t =
      (Finset.univ.filter fun x : Site4D N ↦ x 0 = t) ×ˢ
        (Finset.univ.filter fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ pq.1.1 ≠ 0) := by
    ext p
    simp only [slicePlaquettes, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
  have hsites : (Finset.univ.filter fun x : Site4D N ↦ x 0 = t).card = N 1 * N 2 * N 3 := by
    rw [← Fintype.card_subtype, Fintype.card_congr (sliceSiteEquiv t), Fintype.card_pi,
      Fin.prod_univ_three]
    simp only [ZMod.card]
    rfl
  rw [hprod, Finset.card_product, hsites, card_spatialPlanes]
  ring

/-- **Item 3 at `β = 0` for a time slice.**  On a box with all sides at least three, the average
    of the plaquette field over the spatial plaquettes of the time slice `t` has a negative fourth
    cumulant at `β = 0`: it is `-1/n³`, `n` the number of plaquettes of the slice. -/
theorem su2_slice_average_fourth_cumulant_beta_zero (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (t : ZMod (N 0)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 =
      -(1 / ((slicePlaquettes N t).card : ℝ) ^ 3) :=
  su2_plaquette_average_fourth_cumulant_beta_zero hN _ (slicePlaquettes_nonempty t)

/-- **Item 3 at `β = 0` for a time slice, the sign.** -/
theorem su2_slice_average_fourth_cumulant_beta_zero_neg (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (t : ZMod (N 0)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 < 0 :=
  su2_plaquette_average_fourth_cumulant_beta_zero_neg hN _ (slicePlaquettes_nonempty t)

/-- **Item 3 at `β = 0` for a time slice, with the count.**  The slice has `n = 3 N₁ N₂ N₃`
    plaquettes and the fourth cumulant of the slice average is `-1/(3 N₁ N₂ N₃)³`. -/
theorem su2_slice_average_fourth_cumulant_beta_zero_explicit (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (t : ZMod (N 0)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (((slicePlaquettes N t).card : ℝ)⁻¹ *
            ∑ p ∈ slicePlaquettes N t,
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ ((slicePlaquettes N t).card : ℝ)⁻¹ *
              ∑ p ∈ slicePlaquettes N t,
                charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 =
      -(1 / (3 * ((N 1 : ℝ) * (N 2 : ℝ) * (N 3 : ℝ))) ^ 3) := by
  have hc : ((slicePlaquettes N t).card : ℝ) = 3 * ((N 1 : ℝ) * (N 2 : ℝ) * (N 3 : ℝ)) := by
    exact_mod_cast card_slicePlaquettes (N := N) t
  rw [su2_slice_average_fourth_cumulant_beta_zero hN t, hc]

end Average

/-! ## Section 9. Continuity in the coupling, and a neighbourhood of `β = 0` that depends on the box -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- An integral over the configurations of a jointly continuous function of a real parameter and
    the configuration is continuous in the parameter. -/
lemma continuous_integral_linkHaar4D_param {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (H : ℝ → (Link4D N → G) → ℝ)
    (hH : Continuous (fun p : ℝ × (Link4D N → G) ↦ H p.1 p.2)) :
    Continuous (fun β : ℝ ↦ ∫ U : Link4D N → G, H β U ∂(linkHaar4D G N)) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  let Kset : Set ℝ := Set.Icc (β₀ - 1) (β₀ + 1)
  have : CompactSpace Kset := isCompact_iff_compactSpace.mp isCompact_Icc
  have hjoint : Continuous (fun p : Kset × (Link4D N → G) ↦ H (p.1 : ℝ) p.2) :=
    hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hK : Continuous (fun x : Kset ↦ ∫ U : Link4D N → G, H (x : ℝ) U ∂(linkHaar4D G N)) :=
    continuous_integral_compact (linkHaar4D G N)
      (fun (x : Kset) (U : Link4D N → G) ↦ H (x : ℝ) U) hjoint
  have hOn : ContinuousOn (fun β : ℝ ↦ ∫ U : Link4D N → G, H β U ∂(linkHaar4D G N)) Kset :=
    continuousOn_iff_continuous_domRestrict.mpr hK
  exact hOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **The Wilson expectation is continuous in the coupling**, also for an observable that depends
    continuously on the coupling. -/
theorem continuous_ymExpect4D_param {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (F : ℝ → (Link4D N → G) → ℝ)
    (hF : Continuous (fun p : ℝ × (Link4D N → G) ↦ F p.1 p.2)) :
    Continuous (fun β : ℝ ↦ ymExpect4D G s β N (F β)) := by
  have hw : Continuous (fun p : ℝ × (Link4D N → G) ↦ wilsonBoltzmann4D s p.1 p.2) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine Real.continuous_exp.comp (continuous_fst.mul ?_)
    exact continuous_finsetSum _ fun q _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd)
  have hnum := continuous_integral_linkHaar4D_param
    (fun (β : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s β U * F β U) (hw.mul hF)
  have hden := Aperanton.Ekpyrosis.continuous_wilsonPartition4D G hs N
  unfold ymExpect4D
  exact hnum.div hden fun β ↦ (wilsonPartition4D_pos G hs β N).ne'

/-- **The fourth cumulant of a continuous observable is continuous in the coupling.** -/
theorem continuous_fourthCumulant {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {Y : (Link4D N → G) → ℝ} (hY : Continuous Y) :
    Continuous (fun β : ℝ ↦
      ymExpect4D G s β N (fun U ↦ (Y U - ymExpect4D G s β N Y) ^ 4) -
        3 * (ymExpect4D G s β N (fun U ↦ (Y U - ymExpect4D G s β N Y) ^ 2)) ^ 2) := by
  have hm : Continuous (fun β : ℝ ↦ ymExpect4D G s β N Y) :=
    continuous_ymExpect4D_param hs N (fun _ ↦ Y) (hY.comp continuous_snd)
  have hc : ∀ k : ℕ, Continuous (fun p : ℝ × (Link4D N → G) ↦
      (Y p.2 - ymExpect4D G s p.1 N Y) ^ k) := fun k ↦
    ((hY.comp continuous_snd).sub (hm.comp continuous_fst)).pow k
  have h4 := continuous_ymExpect4D_param hs N
    (fun (β : ℝ) (U : Link4D N → G) ↦ (Y U - ymExpect4D G s β N Y) ^ 4) (hc 4)
  have h2 := continuous_ymExpect4D_param hs N
    (fun (β : ℝ) (U : Link4D N → G) ↦ (Y U - ymExpect4D G s β N Y) ^ 2) (hc 2)
  exact h4.sub (continuous_const.mul (h2.pow 2))

end Continuity

section NearZero

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Item 3 near `β = 0`, with a radius that depends on the box.**  On a box with all sides at
    least three, for every nonempty set `S` of plaquettes there is `β₀ > 0` such that the average
    of the plaquette field over `S` has a negative fourth cumulant for `|β| < β₀`.  The radius comes
    from continuity in `β` at the value `-1/n³`: it depends on the box and on `S`, it is not
    explicit, and NOTHING here bounds it from below as the box grows. -/
theorem su2_plaquette_average_fourth_cumulant_neg_near_zero (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (S : Finset (Plaquette4D N)) (hS : S.Nonempty) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| < β₀ →
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ((S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
            ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
              (fun V ↦ (S.card : ℝ)⁻¹ *
                ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
        3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ((S.card : ℝ)⁻¹ *
              ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
            ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
              (fun V ↦ (S.card : ℝ)⁻¹ *
                ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 <
        0 := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have hY : Continuous (fun U : Link4D N → SU2Group ↦ (S.card : ℝ)⁻¹ *
      ∑ p ∈ S, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
  have hκ := continuous_fourthCumulant (G := SU2Group) hχ N hY
  have h0 := su2_plaquette_average_fourth_cumulant_beta_zero_neg hN S hS
  have hev := (hκ.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun β hβ ↦ hball ?_⟩
  rwa [Real.dist_eq, sub_zero]

end NearZero

end

#print axioms first_or_fourth_not_linkIn
#print axioms linkIn_unique_of_ne
#print axioms exists_link_only_in_first
#print axioms plaquetteHolonomy4D_linkMul_central
#print axioms integral_plaquette_mul_of_link
#print axioms integral_two_plaquettes
#print axioms plaqField_linkMul_su2NegOne
#print axioms twoPoint_eq
#print axioms fourPoint_eq
#print axioms integral_plaqSum_pow_four
#print axioms su2_plaquette_average_variance_beta_zero
#print axioms su2_plaquette_average_fourth_cumulant_beta_zero
#print axioms su2_plaquette_average_fourth_cumulant_beta_zero_neg
#print axioms su2_slice_average_fourth_cumulant_beta_zero
#print axioms su2_slice_average_fourth_cumulant_beta_zero_neg
#print axioms su2_slice_average_fourth_cumulant_beta_zero_explicit
#print axioms card_slicePlaquettes
#print axioms continuous_ymExpect4D_param
#print axioms continuous_fourthCumulant
#print axioms su2_plaquette_average_fourth_cumulant_neg_near_zero

end Aperanton.PlaquetteSliceCumulant4D
