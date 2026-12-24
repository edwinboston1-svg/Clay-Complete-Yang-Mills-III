/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOverTheGaugeMembersOfAClosedChainOfCharactersOfSU2ContractedOneSiteAtATime4D
import Aperanton.SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D

/-!
# The sectors of the closed walks of four links in the spin expansion of the layer of SU(2)

WHAT IT BINDS. `linkArg τ V W e`, the member of the group on the time-like plaquette over the
link `e` between the slices `V` and `W`; `spinChar`, the characters of the spins; `feat J p`, the
functions of one slice of the spin expansion of the cut layer (root 2261) with
`integral_prod_spinChar_eq_sum`; `sqChar p`, `lineChar ℓ`, the characters of a square and of a
line of four steps of the slice of side four (root 2356); the closed chain of four links
(`integral_four_chain` of root 2457).

WHAT IT PROVES. A choice of spins `J` on the links is the choice of a closed walk of four links
when `J` is one on its four links and zero on every other link.
* `square_sites`: on a slice with every side at least two, the four sites of a square are
  different.
* `prod_four_of_support`: a product over a finite type of a function that is one off four
  different points is the product of its four values.
* `chi_linkArg_rev`: the character at a link read against its direction.
* `integral_square_chain`, `sector_square`, `sector_sqChar`: THE SECTOR OF A SQUARE. On a slice
  with every side at least two, for the choice `J` of a square `p`, the mean over the gauge
  members of `∏_e spinChar (J e) (linkArg τ V W e)` is `sqChar p V * sqChar p W / 16`.
* `sum_feat_sqChar`: the sum over the entries `q` of `Re feat J q V · Re feat J q W +
  Im feat J q V · Im feat J q W` is `sqChar p V * sqChar p W / 16`.
* `line_sites`, `shift_four`: on the slice of side four the four sites of a line of four steps are
  different and the fourth step returns to the start.
* `walkVal_lineWalk_four`, `sector_line`, `sum_feat_lineChar`: THE SECTOR OF A LINE of four steps
  from the site `s` in the direction `a` on the slice of side four: the same statements with
  `χ (walkVal (lineWalk s a 4) V)` in the place of `sqChar p V`.

THE PROOF. The product over all links is the product over the four links of the walk; their four
factors form a closed chain through four different sites, two links of a square being read
against their direction; root 2457 gives the product of the characters of the two words over
sixteen, and the word of the second slice is the inverse of the walk.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `1/16`; with the coefficient `(2 t)⁴` of the
choice in the expansion of the cut layer (`cutCoef 1 κ = 2 spinLevel 1 κ`, `t` the level of the
spin one half) the term of the walk is `t⁴ χ(V) χ(W)`, the coefficient `walkCoef` of root 2356.

THE FIELD IT WORKS TOWARDS. The rest of the layer of SU(2) as a sum of products with
coefficients that are not negative, for the hypothesis `hrest` of the second rung (root 2405): in
the expansion of the cut layer the choices of the 240 closed walks of four links of the slice of
side four carry exactly the terms of the family `walkFam` with the coefficients `walkCoef`, so
the layer less these terms is the sum over the other choices.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SectorsOfTheFourLinkWalks4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_one)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (feat integral_prod_spinChar_eq_sum)
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D (chi_mul_comm chi_inv)
open Aperanton.ClosedChainOfCharactersContracted4D (integral_four_chain)
open Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D (one_ne_zero_zmod shiftSite3D_ne_self)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal walkVal_cons)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The sites of a square, a product over four points, a link read backwards -/

section Plain

variable {M : Fin 3 → ℕ}

theorem shift_apply_self (x : Site3D M) (a : Fin 3) : shiftSite3D x a a = x a + 1 := by
  unfold shiftSite3D
  rw [Function.update_self]

theorem shift_apply_of_ne (x : Site3D M) {a c : Fin 3} (h : c ≠ a) :
    shiftSite3D x a c = x c := by
  unfold shiftSite3D
  rw [Function.update_of_ne h]

theorem site_ne_of_apply_ne {y z : Site3D M} (c : Fin 3) (h : y c ≠ z c) : y ≠ z :=
  fun e ↦ h (congrFun e c)

theorem zmod_add_one_ne_self {n : ℕ} (hn : 2 ≤ n) (t : ZMod n) : t + 1 ≠ t := fun h ↦
  one_ne_zero_zmod hn (by linear_combination h)

/-- **The four sites of a square are different** on a slice with every side at least two. -/
theorem square_sites (hM : ∀ a, 2 ≤ M a) (x : Site3D M) {a b : Fin 3} (hab : a ≠ b) :
    x ≠ shiftSite3D x a ∧ x ≠ shiftSite3D (shiftSite3D x a) b ∧ x ≠ shiftSite3D x b ∧
      shiftSite3D x a ≠ shiftSite3D (shiftSite3D x a) b ∧
      shiftSite3D x a ≠ shiftSite3D x b ∧
      shiftSite3D (shiftSite3D x a) b ≠ shiftSite3D x b := by
  refine ⟨(shiftSite3D_ne_self hM x a).symm, ?_, (shiftSite3D_ne_self hM x b).symm,
    (shiftSite3D_ne_self hM (shiftSite3D x a) b).symm, ?_, ?_⟩
  · refine (site_ne_of_apply_ne b ?_).symm
    rw [shift_apply_self, shift_apply_of_ne x hab.symm]
    exact zmod_add_one_ne_self (hM b) (x b)
  · refine site_ne_of_apply_ne a ?_
    rw [shift_apply_self, shift_apply_of_ne x hab]
    exact zmod_add_one_ne_self (hM a) (x a)
  · refine site_ne_of_apply_ne a ?_
    rw [shift_apply_of_ne (shiftSite3D x a) hab, shift_apply_self, shift_apply_of_ne x hab]
    exact zmod_add_one_ne_self (hM a) (x a)

/-- A product over a finite type of a function that is one off four different points. -/
theorem prod_four_of_support {α : Type*} [Fintype α] (f : α → ℝ) {e₁ e₂ e₃ e₄ : α}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄) (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄)
    (h34 : e₃ ≠ e₄) (h : ∀ e, e ≠ e₁ → e ≠ e₂ → e ≠ e₃ → e ≠ e₄ → f e = 1) :
    ∏ e, f e = f e₁ * (f e₂ * (f e₃ * f e₄)) := by
  classical
  have hS : ∏ e ∈ ({e₁, e₂, e₃, e₄} : Finset α), f e = ∏ e, f e :=
    Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact h e he.1 he.2.1 he.2.2.1 he.2.2.2
  have n3 : e₃ ∉ ({e₄} : Finset α) := by
    simp only [Finset.mem_singleton]
    exact h34
  have n2 : e₂ ∉ ({e₃, e₄} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h23, h24⟩
  have n1 : e₁ ∉ ({e₂, e₃, e₄} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13, h14⟩
  rw [← hS, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_insert n3,
    Finset.prod_singleton]

/-- The character at a link read against its direction. -/
theorem chi_linkArg_rev (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group) (s : Site3D M)
    (d : Fin 3) :
    χ (linkArg τ V W (s, d)) = χ (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d)) := by
  have e1 : (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d))⁻¹ =
      (V (s, d))⁻¹ * (τ s * W (s, d) * (τ (shiftSite3D s d))⁻¹) := by group
  change χ (τ s * W (s, d) * (τ (shiftSite3D s d))⁻¹ * (V (s, d))⁻¹) = _
  rw [← chi_inv (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d)), e1,
    chi_mul_comm (V (s, d))⁻¹]

end Plain

/-! ## Section 2. The sector of a square -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The chain of a square.** -/
theorem integral_square_chain (hM : ∀ a, 2 ≤ M a) (x : Site3D M) {a b : Fin 3} (hab : a ≠ b)
    (V W : Link3D M → SU2Group) :
    ∫ τ, χ (linkArg τ V W (x, a)) * (χ (linkArg τ V W (shiftSite3D x a, b)) *
        (χ (linkArg τ V W (shiftSite3D x b, a)) * χ (linkArg τ V W (x, b))))
      ∂(siteHaar3D SU2Group M) =
      χ (W (x, a) * W (shiftSite3D x a, b) * (W (shiftSite3D x b, a))⁻¹ * (W (x, b))⁻¹) *
        χ (V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹) /
          16 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := square_sites hM x hab
  have hc : shiftSite3D (shiftSite3D x b) a = shiftSite3D (shiftSite3D x a) b :=
    (shiftSite3D_comm x hab).symm
  have hpt : ∀ τ : Site3D M → SU2Group,
      χ (linkArg τ V W (x, a)) * (χ (linkArg τ V W (shiftSite3D x a, b)) *
        (χ (linkArg τ V W (shiftSite3D x b, a)) * χ (linkArg τ V W (x, b)))) =
      χ (τ x * W (x, a) * (τ (shiftSite3D x a))⁻¹ * (V (x, a))⁻¹) *
        (χ (τ (shiftSite3D x a) * W (shiftSite3D x a, b) *
            (τ (shiftSite3D (shiftSite3D x a) b))⁻¹ * (V (shiftSite3D x a, b))⁻¹) *
          (χ (τ (shiftSite3D (shiftSite3D x a) b) * (W (shiftSite3D x b, a))⁻¹ *
              (τ (shiftSite3D x b))⁻¹ * V (shiftSite3D x b, a)) *
            χ (τ (shiftSite3D x b) * (W (x, b))⁻¹ * (τ x)⁻¹ * V (x, b)))) := fun τ ↦ by
    rw [chi_linkArg_rev τ V W (shiftSite3D x b) a, chi_linkArg_rev τ V W x b, hc]
    rfl
  have eV : V (x, b) * V (shiftSite3D x b, a) * (V (shiftSite3D x a, b))⁻¹ * (V (x, a))⁻¹ =
      (V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹)⁻¹ := by
    group
  simp only [hpt]
  rw [integral_four_chain h01 h02 h03 h12 h13 h23, eV, chi_inv]

/-- **The sector of a square**, with the square given by its corner and its two directions. -/
theorem sector_square (hM : ∀ a, 2 ≤ M a) (x : Site3D M) {a b : Fin 3} (hab : a ≠ b)
    (J : Link3D M → ℕ) (h1 : J (x, a) = 1) (h2 : J (shiftSite3D x a, b) = 1)
    (h3 : J (shiftSite3D x b, a) = 1) (h4 : J (x, b) = 1)
    (h0 : ∀ e : Link3D M, e ≠ (x, a) → e ≠ (shiftSite3D x a, b) → e ≠ (shiftSite3D x b, a) →
      e ≠ (x, b) → J e = 0) (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
      χ (W (x, a) * W (shiftSite3D x a, b) * (W (shiftSite3D x b, a))⁻¹ * (W (x, b))⁻¹) *
        χ (V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹) /
          16 := by
  obtain ⟨h01, -, h03, -, -, -⟩ := square_sites hM x hab
  have n12 : ((x, a) : Link3D M) ≠ (shiftSite3D x a, b) := fun h ↦ hab (congrArg Prod.snd h)
  have n13 : ((x, a) : Link3D M) ≠ (shiftSite3D x b, a) := fun h ↦ h03 (congrArg Prod.fst h)
  have n14 : ((x, a) : Link3D M) ≠ (x, b) := fun h ↦ hab (congrArg Prod.snd h)
  have n23 : ((shiftSite3D x a, b) : Link3D M) ≠ (shiftSite3D x b, a) := fun h ↦
    hab (congrArg Prod.snd h).symm
  have n24 : ((shiftSite3D x a, b) : Link3D M) ≠ (x, b) := fun h ↦
    h01 (congrArg Prod.fst h).symm
  have n34 : ((shiftSite3D x b, a) : Link3D M) ≠ (x, b) := fun h ↦ hab (congrArg Prod.snd h)
  have hprod : ∀ τ : Site3D M → SU2Group,
      ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) =
        χ (linkArg τ V W (x, a)) * (χ (linkArg τ V W (shiftSite3D x a, b)) *
          (χ (linkArg τ V W (shiftSite3D x b, a)) * χ (linkArg τ V W (x, b)))) := fun τ ↦ by
    rw [prod_four_of_support (fun e : Link3D M ↦ spinChar (J e) (linkArg τ V W e))
      n12 n13 n14 n23 n24 n34
      (fun e q1 q2 q3 q4 ↦ by simp only [h0 e q1 q2 q3 q4, spinChar_zero])]
    simp only [h1, h2, h3, h4, spinChar_one]
  simp only [hprod]
  exact integral_square_chain hM x hab V W

/-- **The sector of a square is the product of its characters over sixteen.** -/
theorem sector_sqChar (hM : ∀ a, 2 ≤ M a) (p : Plaquette3D M) (J : Link3D M → ℕ)
    (h1 : J (p.1, p.2.1.1) = 1) (h2 : J (shiftSite3D p.1 p.2.1.1, p.2.1.2) = 1)
    (h3 : J (shiftSite3D p.1 p.2.1.2, p.2.1.1) = 1) (h4 : J (p.1, p.2.1.2) = 1)
    (h0 : ∀ e : Link3D M, e ≠ (p.1, p.2.1.1) → e ≠ (shiftSite3D p.1 p.2.1.1, p.2.1.2) →
      e ≠ (shiftSite3D p.1 p.2.1.2, p.2.1.1) → e ≠ (p.1, p.2.1.2) → J e = 0)
    (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
      sqChar p V * sqChar p W / 16 := by
  rw [sector_square hM p.1 (ne_of_lt p.2.2) J h1 h2 h3 h4 h0 V W]
  simp only [sqChar, plaquetteHolonomy3D]
  ring

/-- The sum over the entries of the functions of the choice of a square. -/
theorem sum_feat_sqChar (hM : ∀ a, 2 ≤ M a) (p : Plaquette3D M) (J : Link3D M → ℕ)
    (h1 : J (p.1, p.2.1.1) = 1) (h2 : J (shiftSite3D p.1 p.2.1.1, p.2.1.2) = 1)
    (h3 : J (shiftSite3D p.1 p.2.1.2, p.2.1.1) = 1) (h4 : J (p.1, p.2.1.2) = 1)
    (h0 : ∀ e : Link3D M, e ≠ (p.1, p.2.1.1) → e ≠ (shiftSite3D p.1 p.2.1.1, p.2.1.2) →
      e ≠ (shiftSite3D p.1 p.2.1.2, p.2.1.1) → e ≠ (p.1, p.2.1.2) → J e = 0)
    (V W : Link3D M → SU2Group) :
    ∑ q : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
        ((feat J q V).re * (feat J q W).re + (feat J q V).im * (feat J q W).im) =
      sqChar p V * sqChar p W / 16 := by
  rw [← integral_prod_spinChar_eq_sum J V W]
  exact sector_sqChar hM p J h1 h2 h3 h4 h0 V W

/-! ## Section 3. The sector of a line of four steps on the slice of side four -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

theorem zmod_four_steps : ∀ t : ZMod (2 * 2),
    t + 1 ≠ t ∧ t + 1 + 1 ≠ t ∧ t + 1 + 1 + 1 ≠ t ∧ t + 1 + 1 + 1 + 1 = t := by decide

/-- On the slice of side four the fourth step of a line returns to its start. -/
theorem shift_four (s : Site3D M4) (a : Fin 3) :
    shiftSite3D (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) a = s := by
  funext c
  by_cases hc : c = a
  · rw [hc, shift_apply_self, shift_apply_self, shift_apply_self, shift_apply_self]
    exact (zmod_four_steps (s a)).2.2.2
  · rw [shift_apply_of_ne _ hc, shift_apply_of_ne _ hc, shift_apply_of_ne _ hc,
      shift_apply_of_ne _ hc]

/-- **The four sites of a line of four steps are different** on the slice of side four. -/
theorem line_sites (s : Site3D M4) (a : Fin 3) :
    s ≠ shiftSite3D s a ∧ s ≠ shiftSite3D (shiftSite3D s a) a ∧
      s ≠ shiftSite3D (shiftSite3D (shiftSite3D s a) a) a ∧
      shiftSite3D s a ≠ shiftSite3D (shiftSite3D s a) a ∧
      shiftSite3D s a ≠ shiftSite3D (shiftSite3D (shiftSite3D s a) a) a ∧
      shiftSite3D (shiftSite3D s a) a ≠ shiftSite3D (shiftSite3D (shiftSite3D s a) a) a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self]
    exact (zmod_four_steps (s a)).1
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self, shift_apply_self]
    exact (zmod_four_steps (s a)).2.1
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self, shift_apply_self, shift_apply_self]
    exact (zmod_four_steps (s a)).2.2.1
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self]
    exact (zmod_four_steps (shiftSite3D s a a)).1
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self, shift_apply_self]
    exact (zmod_four_steps (shiftSite3D s a a)).2.1
  · refine (site_ne_of_apply_ne a ?_).symm
    rw [shift_apply_self]
    exact (zmod_four_steps (shiftSite3D (shiftSite3D s a) a a)).1

/-- The member of the group along a line of four steps. -/
theorem walkVal_lineWalk_four (s : Site3D M4) (a : Fin 3)
    (V : Link3D M4 → SU2Group) :
    walkVal (lineWalk s a 4) V =
      V (s, a) * V (shiftSite3D s a, a) * V (shiftSite3D (shiftSite3D s a) a, a) *
        V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) := by
  change walkVal (((s, a), false) :: ((shiftSite3D s a, a), false) ::
    ((shiftSite3D (shiftSite3D s a) a, a), false) ::
    ((shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a), false) :: []) V = _
  rw [walkVal_cons, walkVal_cons, walkVal_cons, walkVal_cons]
  change V (s, a) * (V (shiftSite3D s a, a) * (V (shiftSite3D (shiftSite3D s a) a, a) *
    (V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) * 1))) = _
  group

/-- **The sector of a line of four steps** on the slice of side four. -/
theorem sector_line (s : Site3D M4) (a : Fin 3) (J : Link3D M4 → ℕ)
    (h1 : J (s, a) = 1) (h2 : J (shiftSite3D s a, a) = 1)
    (h3 : J (shiftSite3D (shiftSite3D s a) a, a) = 1)
    (h4 : J (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) = 1)
    (h0 : ∀ e : Link3D M4, e ≠ (s, a) → e ≠ (shiftSite3D s a, a) →
      e ≠ (shiftSite3D (shiftSite3D s a) a, a) →
      e ≠ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) → J e = 0)
    (V W : Link3D M4 → SU2Group) :
    ∫ τ, ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M4) =
      χ (walkVal (lineWalk s a 4) V) * χ (walkVal (lineWalk s a 4) W) / 16 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := line_sites s a
  have n12 : ((s, a) : Link3D M4) ≠ (shiftSite3D s a, a) := fun h ↦ h01 (congrArg Prod.fst h)
  have n13 : ((s, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D s a) a, a) := fun h ↦
    h02 (congrArg Prod.fst h)
  have n14 : ((s, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) :=
    fun h ↦ h03 (congrArg Prod.fst h)
  have n23 : ((shiftSite3D s a, a) : Link3D M4) ≠ (shiftSite3D (shiftSite3D s a) a, a) :=
    fun h ↦ h12 (congrArg Prod.fst h)
  have n24 : ((shiftSite3D s a, a) : Link3D M4) ≠
      (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) := fun h ↦
    h13 (congrArg Prod.fst h)
  have n34 : ((shiftSite3D (shiftSite3D s a) a, a) : Link3D M4) ≠
      (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) := fun h ↦
    h23 (congrArg Prod.fst h)
  have hprod : ∀ τ : Site3D M4 → SU2Group,
      ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) =
        χ (τ s * W (s, a) * (τ (shiftSite3D s a))⁻¹ * (V (s, a))⁻¹) *
          (χ (τ (shiftSite3D s a) * W (shiftSite3D s a, a) *
              (τ (shiftSite3D (shiftSite3D s a) a))⁻¹ * (V (shiftSite3D s a, a))⁻¹) *
            (χ (τ (shiftSite3D (shiftSite3D s a) a) * W (shiftSite3D (shiftSite3D s a) a, a) *
                (τ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a))⁻¹ *
                (V (shiftSite3D (shiftSite3D s a) a, a))⁻¹) *
              χ (τ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) *
                W (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) * (τ s)⁻¹ *
                (V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a))⁻¹))) := fun τ ↦ by
    rw [prod_four_of_support (fun e : Link3D M4 ↦ spinChar (J e) (linkArg τ V W e))
      n12 n13 n14 n23 n24 n34
      (fun e q1 q2 q3 q4 ↦ by simp only [h0 e q1 q2 q3 q4, spinChar_zero])]
    simp only [h1, h2, h3, h4, spinChar_one]
    have e4 : linkArg τ V W (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) =
        τ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) *
          W (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) * (τ s)⁻¹ *
          (V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a))⁻¹ := by
      change τ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) *
          W (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) *
          (τ (shiftSite3D (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) a))⁻¹ *
          (V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a))⁻¹ = _
      rw [shift_four s a]
    rw [e4]
    rfl
  have eV : (V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a))⁻¹ *
      (V (shiftSite3D (shiftSite3D s a) a, a))⁻¹ * (V (shiftSite3D s a, a))⁻¹ * (V (s, a))⁻¹ =
      (V (s, a) * V (shiftSite3D s a, a) * V (shiftSite3D (shiftSite3D s a) a, a) *
        V (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a))⁻¹ := by group
  simp only [hprod]
  rw [integral_four_chain h01 h02 h03 h12 h13 h23, eV, chi_inv, walkVal_lineWalk_four,
    walkVal_lineWalk_four]
  ring

/-- The sum over the entries of the functions of the choice of a line of four steps. -/
theorem sum_feat_lineChar (s : Site3D M4) (a : Fin 3) (J : Link3D M4 → ℕ)
    (h1 : J (s, a) = 1) (h2 : J (shiftSite3D s a, a) = 1)
    (h3 : J (shiftSite3D (shiftSite3D s a) a, a) = 1)
    (h4 : J (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) = 1)
    (h0 : ∀ e : Link3D M4, e ≠ (s, a) → e ≠ (shiftSite3D s a, a) →
      e ≠ (shiftSite3D (shiftSite3D s a) a, a) →
      e ≠ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) → J e = 0)
    (V W : Link3D M4 → SU2Group) :
    ∑ q : (∀ e : Link3D M4, Fin (J e + 1) × Fin (J e + 1)),
        ((feat J q V).re * (feat J q W).re + (feat J q V).im * (feat J q W).im) =
      χ (walkVal (lineWalk s a 4) V) * χ (walkVal (lineWalk s a 4) W) / 16 := by
  rw [← integral_prod_spinChar_eq_sum J V W]
  exact sector_line s a J h1 h2 h3 h4 h0 V W

end

end Aperanton.SectorsOfTheFourLinkWalks4D
