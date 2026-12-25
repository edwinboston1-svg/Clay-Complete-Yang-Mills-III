/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SectorsOfTheClosedWalksOfFourLinksInTheSpinExpansionOfTheLayerOfSU24D
import Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D

/-!
# The sector of a closed walk of any length through different sites in the spin expansion of the
# layer of SU(2)

WHAT IT BINDS. `χ`, the character of the defining representation of SU(2); a walk
`g : List (Link3D M × Bool)` with `stepSrc`, `stepDst`, `Chained` (root 2027) and the member
`walkVal g V` of the group along it; `linkArg τ V W e`, the member on the time-like plaquette
over the link `e` between the slices `V` and `W`; `spinChar`, `feat` and
`integral_prod_spinChar_eq_sum` of the spin expansion of the cut layer (root 2261); the
contraction of a site in the middle of a chain and the last site (`integral_contract_site`,
`integral_close_site` of root 2457).

WHAT IT PROVES.
* `stepFac`, `walkProd`: the factor `χ (τ (stepSrc x) * P x * (τ (stepDst x))⁻¹ * Q x)` of a
  step `x`, and the product of the factors of the steps of a walk.
* `integral_chain_walk`: A CHAIN ALONG A WALK. For a walk `g` from `b` to `c` whose steps start
  at different sites, none of them `a` or `c`, and a continuous function `R` of the gauge members
  that reads none of them: the integral of
  `χ (τ a * A * (τ b)⁻¹ * B) * (walkProd P Q τ g * R τ)` is `(1/2) ^ g.length` times the
  integral of `χ (τ a * (A * ∏ P) * (τ c)⁻¹ * (∏ Q reversed * B)) * R τ`.
* `integral_closed_walk`: for a closed walk of at least one step through different sites the
  integral of `walkProd P Q τ g` is `χ (∏ P) * χ (∏ Q reversed) / 2 ^ g.length`.
* `chi_linkArg_step`, `prod_spinChar_of_walk`: for the choice `J` of spins that is one on the
  links of a walk with no link twice and zero on every other link,
  `∏_e spinChar (J e) (linkArg τ V W e)` is the product of the factors of the steps with
  `P x` the member of `W` along the step and `Q x` the inverse of the member of `V` along it.
* `sector_closed_walk`: THE SECTOR OF A CLOSED WALK. For a closed walk `g` of at least one step
  through different sites and with no link twice, and its choice `J`: the mean over the gauge
  members of `∏_e spinChar (J e) (linkArg τ V W e)` is
  `χ (walkVal g V) * χ (walkVal g W) / 2 ^ g.length`.
* `sum_feat_closed_walk`: the sum over the entries `q` of
  `Re feat J q V · Re feat J q W + Im feat J q V · Im feat J q W` has the same value.

THE PROOF. Induction on the walk: the gauge member at the start of the first step of `g` enters
the link from `a` and that step and nothing else, so its mean joins the two into one link from
`a` with the members `A * P x` and `Q x * B` (root 2457), and the statement for the rest of the
walk applies. The last site is a mean over a conjugation. The product over all links is the
product over the links of the walk, the other factors being one; a step against the direction
of its link reads the character at the inverse.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `2 ^ (-n)` for `n` steps; at `n = 4` it is the
`1/16` of root 2458. With the coefficient `(2 t) ^ n` of the choice in the expansion of the cut
layer (`t` the level of the spin one half) the term of the walk is
`t ^ n χ (walkVal g V) χ (walkVal g W)`: at `t = 0.235263`, `1.6956e-4` at six steps and
`9.385e-6` at eight.

THE CONTROLS. A walk of two steps along one link and back passes through two different sites,
and its choice has one link with the spin one half: the mean of that single factor is zero while
`χ (1) ^ 2 / 4 = 1`; the hypothesis that no link occurs twice excludes it. A walk through one
site twice is excluded by the hypothesis on the starts of the steps: the contraction at that
site would meet four factors.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10` (root 2476): the two
sums it takes run over the choices of spins other than the 240 walks of four links; for the
choice of a closed walk of any length through different sites the term of the cut layer is the
product of the two characters of the walk with one coefficient, so its part in the two sums is
read from the character of the walk alone.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SectorOfAClosedWalkOfAnyLength4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_one)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (feat integral_prod_spinChar_eq_sum)
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D (chi_inv)
open Aperanton.ClosedChainOfCharactersContracted4D (continuous_chain integral_contract_site
  integral_close_site)
open Aperanton.SectorsOfTheFourLinkWalks4D (chi_linkArg_rev)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc
  stepDst Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal walkVal_cons dirVal)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The factors of the steps of a walk -/

section Plain

variable {M : Fin 3 → ℕ}

/-- The factor of a step of a walk: the character of a link of a chain from the start of the
step to its end, with the members `P x` and `Q x`. -/
def stepFac (P Q : Link3D M × Bool → SU2Group) (τ : Site3D M → SU2Group)
    (x : Link3D M × Bool) : ℝ :=
  χ (τ (stepSrc x) * P x * (τ (stepDst x))⁻¹ * Q x)

/-- The product of the factors of the steps of a walk. -/
def walkProd (P Q : Link3D M × Bool → SU2Group) (τ : Site3D M → SU2Group)
    (g : List (Link3D M × Bool)) : ℝ :=
  (g.map (stepFac P Q τ)).prod

theorem walkProd_nil (P Q : Link3D M × Bool → SU2Group) (τ : Site3D M → SU2Group) :
    walkProd P Q τ [] = 1 := rfl

theorem walkProd_cons (P Q : Link3D M × Bool → SU2Group) (τ : Site3D M → SU2Group)
    (x : Link3D M × Bool) (g : List (Link3D M × Bool)) :
    walkProd P Q τ (x :: g) = stepFac P Q τ x * walkProd P Q τ g := by
  unfold walkProd
  rw [List.map_cons, List.prod_cons]

theorem continuous_walkProd (P Q : Link3D M × Bool → SU2Group) :
    ∀ g : List (Link3D M × Bool),
      Continuous fun τ : Site3D M → SU2Group ↦ walkProd P Q τ g
  | [] => by
      simp only [walkProd_nil]
      exact continuous_const
  | x :: g => by
      simp only [walkProd_cons]
      exact (continuous_chain (stepSrc x) (stepDst x) (P x) (Q x)).mul
        (continuous_walkProd P Q g)

/-- The start of a walk to `c` whose steps do not start at `b` is not `b`, if `c` is not. -/
theorem start_ne_of_chained {b c : Site3D M} :
    ∀ (g : List (Link3D M × Bool)) (d : Site3D M), Chained d g c →
      (∀ y ∈ g, stepSrc y ≠ b) → c ≠ b → d ≠ b
  | [], d, h, _, hc => by
      have hdc : d = c := h
      rw [hdc]
      exact hc
  | y :: _, _, h, hy, _ => by
      obtain ⟨h1, -⟩ := h
      rw [← h1]
      exact hy y List.mem_cons_self

/-- The product of the factors of a walk does not read the gauge member at a site where no
step of it starts and it does not end. -/
theorem walkProd_update (P Q : Link3D M × Bool → SU2Group) {b c : Site3D M} :
    ∀ (g : List (Link3D M × Bool)) (d : Site3D M), Chained d g c →
      (∀ y ∈ g, stepSrc y ≠ b) → c ≠ b → ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      walkProd P Q (Function.update τ b u) g = walkProd P Q τ g
  | [], _, _, _, _, τ, u =>
      (walkProd_nil P Q (Function.update τ b u)).trans (walkProd_nil P Q τ).symm
  | y :: g, _, h, hy, hc, τ, u => by
      obtain ⟨-, h2⟩ := h
      have hs : stepSrc y ≠ b := hy y List.mem_cons_self
      have hd : stepDst y ≠ b :=
        start_ne_of_chained g (stepDst y) h2 (fun z hz ↦ hy z (List.mem_cons_of_mem y hz)) hc
      rw [walkProd_cons, walkProd_cons,
        walkProd_update P Q g (stepDst y) h2 (fun z hz ↦ hy z (List.mem_cons_of_mem y hz)) hc
          τ u]
      unfold stepFac
      rw [Function.update_of_ne hs, Function.update_of_ne hd]

/-- The product of the inverses of the members along a walk, read backwards, is the inverse of
the member along the walk. -/
theorem prod_reverse_inv_eq (V : Link3D M → SU2Group) :
    ∀ g : List (Link3D M × Bool),
      ((g.map fun y : Link3D M × Bool ↦ (dirVal y.2 (V y.1))⁻¹).reverse).prod =
        (walkVal g V)⁻¹
  | [] => by simp [walkVal]
  | x :: g => by
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        prod_reverse_inv_eq V g, walkVal_cons, mul_inv_rev]

/-- The character at the link of a step is the factor of the step, with the member of `W` along
the step and the inverse of the member of `V` along it. -/
theorem chi_linkArg_step (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group)
    (x : Link3D M × Bool) :
    χ (linkArg τ V W x.1) =
      stepFac (fun y : Link3D M × Bool ↦ dirVal y.2 (W y.1))
        (fun y : Link3D M × Bool ↦ (dirVal y.2 (V y.1))⁻¹) τ x := by
  obtain ⟨⟨s, d⟩, b⟩ := x
  cases b
  · rfl
  · have e : stepFac (fun y : Link3D M × Bool ↦ dirVal y.2 (W y.1))
        (fun y : Link3D M × Bool ↦ (dirVal y.2 (V y.1))⁻¹) τ ((s, d), true) =
        χ (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * ((V (s, d))⁻¹)⁻¹) := rfl
    rw [e, inv_inv]
    exact chi_linkArg_rev τ V W s d

/-- **The product over the links for the choice of a walk** with no link twice: the spin one
half on its links and the spin zero on every other link. -/
theorem prod_spinChar_of_walk [∀ a, NeZero (M a)] (g : List (Link3D M × Bool))
    (hl : (g.map Prod.fst).Nodup) (J : Link3D M → ℕ) (h1 : ∀ e ∈ g.map Prod.fst, J e = 1)
    (h0 : ∀ e, e ∉ g.map Prod.fst → J e = 0) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) :
    ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) =
      walkProd (fun y : Link3D M × Bool ↦ dirVal y.2 (W y.1))
        (fun y : Link3D M × Bool ↦ (dirVal y.2 (V y.1))⁻¹) τ g := by
  classical
  have hsub : ∏ e ∈ (g.map Prod.fst).toFinset, spinChar (J e) (linkArg τ V W e) =
      ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) :=
    Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ by
      rw [h0 e fun hm ↦ he (List.mem_toFinset.mpr hm), spinChar_zero]
  have hone : ∏ e ∈ (g.map Prod.fst).toFinset, spinChar (J e) (linkArg τ V W e) =
      ∏ e ∈ (g.map Prod.fst).toFinset, χ (linkArg τ V W e) :=
    Finset.prod_congr rfl fun e he ↦ by
      rw [h1 e (List.mem_toFinset.mp he), spinChar_one]
  rw [← hsub, hone, List.prod_toFinset _ hl, List.map_map]
  unfold walkProd
  exact congrArg List.prod (List.map_congr_left fun x _ ↦ chi_linkArg_step τ V W x)

end Plain

/-! ## Section 2. The chain along a walk and the closed walk -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **A chain along a walk.** The gauge members at the starts of the steps of the walk are
integrated one after the other; each joins two links into one, with the factor one half. -/
theorem integral_chain_walk (P Q : Link3D M × Bool → SU2Group) {a c : Site3D M}
    {R : (Site3D M → SU2Group) → ℝ} (hR : Continuous R) :
    ∀ (g : List (Link3D M × Bool)) (b : Site3D M) (A B : SU2Group), Chained b g c →
      (g.map stepSrc).Nodup → (∀ y ∈ g, stepSrc y ≠ a) → (∀ y ∈ g, stepSrc y ≠ c) →
      (∀ y ∈ g, ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
        R (Function.update τ (stepSrc y) u) = R τ) →
      ∫ τ, χ (τ a * A * (τ b)⁻¹ * B) * (walkProd P Q τ g * R τ)
          ∂(siteHaar3D SU2Group M) =
        (1 / 2) ^ g.length *
          ∫ τ, χ (τ a * (A * (g.map P).prod) * (τ c)⁻¹ * ((g.map Q).reverse.prod * B)) * R τ
            ∂(siteHaar3D SU2Group M)
  | [], b, A, B, h, _, _, _, _ => by
      have hbc : b = c := h
      subst hbc
      simp only [walkProd_nil, one_mul, List.map_nil, List.prod_nil, List.reverse_nil, mul_one,
        List.length_nil, pow_zero]
  | x :: g, b, A, B, h, hnd, ha, hc, hRr => by
      obtain ⟨h1, h2⟩ := h
      subst h1
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hx, hg⟩ := hnd
      have hxa : stepSrc x ≠ a := ha x List.mem_cons_self
      have hxc : stepSrc x ≠ c := hc x List.mem_cons_self
      have hgx : ∀ y ∈ g, stepSrc y ≠ stepSrc x := fun y hy e ↦
        hx (List.mem_map.mpr ⟨y, hy, e⟩)
      have hxd : stepSrc x ≠ stepDst x :=
        (start_ne_of_chained g (stepDst x) h2 hgx hxc.symm).symm
      have hR' : Continuous fun τ : Site3D M → SU2Group ↦ walkProd P Q τ g * R τ :=
        (continuous_walkProd P Q g).mul hR
      have hR'b : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
          walkProd P Q (Function.update τ (stepSrc x) u) g *
              R (Function.update τ (stepSrc x) u) =
            walkProd P Q τ g * R τ := fun τ u ↦ by
        rw [walkProd_update P Q g (stepDst x) h2 hgx hxc.symm τ u,
          hRr x List.mem_cons_self τ u]
      have hpt : ∀ τ : Site3D M → SU2Group,
          χ (τ a * A * (τ (stepSrc x))⁻¹ * B) * (walkProd P Q τ (x :: g) * R τ) =
            χ (τ a * A * (τ (stepSrc x))⁻¹ * B) *
              (χ (τ (stepSrc x) * P x * (τ (stepDst x))⁻¹ * Q x) *
                (walkProd P Q τ g * R τ)) := fun τ ↦ by
        rw [walkProd_cons]
        unfold stepFac
        ring
      have e1 : A * ((x :: g).map P).prod = A * P x * (g.map P).prod := by
        rw [List.map_cons, List.prod_cons, mul_assoc]
      have e2 : ((x :: g).map Q).reverse.prod * B = (g.map Q).reverse.prod * (Q x * B) := by
        rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc]
      simp only [hpt]
      refine (integral_contract_site hxa hxd A B (P x) (Q x) hR' hR'b).trans ?_
      rw [integral_chain_walk P Q hR g (stepDst x) (A * P x) (Q x * B) h2 hg
          (fun y hy ↦ ha y (List.mem_cons_of_mem x hy))
          (fun y hy ↦ hc y (List.mem_cons_of_mem x hy))
          (fun y hy ↦ hRr y (List.mem_cons_of_mem x hy)),
        e1, e2, List.length_cons, pow_succ]
      ring

/-- **A closed walk through different sites**: the mean over the gauge members of the product
of the factors of its steps. -/
theorem integral_closed_walk (P Q : Link3D M × Bool → SU2Group) {a : Site3D M}
    {x : Link3D M × Bool} {g : List (Link3D M × Bool)} (h : Chained a (x :: g) a)
    (hs : ((x :: g).map stepSrc).Nodup) :
    ∫ τ, walkProd P Q τ (x :: g) ∂(siteHaar3D SU2Group M) =
      χ (((x :: g).map P).prod) * χ (((x :: g).map Q).reverse.prod) /
        2 ^ (x :: g).length := by
  obtain ⟨h1, h2⟩ := h
  rw [List.map_cons, List.nodup_cons] at hs
  obtain ⟨hx, hg⟩ := hs
  have hga : ∀ y ∈ g, stepSrc y ≠ a := fun y hy e ↦
    hx (List.mem_map.mpr ⟨y, hy, e.trans h1.symm⟩)
  have hpt : ∀ τ : Site3D M → SU2Group, walkProd P Q τ (x :: g) =
      χ (τ a * P x * (τ (stepDst x))⁻¹ * Q x) * (walkProd P Q τ g * 1) := fun τ ↦ by
    rw [walkProd_cons, mul_one]
    unfold stepFac
    rw [h1]
  have h2n : (1 / 2 : ℝ) ^ g.length = 1 / 2 ^ g.length := one_div_pow 2 g.length
  simp only [hpt]
  rw [integral_chain_walk P Q (R := fun _ : Site3D M → SU2Group ↦ (1 : ℝ)) continuous_const g
    (stepDst x) (P x) (Q x) h2 hg hga hga fun _ _ _ _ ↦ rfl]
  simp only [mul_one, List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append,
    List.prod_nil, List.length_cons]
  rw [integral_close_site, h2n, pow_succ, div_mul_div_comm, one_mul]

/-- **The sector of a closed walk** of at least one step through different sites and with no
link twice: the product of the characters of the walk at the two slices over `2 ^ n`. -/
theorem sector_closed_walk {a : Site3D M} {g : List (Link3D M × Bool)} (hne : g ≠ [])
    (h : Chained a g a) (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup)
    (J : Link3D M → ℕ) (h1 : ∀ e ∈ g.map Prod.fst, J e = 1)
    (h0 : ∀ e, e ∉ g.map Prod.fst → J e = 0) (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
      χ (walkVal g V) * χ (walkVal g W) / 2 ^ g.length := by
  obtain ⟨x, g', rfl⟩ := List.exists_cons_of_ne_nil hne
  have eW : ((x :: g').map fun y : Link3D M × Bool ↦ dirVal y.2 (W y.1)).prod =
      walkVal (x :: g') W := rfl
  simp only [prod_spinChar_of_walk (x :: g') hl J h1 h0]
  rw [integral_closed_walk _ _ h hs, prod_reverse_inv_eq, chi_inv, eW]
  ring

/-- The sum over the entries of the functions of the choice of a closed walk. -/
theorem sum_feat_closed_walk {a : Site3D M} {g : List (Link3D M × Bool)} (hne : g ≠ [])
    (h : Chained a g a) (hs : (g.map stepSrc).Nodup) (hl : (g.map Prod.fst).Nodup)
    (J : Link3D M → ℕ) (h1 : ∀ e ∈ g.map Prod.fst, J e = 1)
    (h0 : ∀ e, e ∉ g.map Prod.fst → J e = 0) (V W : Link3D M → SU2Group) :
    ∑ q : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
        ((feat J q V).re * (feat J q W).re + (feat J q V).im * (feat J q W).im) =
      χ (walkVal g V) * χ (walkVal g W) / 2 ^ g.length := by
  rw [← integral_prod_spinChar_eq_sum J V W]
  exact sector_closed_walk hne h hs hl J h1 h0 V W

end

end Aperanton.SectorOfAClosedWalkOfAnyLength4D
