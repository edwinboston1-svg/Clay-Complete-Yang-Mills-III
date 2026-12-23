/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerOfSU2CutAtASpinAsASumOverTheSpinsOfTheLinksOfProductsOfFunctionsOfOneSlice4D

/-!
# The functions of the spin expansion of the layer of SU(2) vanish at a site with one link of
# a spin above zero

WHAT IT BINDS. `feat J p`, `ft i`, `Idx M N` of the module of the spin expansion of the cut
layer; `linkArg`; `spinRep`, `spinChar`; the Haar measure of the gauge members of the sites.

WHAT IT PROVES.
* `Pendant J`: a choice of spins `J` on the links has a pendant site: a site `s` and a link `e₀`
  with `J e₀ ≠ 0` that has exactly one end at `s`, while no other link of a spin above zero has
  an end at `s`.
* `integral_spinChar_mul_mul`, `integral_spinChar_mul_inv_mul`: for a spin above zero the Haar
  integrals of `χ_m (a u b)` and of `χ_m (a u⁻¹ b)` over `u` are zero.
* `integral_sector_of_pendant`: THE SECTOR OF A CHOICE OF SPINS WITH A PENDANT SITE IS ZERO: the
  mean over the gauge members of `∏_e χ_{J e} (linkArg τ V W e)` is zero for all slices `V`, `W`.
* `feat_eq_zero_of_pendant`, `ft_eq_zero_of_pendant`: the functions of one slice of such a
  choice are zero.
* `spinRep_apply_of_eq_zero`: the entry of the representation of the spin zero is one.
  `feat_eq_of_spins_zero`, `ft_const_of_spins_zero`: the functions of the choice of the spin zero
  on every link are constant.

THE PROOF. The gauge member at the site `s` is integrated first (`integral_site`); the factor of
every other link does not hold it (the link does not meet `s`, or its spin is zero and its
character is one), and the factor of `e₀` is `χ_m (u · )` or `χ_m ( · u⁻¹ · )` in the member `u`
at `s`, whose mean over `u` is zero. The functions `feat J p V` then
vanish because the sector at `W = V` is the sum of the squares of their sizes.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2) on the route of the
raised time coupling: in the comparison of the layers at two time couplings the choices of spins
that count are those with no pendant site and a spin above zero somewhere; on a slice their
links of a spin above zero are at least as many as the shortest closed walk.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SpinExpansionOfTheCutLayerOfSU2
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (integral_site)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The Haar means of a character of a spin above zero -/

theorem integral_spinChar_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    ∫ g, spinChar m g ∂(probHaar SU2Group) = 0 := by
  have h := integral_spinChar_mul_of_ne (m := m) (n := 0) hm
  simp only [spinChar_zero, mul_one] at h
  exact h

theorem integral_spinChar_mul_mul {m : ℕ} (hm : m ≠ 0) (a b : SU2Group) :
    ∫ u, spinChar m (a * u * b) ∂(probHaar SU2Group) = 0 := by
  have h1 : ∫ u, spinChar m (a * u * b) ∂(probHaar SU2Group) =
      ∫ u, spinChar m (u * b) ∂(probHaar SU2Group) :=
    integral_mul_left_eq_self (μ := probHaar SU2Group) (fun v : SU2Group ↦ spinChar m (v * b)) a
  have h2 : ∫ u, spinChar m (u * b) ∂(probHaar SU2Group) =
      ∫ u, spinChar m u ∂(probHaar SU2Group) :=
    integral_mul_right_eq_self (μ := probHaar SU2Group) (fun v : SU2Group ↦ spinChar m v) b
  rw [h1, h2, integral_spinChar_of_ne_zero hm]

theorem integral_spinChar_mul_inv_mul {m : ℕ} (hm : m ≠ 0) (a b : SU2Group) :
    ∫ u, spinChar m (a * u⁻¹ * b) ∂(probHaar SU2Group) = 0 := by
  have h1 : ∫ u, spinChar m (a * u⁻¹ * b) ∂(probHaar SU2Group) =
      ∫ u, spinChar m (a * u * b) ∂(probHaar SU2Group) :=
    integral_inv_eq_self (fun v : SU2Group ↦ spinChar m (a * v * b)) (probHaar SU2Group)
  rw [h1, integral_spinChar_mul_mul hm]

/-- The entry of the representation of the spin zero is one. -/
theorem spinRep_apply_of_eq_zero {m : ℕ} (hm : m = 0) (x : SU2Group) (i j : Fin (m + 1)) :
    (spinRep m).ρ x i j = 1 := by
  subst hm
  have h := spinRep_char 0 x
  have h1 : (spinRep 0).char x = (spinRep 0).ρ x 0 0 := Matrix.trace_fin_one _
  rw [h1, spinChar_zero, Complex.ofReal_one] at h
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  rw [hi, hj]
  exact h

/-! ## Section 2. A choice of spins with a pendant site -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- A choice of spins with a pendant site: a site `s` and a link `e₀` of a spin above zero with
exactly one end at `s`, no other link of a spin above zero having an end at `s`. -/
def Pendant (J : Link3D M → ℕ) : Prop :=
  ∃ (s : Site3D M) (e₀ : Link3D M), J e₀ ≠ 0 ∧
    ((e₀.1 = s ∧ shiftSite3D e₀.1 e₀.2 ≠ s) ∨ (e₀.1 ≠ s ∧ shiftSite3D e₀.1 e₀.2 = s)) ∧
    ∀ e : Link3D M, e ≠ e₀ → J e ≠ 0 → e.1 ≠ s ∧ shiftSite3D e.1 e.2 ≠ s

/-- The product over the links of the characters of the spins at the members of the links. -/
def sector (J : Link3D M → ℕ) (V W : Link3D M → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)

theorem continuous_sector (J : Link3D M → ℕ) (V W : Link3D M → SU2Group) :
    Continuous (sector J V W) := by
  have h : Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) :=
    continuous_finsetProd _ fun e _ ↦
      (continuous_spinChar _).comp (continuous_linkArg_gauge V W e)
  exact h

omit [∀ a, NeZero (M a)] in
/-- The member of a link with no end at `s` does not see the gauge member at `s`. -/
theorem linkArg_update_of_ne {s : Site3D M} (u : SU2Group) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) {e : Link3D M} (h1 : e.1 ≠ s)
    (h2 : shiftSite3D e.1 e.2 ≠ s) :
    linkArg (Function.update τ s u) V W e = linkArg τ V W e := by
  unfold linkArg
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

omit [∀ a, NeZero (M a)] in
/-- The member of a link that starts at `s` and does not end there. -/
theorem linkArg_update_source {s : Site3D M} (u : SU2Group) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) {e : Link3D M} (h1 : e.1 = s)
    (h2 : shiftSite3D e.1 e.2 ≠ s) :
    linkArg (Function.update τ s u) V W e =
      1 * u * (W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) := by
  have hgs : Function.update τ s u e.1 = u := by
    rw [h1]
    exact Function.update_self s u τ
  unfold linkArg
  rw [hgs, Function.update_of_ne h2]
  group

omit [∀ a, NeZero (M a)] in
/-- The member of a link that ends at `s` and does not start there. -/
theorem linkArg_update_target {s : Site3D M} (u : SU2Group) (τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) {e : Link3D M} (h1 : e.1 ≠ s)
    (h2 : shiftSite3D e.1 e.2 = s) :
    linkArg (Function.update τ s u) V W e = (τ e.1 * W e) * u⁻¹ * (V e)⁻¹ := by
  have hgt : Function.update τ s u (shiftSite3D e.1 e.2) = u := by
    rw [h2]
    exact Function.update_self s u τ
  unfold linkArg
  rw [Function.update_of_ne h1, hgt]

omit [∀ a, NeZero (M a)] in
/-- The mean over the gauge member at the pendant site of the factor of its link is zero. -/
theorem integral_spinChar_linkArg_update {m : ℕ} (hm : m ≠ 0) {s : Site3D M}
    {e₀ : Link3D M}
    (hends : (e₀.1 = s ∧ shiftSite3D e₀.1 e₀.2 ≠ s) ∨ (e₀.1 ≠ s ∧ shiftSite3D e₀.1 e₀.2 = s))
    (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group) :
    ∫ u, spinChar m (linkArg (Function.update τ s u) V W e₀) ∂(probHaar SU2Group) = 0 := by
  rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
  · have h1 : ∀ u : SU2Group, linkArg (Function.update τ s u) V W e₀ =
        1 * u * (W e₀ * (τ (shiftSite3D e₀.1 e₀.2))⁻¹ * (V e₀)⁻¹) :=
      fun u ↦ linkArg_update_source u τ V W hsrc htgt
    simp only [h1]
    exact integral_spinChar_mul_mul hm 1 _
  · have h1 : ∀ u : SU2Group, linkArg (Function.update τ s u) V W e₀ =
        (τ e₀.1 * W e₀) * u⁻¹ * (V e₀)⁻¹ :=
      fun u ↦ linkArg_update_target u τ V W hsrc htgt
    simp only [h1]
    exact integral_spinChar_mul_inv_mul hm _ _

/-- The product over the links at the gauge members changed at the pendant site: the factor of
the link of the pendant site times the factors of the other links, unchanged. -/
theorem sector_update {J : Link3D M → ℕ} {s : Site3D M} {e₀ : Link3D M}
    (hoth : ∀ e : Link3D M, e ≠ e₀ → J e ≠ 0 → e.1 ≠ s ∧ shiftSite3D e.1 e.2 ≠ s)
    (V W : Link3D M → SU2Group) (u : SU2Group) (τ : Site3D M → SU2Group) :
    sector J V W (Function.update τ s u) =
      spinChar (J e₀) (linkArg (Function.update τ s u) V W e₀) *
        ∏ e ∈ Finset.univ.erase e₀, spinChar (J e) (linkArg τ V W e) := by
  classical
  have hprod : ∏ e ∈ Finset.univ.erase e₀,
      spinChar (J e) (linkArg (Function.update τ s u) V W e) =
      ∏ e ∈ Finset.univ.erase e₀, spinChar (J e) (linkArg τ V W e) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    by_cases h0 : J e = 0
    · rw [h0, spinChar_zero, spinChar_zero]
    · obtain ⟨h1, h2⟩ := hoth e (Finset.ne_of_mem_erase he) h0
      rw [linkArg_update_of_ne u τ V W h1 h2]
  unfold sector
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀), hprod]

/-- **The sector of a choice of spins with a pendant site is zero.** -/
theorem integral_sector_of_pendant {J : Link3D M → ℕ} (hJ : Pendant J)
    (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) = 0 := by
  obtain ⟨s, e₀, hm, hends, hoth⟩ := hJ
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ u, sector J V W (Function.update τ s u) ∂(probHaar SU2Group) = 0 := fun τ ↦ by
    simp only [sector_update hoth V W]
    rw [integral_mul_const, integral_spinChar_linkArg_update hm hends τ V W, zero_mul]
  have h := integral_site s (continuous_sector J V W)
  simp only [hin, integral_zero] at h
  exact h

/-- **The functions of one slice of a choice of spins with a pendant site are zero.** -/
theorem feat_eq_zero_of_pendant {J : Link3D M → ℕ} (hJ : Pendant J)
    (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)) (V : Link3D M → SU2Group) :
    feat J p V = 0 := by
  have h := ofReal_integral_prod_spinChar J V V
  rw [integral_sector_of_pendant hJ V V, Complex.ofReal_zero] at h
  simp only [Complex.mul_conj] at h
  rw [← Complex.ofReal_sum, eq_comm, Complex.ofReal_eq_zero] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ Complex.normSq_nonneg _).mp h p
    (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp h2

theorem ft_eq_zero_of_pendant {N : ℕ} (i : Idx M N) (hp : Pendant fun e ↦ (i.1 e : ℕ))
    (V : Link3D M → SU2Group) : ft i V = 0 := by
  obtain ⟨J, p, b⟩ := i
  cases b
  · rw [ft_mk_false, feat_eq_zero_of_pendant hp, Complex.zero_re]
  · rw [ft_mk_true, feat_eq_zero_of_pendant hp, Complex.zero_im]

/-! ## Section 3. The choice of the spin zero on every link -/

theorem ent_eq_of_spins_zero {J : Link3D M → ℕ} (hJ : ∀ e, J e = 0)
    (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)) (A B : Link3D M → SU2Group) :
    ent J p A = ent J p B := by
  unfold ent
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [spinRep_apply_of_eq_zero (hJ e), spinRep_apply_of_eq_zero (hJ e)]

theorem feat_eq_of_spins_zero {J : Link3D M → ℕ} (hJ : ∀ e, J e = 0)
    (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)) (V V' : Link3D M → SU2Group) :
    feat J p V = feat J p V' := by
  unfold feat
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦
    ent_eq_of_spins_zero hJ p (gauge3D τ V) (gauge3D τ V'))

/-- The functions of one slice of the choice of the spin zero on every link are constant. -/
theorem ft_const_of_spins_zero {N : ℕ} (i : Idx M N) (h0 : ∀ e, (i.1 e : ℕ) = 0) :
    ∃ c₀ : ℝ, ∀ V : Link3D M → SU2Group, ft i V = c₀ := by
  obtain ⟨J, p, b⟩ := i
  refine ⟨ft (⟨J, p, b⟩ : Idx M N) (fun _ ↦ 1), fun V ↦ ?_⟩
  cases b
  · rw [ft_mk_false, ft_mk_false, feat_eq_of_spins_zero h0 p V (fun _ ↦ 1)]
  · rw [ft_mk_true, ft_mk_true, feat_eq_of_spins_zero h0 p V (fun _ ↦ 1)]

end Slice

end

end Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2
