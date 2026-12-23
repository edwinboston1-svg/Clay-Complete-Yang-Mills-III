/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerOfSU2WithItsWeightCutAtASpinAndItsDistanceFromTheLayer4D
import Aperanton.MeanOverTheGaugeMembersOfAProductOfCharactersOfEverySpinOfBondsOfSU2IsNotNegative4D
import Aperanton.ProductFormOfTheSliceWeightOnMutuallyFreeLinksAndTheMeanOverOneLink4D

/-!
# The layer of SU(2) cut at a spin as a sum over the spins of the links of products of
# functions of one slice

WHAT IT BINDS. `cutL N κ V W`, the layer of Wilson's weight cut at the spin `N / 2` over the mean
of the weight, `cutCoef`, `linkArg` (the module of the cut layer); `spinRep m`, the
representation of the spin `m / 2`, with `spinRep_char`; `char_mul_inv` (the character of
`g h⁻¹` as a sum over the entries); `gauge3D`, the gauge members of the sites acting on a slice.

WHAT IT PROVES.
* `ent J p V`: for a spin `J e / 2` and an entry `p e` on every link, the product over the links
  of the entries of the representations at the members of the slice `V`.
  `feat J p V`: its mean over the gauge members of the sites, a function of one slice.
* `ofReal_prod_spinChar_eq`: the product over the links of the characters of `A e (B e)⁻¹` is
  the sum over the entries of `ent J p A` times the conjugate of `ent J p B`.
* `ofReal_integral_prod_spinChar`, `integral_prod_spinChar_eq_sum`: THE SECTOR OF A CHOICE OF
  SPINS IS A SUM OF PRODUCTS OF FUNCTIONS OF ONE SLICE. The mean over the gauge members of
  `∏_e χ_{J e} (linkArg τ V W e)` is `∑_p feat J p W · conj (feat J p V)`, and in real form
  `∑_p (Re feat J p V · Re feat J p W + Im feat J p V · Im feat J p W)`.
* `Idx M N`, `cf`, `ft`, `cutL_eq_sum`: THE EXPANSION. `cutL N κ V W = ∑_i cf κ i · ft i V · ft i W`
  over the finite set of the choices of a spin at most `N / 2` on every link, an entry on every
  link, and the real or the imaginary part; `cf κ i = ∏_e cutCoef (J e) κ` holds the whole
  dependence on the coupling, and the functions `ft i` do not depend on it.
* `continuous_ft`, `cutL_comm`.

THE PROOF. The mean over the gauge members `τ` is the double mean over `σ`, `τ` of the integrand
at `σ⁻¹ τ` (invariance of the Haar measure); a character is invariant under conjugation, so the
factor of the link `e` at `σ⁻¹ τ` is `χ ((τ · W)_e ((σ · V)_e)⁻¹)`, a sum over the entries of
`ρ((τ · W)_e)` times the conjugate of `ρ((σ · V)_e)`; the two means separate.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2) on the route of the
raised time coupling: the layers at two time couplings over one slice are sums over the same
functions `ft i` with the coefficients `cf x i` and `cf y i`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Aperanton.SpinExpansionOfTheCutLayerOfSU2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.PositivityOfTheSpinCharactersOfBonds4D (char_mul_inv)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (continuous_integral_compact_complex)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D

noncomputable section

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The entries on the links and their mean over the gauge members -/

/-- The product over the links of the entries of the representations of the spins at the
members of a slice. -/
def ent (J : Link3D M → ℕ) (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1))
    (V : Link3D M → SU2Group) : ℂ :=
  ∏ e : Link3D M, (spinRep (J e)).ρ (V e) (p e).1 (p e).2

theorem continuous_ent (J : Link3D M → ℕ) (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)) :
    Continuous (ent J p) := by
  have h : Continuous fun V : Link3D M → SU2Group ↦
      ∏ e : Link3D M, (spinRep (J e)).ρ (V e) (p e).1 (p e).2 :=
    continuous_finsetProd _ fun e _ ↦
      ((spinRep (J e)).ρ_cont (p e).1 (p e).2).comp (continuous_apply e)
  exact h

omit [∀ a, NeZero (M a)] in
theorem continuous_gauge3D_pair :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦ gauge3D q.2 q.1 := by
  refine continuous_pi fun e ↦ ?_
  have h : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      q.2 e.1 * q.1 e * (q.2 (shiftSite3D e.1 e.2))⁻¹ :=
    (((continuous_apply e.1).comp continuous_snd).mul
      ((continuous_apply e).comp continuous_fst)).mul
      ((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_snd).inv
  exact h

omit [∀ a, NeZero (M a)] in
theorem continuous_gauge3D_left (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ gauge3D τ V := by
  refine continuous_pi fun e ↦ ?_
  have h : Continuous fun τ : Site3D M → SU2Group ↦
      τ e.1 * V e * (τ (shiftSite3D e.1 e.2))⁻¹ :=
    ((continuous_apply e.1).mul continuous_const).mul
      (continuous_apply (shiftSite3D e.1 e.2)).inv
  exact h

/-- The mean over the gauge members of the product of the entries: a function of one slice. -/
def feat (J : Link3D M → ℕ) (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1))
    (V : Link3D M → SU2Group) : ℂ :=
  ∫ τ, ent J p (gauge3D τ V) ∂(siteHaar3D SU2Group M)

theorem continuous_feat (J : Link3D M → ℕ)
    (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)) : Continuous (feat J p) := by
  have h := continuous_integral_compact_complex (siteHaar3D SU2Group M)
    (fun (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) ↦ ent J p (gauge3D τ V))
    ((continuous_ent J p).comp continuous_gauge3D_pair)
  exact h

/-! ## Section 2. The sector of a choice of spins -/

/-- The product over the links of the characters of `A e (B e)⁻¹` is the sum over the entries
of the products of the entries at `A` times the conjugates of the products at `B`. -/
theorem ofReal_prod_spinChar_eq (J : Link3D M → ℕ) (A B : Link3D M → SU2Group) :
    ((∏ e : Link3D M, spinChar (J e) (A e * (B e)⁻¹) : ℝ) : ℂ) =
      ∑ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)), ent J p A * conj (ent J p B) := by
  have h : ∀ e : Link3D M, ((spinChar (J e) (A e * (B e)⁻¹) : ℝ) : ℂ) =
      ∑ q : Fin (J e + 1) × Fin (J e + 1),
        (spinRep (J e)).ρ (A e) q.1 q.2 * conj ((spinRep (J e)).ρ (B e) q.1 q.2) := fun e ↦ by
    rw [← spinRep_char, char_mul_inv]
  rw [Complex.ofReal_prod]
  simp only [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold ent
  rw [map_prod, ← Finset.prod_mul_distrib]

omit [∀ a, NeZero (M a)] in
/-- The character of the member of a link at the gauge members `σ⁻¹ τ`. -/
theorem spinChar_linkArg_translate (m : ℕ) (σ τ : Site3D M → SU2Group)
    (V W : Link3D M → SU2Group) (e : Link3D M) :
    spinChar m (linkArg (σ⁻¹ * τ) V W e) =
      spinChar m (gauge3D τ W e * (gauge3D σ V e)⁻¹) := by
  have h : linkArg (σ⁻¹ * τ) V W e =
      (σ e.1)⁻¹ * (gauge3D τ W e * (gauge3D σ V e)⁻¹) * ((σ e.1)⁻¹)⁻¹ := by
    simp only [linkArg, gauge3D, Pi.mul_apply, Pi.inv_apply]
    group
  rw [h, spinChar_conj]

/-- **The sector of a choice of spins is a sum of products of functions of one slice.** -/
theorem ofReal_integral_prod_spinChar (J : Link3D M → ℕ) (V W : Link3D M → SU2Group) :
    ((∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) =
      ∑ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
        feat J p W * conj (feat J p V) := by
  let _inst : Measure.IsMulLeftInvariant (siteHaar3D SU2Group M) := by
    unfold siteHaar3D; infer_instance
  have hi1 : ∀ (σ : Site3D M → SU2Group)
      (p : ∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
      Integrable (fun τ : Site3D M → SU2Group ↦
        ent J p (gauge3D τ W) * conj (ent J p (gauge3D σ V))) (siteHaar3D SU2Group M) :=
    fun σ p ↦ (((continuous_ent J p).comp (continuous_gauge3D_left W)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : ∀ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
      Integrable (fun σ : Site3D M → SU2Group ↦
        feat J p W * conj (ent J p (gauge3D σ V))) (siteHaar3D SU2Group M) :=
    fun p ↦ (continuous_const.mul (Complex.continuous_conj.comp
      ((continuous_ent J p).comp (continuous_gauge3D_left V)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  -- the mean over `τ` at every `σ`
  have hσ : ∀ σ : Site3D M → SU2Group,
      ((∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)
          ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) =
        ∑ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
          feat J p W * conj (ent J p (gauge3D σ V)) := by
    intro σ
    rw [← integral_mul_left_eq_self (μ := siteHaar3D SU2Group M)
      (fun τ : Site3D M → SU2Group ↦ ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)) σ⁻¹,
      ← integral_complex_ofReal]
    have e1 : ∀ τ : Site3D M → SU2Group,
        ((∏ e : Link3D M, spinChar (J e) (linkArg (σ⁻¹ * τ) V W e) : ℝ) : ℂ) =
          ∑ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
            ent J p (gauge3D τ W) * conj (ent J p (gauge3D σ V)) := fun τ ↦ by
      simp only [spinChar_linkArg_translate]
      exact ofReal_prod_spinChar_eq J (gauge3D τ W) (gauge3D σ V)
    simp only [e1]
    rw [integral_finsetSum _ fun p _ ↦ hi1 σ p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_mul_const]
    rfl
  -- the mean over `σ`
  have hc : ((∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)
      ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) =
      ∫ _σ : Site3D M → SU2Group, ((∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)
        ∂(siteHaar3D SU2Group M) : ℝ) : ℂ) ∂(siteHaar3D SU2Group M) := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hc, integral_congr_ae (Filter.Eventually.of_forall hσ),
    integral_finsetSum _ fun p _ ↦ hi2 p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, integral_conj]
  rfl

/-- **The sector of a choice of spins, in real form.** -/
theorem integral_prod_spinChar_eq_sum (J : Link3D M → ℕ) (V W : Link3D M → SU2Group) :
    ∫ τ, ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M) =
      ∑ p : (∀ e : Link3D M, Fin (J e + 1) × Fin (J e + 1)),
        ((feat J p V).re * (feat J p W).re + (feat J p V).im * (feat J p W).im) := by
  have h := congrArg Complex.re (ofReal_integral_prod_spinChar J V W)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ## Section 3. The expansion of the cut layer -/

/-- The index set of the expansion: a spin at most `N / 2` on every link, an entry of the
representation of that spin on every link, and the real or the imaginary part. -/
abbrev Idx (M : Fin 3 → ℕ) (N : ℕ) : Type :=
  Σ J : Link3D M → Fin (N + 1),
    (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool

/-- The coefficient of an index: the product over the links of the coefficients of the spins. -/
def cf (κ : ℝ) {N : ℕ} (i : Idx M N) : ℝ := ∏ e : Link3D M, cutCoef (i.1 e) κ

/-- The function of one slice of an index. -/
def ft {N : ℕ} (i : Idx M N) (V : Link3D M → SU2Group) : ℝ :=
  bif i.2.2 then (feat (fun e ↦ (i.1 e : ℕ)) i.2.1 V).im
  else (feat (fun e ↦ (i.1 e : ℕ)) i.2.1 V).re

theorem cf_mk (κ : ℝ) {N : ℕ} (J : Link3D M → Fin (N + 1))
    (b : (∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1)) × Bool) :
    cf κ (⟨J, b⟩ : Idx M N) = ∏ e : Link3D M, cutCoef (J e) κ := rfl

theorem ft_mk_true {N : ℕ} (J : Link3D M → Fin (N + 1))
    (p : ∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1))
    (V : Link3D M → SU2Group) :
    ft (⟨J, p, true⟩ : Idx M N) V = (feat (fun e ↦ (J e : ℕ)) p V).im := rfl

theorem ft_mk_false {N : ℕ} (J : Link3D M → Fin (N + 1))
    (p : ∀ e : Link3D M, Fin ((J e : ℕ) + 1) × Fin ((J e : ℕ) + 1))
    (V : Link3D M → SU2Group) :
    ft (⟨J, p, false⟩ : Idx M N) V = (feat (fun e ↦ (J e : ℕ)) p V).re := rfl

theorem continuous_ft {N : ℕ} (i : Idx M N) : Continuous (ft i) := by
  obtain ⟨J, p, b⟩ := i
  cases b
  · exact Complex.continuous_re.comp (continuous_feat (fun e ↦ (J e : ℕ)) p)
  · exact Complex.continuous_im.comp (continuous_feat (fun e ↦ (J e : ℕ)) p)

/-- **The expansion of the layer of the cut weight.** -/
theorem cutL_eq_sum (N : ℕ) (κ : ℝ) (V W : Link3D M → SU2Group) :
    cutL N κ V W = ∑ i : Idx M N, cf κ i * (ft i V * ft i W) := by
  have e1 : ∀ τ : Site3D M → SU2Group,
      ∏ e : Link3D M, cutW N κ (linkArg τ V W e) =
        ∑ J : Link3D M → Fin (N + 1), (∏ e : Link3D M, cutCoef (J e) κ) *
          ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e) := fun τ ↦ by
    unfold cutW
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  have hint : ∀ J : Link3D M → Fin (N + 1),
      Integrable (fun τ : Site3D M → SU2Group ↦ (∏ e : Link3D M, cutCoef (J e) κ) *
        ∏ e : Link3D M, spinChar (J e) (linkArg τ V W e)) (siteHaar3D SU2Group M) :=
    fun J ↦ (continuous_const.mul (continuous_finsetProd _ fun e _ ↦
      (continuous_spinChar _).comp
        (continuous_linkArg_gauge V W e))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  unfold cutL
  simp only [e1]
  rw [integral_finsetSum _ fun J _ ↦ hint J, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, integral_prod_spinChar_eq_sum (fun e ↦ (J e : ℕ)) V W, Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool, cf_mk, cf_mk, ft_mk_true, ft_mk_true, ft_mk_false, ft_mk_false]
  ring

/-- The layer of the cut weight is symmetric. -/
theorem cutL_comm (N : ℕ) (κ : ℝ) (V W : Link3D M → SU2Group) :
    cutL N κ V W = cutL N κ W V := by
  rw [cutL_eq_sum, cutL_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end

end Aperanton.SpinExpansionOfTheCutLayerOfSU2
