import Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D

/-!
# The repeated spins on a single four-bond support

Use the site contractions for four-link walks with the spin left free.
The character in the second argument has the reversed orientation before
the final inversion. All polynomial spatial factors remain inside the
same normalized covariance.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
open scoped Matrix

namespace Aperanton.WilsonHaarContraction4D.FourBondSpins

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (integral_site)
open Aperanton.SectorsOfTheFourLinkWalks4D (prod_four_of_support square_sites line_sites
  shift_four walkVal_lineWalk_four)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam lineSite
  continuous_walkFam card_plaquettes_side_four card_lines_side_four)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks sqLinks lnLinks sq_links_ne
  ln_links_ne walkJ_val_of_mem walkJ_val_of_not_mem)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.WilsonHaarContraction4D.SixRows
open private oneSpin spin_join scalar_eigen cell_price feature_price cInt density_nn
  sp_ct fluctuation_cost fluctuation from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private four_walk_size winding_replacement from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D

noncomputable section
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D M4 → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group M4
local notation "μH" => probHaar SU2Group

section
variable (j : ℕ)
local notation "χ" => spinChar j
local notation "dimR" => ((j : ℝ) + 1)
local notation "Rj" => spinRep j

private lemma rotate (a b : SU2Group) : χ (a * b) = χ (b * a) := by
  simpa only [← mul_assoc,mul_inv_cancel_right] using spinChar_conj j a (b * a)

private lemma conjugated (A B : SU2Group) :
    ∫ u, χ (u * A * u⁻¹ * B) ∂μH = χ A * χ B / dimR := by
  have hirr := spinRep_isSchurIrreducible j
  have hexpand : ∀ x : SU2Group, (Rj).char (x * A * x⁻¹ * B) =
      ∑ i : Fin (j+1), ∑ k : Fin (j+1),
        ((Rj).ρ x * (Rj).ρ A * ((Rj).ρ x)ᴴ) i k * (Rj).ρ B k i := by
    intro x
    unfold ContUnitaryRep.char
    rw [(Rj).ρ_mul, (Rj).ρ_mul, (Rj).ρ_mul, (Rj).ρ_inv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hC : ∫ x, (Rj).char (x * A * x⁻¹ * B) ∂μH =
      (Rj).char A / ((j+1 : ℕ) : ℂ) * (Rj).char B := by
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun i x ↦ ∑ k : Fin (j+1),
        ((Rj).ρ x * (Rj).ρ A * ((Rj).ρ x)ᴴ) i k * (Rj).ρ B k i)
      (fun i _ ↦ integrable_finsetSum _ fun k _ ↦
        (continuous_integrable_probHaar
          (continuous_sandwich_entry Rj Rj ((Rj).ρ A) i k)).mul_const _)]
    have hinner : (∑ i : Fin (j+1), ∫ x : SU2Group, (∑ k : Fin (j+1),
        ((Rj).ρ x * (Rj).ρ A * ((Rj).ρ x)ᴴ) i k * (Rj).ρ B k i)
          ∂μH) =
        (haarIntertwiner Rj Rj ((Rj).ρ A) * (Rj).ρ B).trace := by
      change (∑ i : Fin (j+1), ∫ x : SU2Group, (∑ k : Fin (j+1),
          ((Rj).ρ x * (Rj).ρ A * ((Rj).ρ x)ᴴ) i k * (Rj).ρ B k i)
            ∂μH) =
        ∑ i : Fin (j+1), ∑ k : Fin (j+1),
          haarIntertwiner Rj Rj ((Rj).ρ A) i k * (Rj).ρ B k i
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ
        (f := fun k x ↦
          ((Rj).ρ x * (Rj).ρ A * ((Rj).ρ x)ᴴ) i k * (Rj).ρ B k i)
        (fun k _ ↦ (continuous_integrable_probHaar
          (continuous_sandwich_entry Rj Rj ((Rj).ρ A) i k)).mul_const _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_mul_const]
      rfl
    rw [hinner, haar_conj_intertwiner_scalar (by omega : 0 < j+1) Rj hirr A,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rfl
  have e1 : (fun x : SU2Group ↦ (Rj).char (x * A * x⁻¹ * B)) =
      fun x ↦ ((χ (x * A * x⁻¹ * B) : ℝ) : ℂ) := by
    funext x
    exact spinRep_char j _
  have hof : ∫ x, ((χ (x * A * x⁻¹ * B) : ℝ) : ℂ) ∂μH =
      ((∫ x, χ (x * A * x⁻¹ * B) ∂μH : ℝ) : ℂ) := integral_ofReal
  rw [e1, hof, spinRep_char j A, spinRep_char j B] at hC
  have h3 : ((∫ u, χ (u * A * u⁻¹ * B) ∂μH : ℝ) : ℂ) = ((χ A * χ B / dimR : ℝ) : ℂ) := by
    rw [hC]
    push_cast
    ring
  exact_mod_cast h3

private lemma joined (P B Q : SU2Group) :
    ∫ u, χ (P * u⁻¹ * B) * χ (u * Q) ∂μH = χ (B * P * Q) / dimR := by
  have he (u : SU2Group) : χ (P * u⁻¹ * B) = χ (u * (B * P)⁻¹) := by
    rw [rotate j _ B,← mul_assoc,← spinChar_inv j (B * P * u⁻¹),mul_inv_rev,inv_inv]
  simp_rw [he]
  simpa only [ite_true,eq_self,inv_inv] using spin_join j j (B * P) Q⁻¹


variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [∀ a, NeZero (M a)] in
private lemma continuous_chain (a c : Site3D M) (A B : SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ χ (τ a * A * (τ c)⁻¹ * B) :=
  (continuous_spinChar j).comp
    ((((continuous_apply a).mul continuous_const).mul (continuous_apply c).inv).mul
      continuous_const)

private lemma integral_contract_site {a b c : Site3D M} (hba : b ≠ a) (hbc : b ≠ c)
    (A B C D : SU2Group) {R : (Site3D M → SU2Group) → ℝ} (hR : Continuous R)
    (hRb : ∀ (τ : Site3D M → SU2Group) (u : SU2Group), R (Function.update τ b u) = R τ) :
    ∫ τ, χ (τ a * A * (τ b)⁻¹ * B) * (χ (τ b * C * (τ c)⁻¹ * D) * R τ)
        ∂(siteHaar3D SU2Group M) =
      1 / dimR * ∫ τ, χ (τ a * (A * C) * (τ c)⁻¹ * (D * B)) * R τ ∂(siteHaar3D SU2Group M) := by
  have hH : Continuous fun τ : Site3D M → SU2Group ↦
      χ (τ a * A * (τ b)⁻¹ * B) * (χ (τ b * C * (τ c)⁻¹ * D) * R τ) :=
    (continuous_chain j a b A B).mul ((continuous_chain j b c C D).mul hR)
  rw [integral_site b hH, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hin : ∀ u : SU2Group,
      χ (Function.update τ b u a * A * (Function.update τ b u b)⁻¹ * B) *
          (χ (Function.update τ b u b * C * (Function.update τ b u c)⁻¹ * D) *
            R (Function.update τ b u)) =
        χ (τ a * A * u⁻¹ * B) * χ (u * (C * (τ c)⁻¹ * D)) * R τ := fun u ↦ by
    have e0 : u * C * (τ c)⁻¹ * D = u * (C * (τ c)⁻¹ * D) := by group
    rw [Function.update_self, Function.update_of_ne hba.symm, Function.update_of_ne hbc.symm,
      hRb, e0]
    ring
  simp only [hin]
  rw [integral_mul_const, joined j (τ a * A) B (C * (τ c)⁻¹ * D)]
  have e : χ (B * (τ a * A) * (C * (τ c)⁻¹ * D)) =
      χ (τ a * (A * C) * (τ c)⁻¹ * (D * B)) := by
    have e1 : B * (τ a * A) * (C * (τ c)⁻¹ * D) = B * (τ a * (A * C) * (τ c)⁻¹ * D) := by
      group
    have e2 : τ a * (A * C) * (τ c)⁻¹ * D * B = τ a * (A * C) * (τ c)⁻¹ * (D * B) := by group
    rw [e1, rotate j B, e2]
  rw [e]
  ring

private lemma integral_contract_site_pair {a b : Site3D M} (hba : b ≠ a) (A B C D : SU2Group) :
    ∫ τ, χ (τ a * A * (τ b)⁻¹ * B) * χ (τ b * C * (τ a)⁻¹ * D) ∂(siteHaar3D SU2Group M) =
      1 / dimR * ∫ τ, χ (τ a * (A * C) * (τ a)⁻¹ * (D * B)) ∂(siteHaar3D SU2Group M) := by
  have h := integral_contract_site j hba hba A B C D
    (R := fun _ : Site3D M → SU2Group ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
  simpa only [mul_one] using h

private lemma integral_close_site (a : Site3D M) (A B : SU2Group) :
    ∫ τ, χ (τ a * A * (τ a)⁻¹ * B) ∂(siteHaar3D SU2Group M) = χ A * χ B / dimR := by
  have hH : Continuous fun τ : Site3D M → SU2Group ↦ χ (τ a * A * (τ a)⁻¹ * B) :=
    continuous_chain j a a A B
  have hin : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ a u a * A * (Function.update τ a u a)⁻¹ * B) =
        χ (u * A * u⁻¹ * B) := fun τ u ↦ by
    rw [Function.update_self]
  rw [integral_site a hH]
  simp only [hin, conjugated j]
  simp


private lemma integral_four_chain {s₀ s₁ s₂ s₃ : Site3D M} (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂)
    (h03 : s₀ ≠ s₃) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : SU2Group) :
    ∫ τ, χ (τ s₀ * A₀ * (τ s₁)⁻¹ * B₀) * (χ (τ s₁ * A₁ * (τ s₂)⁻¹ * B₁) *
        (χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃)))
      ∂(siteHaar3D SU2Group M) =
      χ (A₀ * A₁ * A₂ * A₃) * χ (B₃ * B₂ * B₁ * B₀) / dimR ^ 4 := by
  have hR1 : Continuous fun τ : Site3D M → SU2Group ↦
      χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) :=
    (continuous_chain j s₂ s₃ A₂ B₂).mul (continuous_chain j s₃ s₀ A₃ B₃)
  have hR1b : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ s₁ u s₂ * A₂ * (Function.update τ s₁ u s₃)⁻¹ * B₂) *
          χ (Function.update τ s₁ u s₃ * A₃ * (Function.update τ s₁ u s₀)⁻¹ * B₃) =
        χ (τ s₂ * A₂ * (τ s₃)⁻¹ * B₂) * χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) := fun τ u ↦ by
    rw [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h01]
  have hR2 : Continuous fun τ : Site3D M → SU2Group ↦ χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) :=
    continuous_chain j s₃ s₀ A₃ B₃
  have hR2b : ∀ (τ : Site3D M → SU2Group) (u : SU2Group),
      χ (Function.update τ s₂ u s₃ * A₃ * (Function.update τ s₂ u s₀)⁻¹ * B₃) =
        χ (τ s₃ * A₃ * (τ s₀)⁻¹ * B₃) := fun τ u ↦ by
    rw [Function.update_of_ne h23.symm, Function.update_of_ne h02]
  have eB : B₃ * (B₂ * (B₁ * B₀)) = B₃ * B₂ * B₁ * B₀ := by group
  rw [integral_contract_site j h01.symm h12 A₀ B₀ A₁ B₁ hR1 hR1b,
    integral_contract_site j h02.symm h23 (A₀ * A₁) (B₁ * B₀) A₂ B₂ hR2 hR2b,
    integral_contract_site_pair j h03.symm (A₀ * A₁ * A₂) (B₂ * (B₁ * B₀)) A₃ B₃,
    integral_close_site j, eB]
  field_simp

omit [∀ a, NeZero (M a)] in
private lemma chi_linkArg_rev (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group) (s : Site3D M)
    (d : Fin 3) :
    χ (linkArg τ V W (s, d)) = χ (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d)) := by
  have e1 : (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d))⁻¹ =
      (V (s, d))⁻¹ * (τ s * W (s, d) * (τ (shiftSite3D s d))⁻¹) := by group
  change χ (τ s * W (s, d) * (τ (shiftSite3D s d))⁻¹ * (V (s, d))⁻¹) = _
  rw [← spinChar_inv j (τ (shiftSite3D s d) * (W (s, d))⁻¹ * (τ s)⁻¹ * V (s, d)), e1,
    rotate j (V (s, d))⁻¹]


/-! ## Section 2. The sector of a square -/
private lemma integral_square_chain (hM : ∀ a, 2 ≤ M a) (x : Site3D M) {a b : Fin 3} (hab : a ≠ b)
    (V W : Link3D M → SU2Group) :
    ∫ τ, χ (linkArg τ V W (x, a)) * (χ (linkArg τ V W (shiftSite3D x a, b)) *
        (χ (linkArg τ V W (shiftSite3D x b, a)) * χ (linkArg τ V W (x, b))))
      ∂(siteHaar3D SU2Group M) =
      χ (W (x, a) * W (shiftSite3D x a, b) * (W (shiftSite3D x b, a))⁻¹ * (W (x, b))⁻¹) *
        χ (V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹) /
          dimR ^ 4 := by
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
    rw [chi_linkArg_rev j τ V W (shiftSite3D x b) a, chi_linkArg_rev j τ V W x b, hc]
    rfl
  have eV : V (x, b) * V (shiftSite3D x b, a) * (V (shiftSite3D x a, b))⁻¹ * (V (x, a))⁻¹ =
      (V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹)⁻¹ := by
    group
  simp only [hpt]
  rw [integral_four_chain j h01 h02 h03 h12 h13 h23, eV, spinChar_inv j]

private lemma sector_line (s : Site3D M4) (a : Fin 3) (J : Link3D M4 → ℕ)
    (h1 : J (s, a) = j) (h2 : J (shiftSite3D s a, a) = j)
    (h3 : J (shiftSite3D (shiftSite3D s a) a, a) = j)
    (h4 : J (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) = j)
    (h0 : ∀ e : Link3D M4, e ≠ (s, a) → e ≠ (shiftSite3D s a, a) →
      e ≠ (shiftSite3D (shiftSite3D s a) a, a) →
      e ≠ (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a, a) → J e = 0)
    (V W : Link3D M4 → SU2Group) :
    ∫ τ, ∏ e : Link3D M4, spinChar (J e) (linkArg τ V W e) ∂(siteHaar3D SU2Group M4) =
      χ (walkVal (lineWalk s a 4) V) * χ (walkVal (lineWalk s a 4) W) / dimR ^ 4 := by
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
    simp only [h1, h2, h3, h4]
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
  rw [integral_four_chain j h01 h02 h03 h12 h13 h23, eV, spinChar_inv j, walkVal_lineWalk_four,
    walkVal_lineWalk_four]
  ring

end

def word : WalkIdx → Ω → SU2Group :=
  Sum.elim (fun p X ↦ plaquetteHolonomy3D X p)
    (fun l X ↦ walkVal (lineWalk (lineSite l.1 l.2.1 l.2.2) l.1 4) X)

def mode (w : WalkIdx) (k : ℕ) (X : Ω) := spinChar k (word w X)

def paint (w : WalkIdx) (k : Fin 13) : Pattern :=
  fun e ↦ if e ∈ walkLinks w then k else 0

private lemma support_walk (w : WalkIdx) : support (walkPattern w) = walkLinks w := by
  ext e
  unfold support walkPattern
  by_cases he : e ∈ walkLinks w
  · rw [Finset.mem_filter,walkJ_val_of_mem (N := 11) he]
    simp [he]
  · rw [Finset.mem_filter,walkJ_val_of_not_mem (N := 11) he]
    simp [he]

private lemma mode_ct (w : WalkIdx) (j : ℕ) : Continuous (mode w j) := by
  have hc : Continuous (word w) := by
    cases w with
    | inl p =>
      change Continuous fun V : Ω ↦ plaquetteHolonomy3D V p
      unfold plaquetteHolonomy3D
      fun_prop
    | inr l => exact continuous_walkVal (lineWalk (lineSite l.1 l.2.1 l.2.2) l.1 4)
  exact (continuous_spinChar j).comp hc

theorem mode_one (w : WalkIdx) : mode w 1 = walkFam w := by
  funext X
  rw [mode, spinChar_one]
  cases w <;> rfl

private lemma prod_paint (w : WalkIdx) (k : Fin 13) (f : Fin 13 → ℝ) (hf : f 0 = 1) :
    (∏ e, f (paint w k e)) = f k ^ 4 := by
  have h (e) : f (paint w k e) = if e ∈ walkLinks w then f k else 1 := by
    unfold paint
    split
    · rfl
    · exact hf
  simp only [h,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const,four_walk_size]

set_option maxHeartbeats 2400000 in
-- Read the two backwards links in the square and all four forwards on the line.
private lemma integral_paint (w : WalkIdx) (k : Fin 13) (X Y : Ω) :
    (∫ τ, ∏ e, spinChar (paint w k e) (linkArg τ Y X e) ∂siteHaar3D SU2Group M4) =
      mode w k X * mode w k Y / ((k : ℝ)+1)^4 := by
  cases w with
  | inl p =>
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := sq_links_ne p
    have h (τ : Site3D M4 → SU2Group) :
        ∏ e, spinChar (paint (.inl p) k e) (linkArg τ Y X e) =
          spinChar k (linkArg τ Y X (p.1,p.2.1.1)) *
            (spinChar k (linkArg τ Y X (shiftSite3D p.1 p.2.1.1,p.2.1.2)) *
              (spinChar k (linkArg τ Y X (shiftSite3D p.1 p.2.1.2,p.2.1.1)) *
                spinChar k (linkArg τ Y X (p.1,p.2.1.2)))) := by
      rw [prod_four_of_support
        (fun e ↦ spinChar (paint (.inl p) k e) (linkArg τ Y X e)) ha hb hc hd he hf
        (fun e a b c d ↦ by simp [paint,walkLinks,sqLinks,a,b,c,d,spinChar_zero])]
      simp [paint,walkLinks,sqLinks]
    simp_rw [h]
    exact integral_square_chain k (fun _ ↦ by norm_num) p.1 (ne_of_lt p.2.2) Y X
  | inr l =>
    rw [mul_comm (mode _ _ X)]
    refine sector_line k (lineSite l.1 l.2.1 l.2.2) l.1
      (fun e ↦ (paint (.inr l) k e : ℕ)) ?_ ?_ ?_ ?_ ?_ Y X
    · simp [paint,walkLinks,lnLinks]
    · simp [paint,walkLinks,lnLinks]
    · simp [paint,walkLinks,lnLinks]
    · simp [paint,walkLinks,lnLinks]
    · intro e a b c d
      simp [paint,walkLinks,lnLinks,a,b,c,d]

set_option maxHeartbeats 2000000 in
-- At every vertex one dimension from oneSpin cancels one site integral.
/-- The individually projected kernel for all labels in the temporal polynomial. -/
theorem projected (w : WalkIdx) (k : Fin 13) (X Y : Ω) :
    physicalBlock (paint w k) X Y = mode w k X * mode w k Y := by
  have hd := prod_paint w k (fun i ↦ (i : ℝ) + 1) (by norm_num)
  have hk (τ : Site3D M4 → SU2Group) :
      blockKernel (paint w k) (gauge3D τ X) Y =
        ((k : ℝ)+1)^4 * ∏ e, spinChar (paint w k e) (linkArg τ Y X e) := by
    unfold blockKernel oneSpin
    rw [Finset.prod_mul_distrib,hd]
    norm_num [linkArg,gauge3D]
  unfold physicalBlock
  simp_rw [hk]
  rw [integral_const_mul,integral_paint,← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem cell (w : WalkIdx) (k : Fin 13) :
    actualCell (walkPattern w) (paint w k) =
      fundamental ^ 4 * eigen k ^ 4 *
        (∫ X, source (walkFam w) X * mode w k X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have ep : physicalBlock (paint w k) = fun X Y ↦ mode w k X * mode w k Y :=
    funext fun X ↦ funext fun Y ↦ projected w k X Y
  have ew : physicalBlock (walkPattern w) = fun X Y ↦ walkFam w X * walkFam w Y :=
    funext fun X ↦ funext fun Y ↦ physicalBlock_walk w X Y
  have hw : assignmentWeight (paint w k) = eigen k ^ 4 := prod_paint w k eigen scalar_eigen
  rw [← cell_price,ep,ew,hw,assignmentWeight_walk,
    feature_price (continuous_walkFam w) (mode_ct w k)]
  ring

def moment (w : WalkIdx) (j : ℕ) := ∫ X, density X * mode w j X ∂μ₃

/-- Fusion is on the two projected features in the common normalized spatial field. -/
theorem covariance_modes (w : WalkIdx) (j : ℕ) :
    (∫ X, source (walkFam w) X * mode w (j+1) X ∂μ₃) =
      moment w (j+2) + moment w j - moment w 1 * moment w (j+1) := by
  have hc : Continuous density := sp_ct.1.div_const _
  have eq (X : Ω) : source (walkFam w) X * mode w (j+1) X =
      density X * mode w (j+2) X + density X * mode w j X -
        moment w 1 * (density X * mode w (j+1) X) := by
    have hX : walkFam w X = charPlaq SU2Group su2FundRep (word w X) := by cases w <;> rfl
    rw [source,show (∫ V, density V * walkFam w V ∂μ₃) = moment w 1 by rw [moment,mode_one]]
    rw [hX]
    simp only [mode,spinChar_add_two j]
    ring
  simp_rw [eq]
  have hi (k : ℕ) : Integrable (fun X ↦ density X * mode w k X) μ₃ :=
    cInt μ₃ (hc.mul (mode_ct w k))
  have ha : Integrable (fun X ↦ density X * mode w (j+2) X + density X * mode w j X) μ₃ :=
    (hi _).add (hi _)
  rw [integral_sub ha ((hi (j+1)).const_mul _),
    integral_add (hi _) (hi _),integral_const_mul]
  rfl

open Aperanton.BallotMomentsOfSU2 (abs_spinChar_le tiltPoly_nonneg)

private lemma den_ct : Continuous density := sp_ct.1.div_const _

private lemma mode_bound (w : WalkIdx) (k : ℕ) :
    0 ≤ sliceVariance (mode w k) ∧ sliceVariance (mode w k) ≤ ((k : ℝ)+1)^2 := by
  constructor
  · rw [← fluctuation_cost (mode_ct w k)]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  · refine (sub_le_self _ (sq_nonneg _)).trans ?_
    have hi := integral_mono
      (cInt μ₃ (den_ct.mul ((mode_ct w k).pow 2)))
      ((cInt μ₃ den_ct).mul_const (((k : ℝ)+1)^2))
      (fun X ↦ mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((abs_spinChar_le k (word w X)).trans (le_abs_self _))) (density_nn X))
    rwa [integral_mul_const,common_probability.2,one_mul] at hi

private lemma scalar_majorant (x a : ℝ) (hx : x ≤ 2) (ha : -2 ≤ a) :
    (x-a) * (x^2-1) ≤ 64/27 + (4*(1-a/2) - (1-a/2)^2 - 1)*(x-a) := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x+1-a/2))
  have h' := mul_nonneg (sq_nonneg (a-2/3))
    (show 0 ≤ 3*a+10 by linarith only [ha])
  linarith only [h,h']

private lemma signed_cube (f : Ω → ℝ) (hc : Continuous f) (hb : ∀ X, |f X| ≤ 2) :
    (∫ X, source f X * (f X ^ 2 - 1) ∂μ₃) ≤ 64/27 := by
  let a := ∫ X, density X * f X ∂μ₃
  let c := 4*(1-a/2) - (1-a/2)^2 - 1
  have hh := cInt μ₃ den_ct
  have hh' : Integrable (fun X ↦ density X * f X) μ₃ := cInt μ₃ (den_ct.mul hc)
  have ha : -2 ≤ a := by
    have h := integral_mono (hh.mul_const (-2)) hh'
      (fun X ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hb X)).1 (density_nn X))
    rwa [integral_mul_const,common_probability.2,one_mul] at h
  have hi : Integrable (fun X ↦ source f X * (f X^2 - 1)) μ₃ :=
    cInt μ₃ ((den_ct.mul (hc.sub continuous_const)).mul ((hc.pow 2).sub continuous_const))
  have hsub : Integrable (fun X ↦ density X * f X - density X * a) μ₃ :=
    hh'.sub (hh.mul_const a)
  have hi' : Integrable (fun X ↦ density X * (64/27) + c * (density X * f X - density X * a)) μ₃ :=
    (hh.mul_const (64/27)).add (hsub.const_mul c)
  have h (X) : source f X * (f X ^ 2 - 1) ≤
      density X * (64/27) + c * (density X * f X - density X * a) := by
    have hy := mul_le_mul_of_nonneg_left (scalar_majorant _ _ (abs_le.mp (hb X)).2 ha)
      (density_nn X)
    change density X * (f X - a) * (f X ^ 2 - 1) ≤ _
    unfold c
    linarith only [hy]
  refine (integral_mono hi hi' h).trans_eq ?_
  rw [integral_add (hh.mul_const _) (hsub.const_mul c),
    integral_const_mul,integral_sub hh' (hh.mul_const a),integral_mul_const,integral_mul_const,
    common_probability.2]
  unfold a
  ring

/-- A cubic estimate valid with the actual interacting center, at either sign. -/
theorem second_mode (w : WalkIdx) :
    |∫ X, source (walkFam w) X * mode w 2 X ∂μ₃| ≤ 64/27 := by
  have he (X) : mode w 2 X = walkFam w X ^ 2 - 1 := by
    change spinChar (0+2) (word w X) = _
    rw [spinChar_add_two,spinChar_zero,spinChar_one]
    rw [sq]
    cases w <;> rfl
  have hb (X) : |walkFam w X| ≤ 2 := by
    rw [← mode_one]
    simpa only [mode,Nat.cast_one, one_add_one_eq_two] using abs_spinChar_le 1 (word w X)
  simp_rw [he]
  refine abs_le.mpr ⟨?_,signed_cube _ (continuous_walkFam w) hb⟩
  have hn := signed_cube (fun X ↦ -walkFam w X) (continuous_walkFam w).neg
    (fun X ↦ by rw [abs_neg]; exact hb X)
  have hs (X) : source (fun V ↦ -walkFam w V) X = -source (walkFam w) X := by
    simp only [source, mul_neg, integral_neg]
    ring
  simp only [hs,neg_sq,neg_mul,integral_neg] at hn
  linarith only [hn]

theorem doubled_line (l : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    actualCell (walkPattern (.inr l)) (paint (.inr l) 2) = 0 := by
  apply winding_replacement _ _ l
  ext e
  change _ ↔ e ∈ walkLinks (.inr l)
  rw [oddEdges, Finset.mem_filter]
  by_cases h : e ∈ walkLinks (.inr l)
  · simp [walkPattern,paint,walkJ_val_of_mem h,h]
  · simp [walkPattern,paint,walkJ_val_of_not_mem h,h]

def unitBound (k : Fin 13) : ℝ :=
  if k = 2 then (64/27)^2 else 4 * ((k : ℝ)+1)^2

def entry (k : Fin 13) : ℝ :=
  0.23527^4 * (0.23527^(k : ℕ) * (17/25)^((k : ℕ)-1))^4 * unitBound k

theorem price (w : WalkIdx) (k : Fin 13) :
    actualCell (walkPattern w) (paint w k) ≤ entry k := by
  have h₁ : 0 ≤ fundamental := le_trans (by norm_num) fundamental_window.1
  have h₂ : 0 ≤ eigen k :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  rw [cell,entry]
  refine mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ h₁ fundamental_window.2 4)
      (pow_le_pow_left₀ h₂ (eigen_repeated k) 4) (by positivity) (by positivity))
      ?_ (sq_nonneg _) (by positivity)
  unfold unitBound
  split
  next he =>
    subst k
    exact sq_le_sq.mpr ((second_mode w).trans (le_abs_self _))
  next =>
    have hi := mode_bound w 1
    rw [mode_one] at hi
    have hv : sliceVariance (walkFam w) ≤ 4 := by norm_num at hi; exact hi.2
    exact (signed_spatial_cauchy (continuous_walkFam w) (mode_ct w k)).trans
      (mul_le_mul hv (mode_bound w k).2 (mode_bound w k).1 (by norm_num))

def spins := Finset.univ.filter fun k : Fin 13 ↦ 2 ≤ k.val

set_option maxHeartbeats 1400000 in
-- Reconstruct each pattern from its labels on the four distinct positive bonds.
/-- This applies to every member of the retained set, including any cutoff. -/
theorem row_membership (w : WalkIdx) (n : Pattern)
    (hd : 6 ≤ labelDegree n) (hs : support n ⊆ support (walkPattern w))
    (hc : actualCell (walkPattern w) n ≠ 0) :
    n ∈ spins.image (paint w) := by
  classical
  rw [support_walk] at hs
  have hq : (support n).card ≤ 4 :=
    (Finset.card_le_card hs).trans (four_walk_size w).le
  obtain ⟨k,_,hj,hv,hh,_⟩ := uniform_four
    (show actualCell n (walkPattern w) ≠ 0 by rwa [actualCell_comm]) hq (by omega)
  have he := Finset.eq_of_subset_of_card_le hs ((four_walk_size w).le.trans hj.ge)
  refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,?_⟩
  funext e
  rw [paint,hv e,he]

private def limit : WalkIdx → Fin 13 → ℝ :=
  Sum.elim (fun _ ↦ entry) (fun _ k ↦ if k = 2 then 0 else entry k)

private lemma row_price (w : WalkIdx) (T : Finset Pattern)
    (h : ∀ n ∈ T, 6 ≤ labelDegree n ∧ support n ⊆ support (walkPattern w)) :
    (∑ n ∈ T, actualCell (walkPattern w) n) ≤ ∑ k ∈ spins, limit w k := by
  classical
  let S := T.filter fun n ↦ actualCell (walkPattern w) n ≠ 0
  have hs : (∑ n ∈ S, actualCell (walkPattern w) n) =
      ∑ n ∈ T, actualCell (walkPattern w) n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hu ↦ ?_
    exact Classical.byContradiction fun ht ↦ hu (Finset.mem_filter.mpr ⟨hn,ht⟩)
  have hi : S ⊆ spins.image (paint w) := by
    intro n hn
    obtain ⟨hT,hc⟩ := Finset.mem_filter.mp hn
    exact row_membership w n (h n hT).1 (h n hT).2 hc
  rw [← hs]
  calc
    _ ≤ ∑ n ∈ spins.image (paint w), actualCell (walkPattern w) n :=
      Finset.sum_le_sum_of_subset_of_nonneg hi fun _ _ _ ↦ actualCell_nonneg _ _
    _ ≤ ∑ k ∈ spins, actualCell (walkPattern w) (paint w k) :=
      Finset.sum_image_le_of_nonneg fun _ _ ↦ actualCell_nonneg _ _
    _ ≤ ∑ k ∈ spins, limit w k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      cases w with
      | inl p => exact price (.inl p) k
      | inr l =>
        by_cases he : k = 2
        · subst k
          rw [doubled_line l]
          simp [limit]
        change _ ≤ if k = 2 then 0 else entry k
        rw [ite_eq_right he]
        exact price _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4200000 in
-- Each of the eleven surviving spin indices carries four temporal coefficients.
private lemma arithmetic :
    2 * (∑ w : WalkIdx, ∑ k ∈ spins, limit w k) ≤ 0.00001339165 := by
  rw [Fintype.sum_sum_type]
  simp only [limit,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    card_plaquettes_side_four,card_lines_side_four,nsmul_eq_mul]
  norm_num [spins,Finset.sum_filter,Fin.sum_univ_succ,entry,unitBound,Fin.val_succ]

set_option maxHeartbeats 1700000 in
-- Charge once per active row and once in the reversed slot.
/-- Both orders of every original-support entry outside the degree-four
list. The subset may vary from row to row. -/
theorem both_orders (T : Pattern → Finset Pattern)
    (h : ∀ m ∈ fourList, ∀ n ∈ T m, 6 ≤ labelDegree n ∧ support n ⊆ support m) :
    (∑ m ∈ fourList, ∑ n ∈ T m, actualCell m n) +
      (∑ m ∈ fourList, ∑ n ∈ T m, actualCell n m) ≤ 0.00001339165 := by
  have he : (∑ m ∈ fourList, ∑ n ∈ T m, actualCell n m) =
      ∑ m ∈ fourList, ∑ n ∈ T m, actualCell m n :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ actualCell_comm _ _
  rw [he,← two_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) arithmetic
  rw [fourList,Finset.sum_map]
  exact Finset.sum_le_sum fun w _ ↦ row_price w _
    (h _ (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩))

end
end Aperanton.WilsonHaarContraction4D.FourBondSpins
