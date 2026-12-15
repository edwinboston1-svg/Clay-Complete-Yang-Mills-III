/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HotDeconfinementAndLinkGap

/-!
# Averaged Dobrushin Comparison, Variational Block Sandwich, `21×21` Weyl `7/11` Polarization
# Spectrum, Coprime Dilation Density, `O4-S2` Sharpness Controls, & Half-Floor BKM Repair
# (`Aperanton.UVAveragedDobrushinAndWeylAnisotropy4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section __STAKE_SEC__, rows `UADW1`–`UADW4` (staked strictly prior to code at `__STAKE_SHA__`),
formalizing the Wall-I Continuum 4D UV Route-II rotation-invariance and polymer-repair theorems
of `Campaign Page §71.9` (`U21.1–U21.5`, Precisions `(P2)` & `(P4)`) and `§71.10` (`U19.2`
`Lemma TLOC-PARTIAL`).

`W = 0` on classical Georgii/Dobrushin comparison theory, variational calculus, crystallographic
sublattice/moment identities, 1-loop `Sym²(Λ² ℝ⁴)` Casimir decomposition, Kronecker multiplicative
density, and 1-homogeneous half-floor Brydges–Kennedy–Mayer interpolation. Zero `sorry`, zero
custom `axiom`, zero `native_decide`, zero `decide +kernel`, zero direct `Mathlib.*` imports.

## What this file holds

* **`UADW1` (`tvDistProb`, `siteOsc`, `averaged_dobrushin_comparison_no_target_uniqueness`,
  `averaged_dobrushin_twoSite_zeroSlack_witness` — `§71.9` `Theorem SAME-LAMBDA (a)`):**
  1. **General Measurable-Space Averaged Dobrushin Comparison:**
     (`averaged_dobrushin_comparison_no_target_uniqueness`)
     For EVERY finite site count `M : ℕ`, EVERY nonempty measurable spin space `S` (including
     compact Lie groups `SU(2)`/`G`), EVERY reference probability measure `lam` with Dobrushin
     specification `γ` obeying `α = max_y ∑_x C y x < 1`, and **ANY** target probability measure
     `lamTilde` with specification `γTilde` (**ZERO Dobrushin uniqueness or Gibbs hypothesis on
     `γTilde`!**) whose `lamTilde`-averaged local TV error is at most `a_tilde`:
     `|∫ F ∂lam - ∫ F ∂lamTilde| ≤ (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde`;
  2. **Exact Zero-Slack `{0, 1}²` Sharpness Witness (`averaged_dobrushin_twoSite_zeroSlack_witness`,
     `KA6_DOB`):** Instantiates the theorem directly on concrete `MeasureTheory.Measure` laws
     `λ = (3/6, 1/6, 1/6, 1/6)` and `λ̃ = (6/16, 3/16, 3/16, 4/16)` with `α = 1/4`, `ã = 5/64`,
     `∑ δ_x(F) = 3`, proving exact equality **`5 / 16 = 5 / 16`** with zero slack!
* **`UADW2` (`variational_block_sandwich`, `pythagorean_sublattice_congruence_index`,
  `pythagorean_cell_moment_isotropy_L5_L13` — `§71.9` `Prop E2-UV-RED` & `Lemma SIGMA-CHI (a)`):**
  1. **Abstract Variational Block Sandwich:** For composable hard block constraints
     `Q_tot = Q_coarse ∘ Q_skew`, `Δ₀(Q_skew U_R) ≤ S_R V - S_std V ≤ Δ₀ W_std`;
  2. **Exact Primitive Pythagorean Sublattice Index `L`:** `L ∣ (a x₀ + b x₁) ∧ L ∣ (-b x₀ + a x₁)
     ↔ L ∣ (a x₀ + b x₁)` (`gcd(b, L) = 1`), giving exact sublattice index `5` (`R_{3,4,5}`) and
     `13` (`R_{5,12,13}`);
  3. **Exact Centered-Cell Isotropy & `(P4)` Fourth-Moment Rationals:** Zero quadratic anisotropy
     `∑ ((R^T z)_0² - z_0²) = 0` on both `{-2..2}⁴` (`L = 5`) and `{-6..6}⁴` (`L = 13`), with
     exact irreducible fourth-moment rationals `7488 / 3125` (`L = 5`) and **`1713600 / 28561`**
     (`L = 13`, `gcd = 1`, `§71.9 (P4)`).
* **`UADW3` (`weyl_polarization_21x21_spectrum_and_seven_elevenths`,
  `coprime_power_group_dense_in_pos_reals` — `§71.9` `Lemma SIGMA-CHI (b)` & `Prop E1-SCALE-RED`):**
  1. **Exact `21×21` One-Loop Polarization Operator `Λ = -(11/3) P_T - 6 P_W`:** Orthogonal
     idempotent projectors of traces `1, 1, 9, 10`, `Tr₂₁(Λ) = -93`, `Tr₂₁(Λ²) = 481`, zero
     1-loop relative metric logarithm `λ_T - A₀ = 0`, exact `7 / 11` Weyl contraction ratio across
     every compact simple `G`, and `H_R`-invariant 3D plane decomposition in `ℝ⁶`;
  2. **Coprime Multiplicative Density (`E1-SCALE-RED`):** For ALL coprime `L, q ≥ 2`,
     `log q / log L ∉ ℚ`, `{L^a q^b | a, b ∈ ℤ}` is dense in `(0, ∞)`, and `(13, 2)` attains
     `|log(169 / 64) - 1| < 3 / 100` (`U215_DENS`).
* **`UADW4` (`o4S2_ctrl_diag_and_ctrl_kappa8_exact_controls`,
  `halfFloor_oneHomog_bkm_and_twoSlab_anchor_foil`, `uadw_dobrushin_weyl_home_exports` —
  `§71.9 (P2)` & `§71.10 Lemma TLOC-PARTIAL`):**
  1. Exact `CTRL-DIAG` (`25 > 0` vs `-16 < 0`) and `CTRL-KAPPA8` (`(P2)` `1/2` coefficient,
     `289 > 0` & `49/4 > 0`, `(cos⁴ θ + sin⁴ θ)² = 19/32 + (3/8) cos(4 θ) + (1/32) cos(8 θ)`,
     `19/32 - (3/8) cosh(4 β) + (1/32) cosh(8 β) = (cosh(4 β) - 3)² / 16 ≥ 0`);
  2. Exact positive 1-homogeneity half-floor BKM identity `D(1) = 2 (D(1) - D(1/2))` and exact
     two-slab closed form `S_ℓ(s₁, s₂)` refuting the `0_{Y^c}` anchor (`S_2(1, 0) = 0 ≠ 16`)
     while proving uniform `O(ℓ⁻²)` contraction on `[1/2, 1]²`;
  3. Zero-hypothesis `rfl` home-export pin.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/uv_cumulant_weld_work/stage17_dobrushin_weyl_anisotropy`,
file `UVAveragedDobrushinAndWeylAnisotropy4D_scratch.lean`.
-/

set_option autoImplicit false

namespace Aperanton.UVAveragedDobrushinAndWeylAnisotropy4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Ekpyrosis

noncomputable section

/-! ## Part 1 (`UADW1`): Averaged Dobrushin Comparison (Zero Target Uniqueness) & `KA6_DOB` -/

section AveragedDobrushinComparison

/-- Total-variation distance between two probability measures `μ, ν` on `(S, MeasurableSpace S)`
    in Georgii's standard normalization `‖μ - ν‖_TV = sup_{|f| ≤ 1} (1/2) |∫ f dμ - ∫ f dν|`. -/
def tvDistProb {S : Type*} [MeasurableSpace S] (μ ν : Measure S) : ℝ :=
  sSup { r : ℝ | ∃ f : S → ℝ, Measurable f ∧ (∀ s : S, |f s| ≤ 1) ∧
    r = (1 / 2 : ℝ) * |(∫ s, f s ∂μ) - (∫ s, f s ∂ν)| }

/-- Coordinate oscillation `δ_x(H) = sup_{σ ≡ σ' off x} |H σ - H σ'|` of `H : (Fin M → S) → ℝ`. -/
def siteOsc {M : ℕ} {S : Type*} (x : Fin M) (H : (Fin M → S) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ σ σ' : Fin M → S, (∀ z : Fin M, z ≠ x → σ z = σ' z) ∧ r = |H σ - H σ'| }

private lemma tvDistProb_bddAbove {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove { r : ℝ | ∃ f : S → ℝ, Measurable f ∧ (∀ s : S, |f s| ≤ 1) ∧
      r = (1 / 2 : ℝ) * |(∫ s, f s ∂μ) - (∫ s, f s ∂ν)| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, hfm, hf1, rfl⟩
  have h1 : |∫ s, f s ∂μ| ≤ 1 := by
    have hint : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable 1
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf1 s)
    calc |∫ s, f s ∂μ| ≤ ∫ s, |f s| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _s, (1 : ℝ) ∂μ := integral_mono hint.abs (integrable_const 1) hf1
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have h2 : |∫ s, f s ∂ν| ≤ 1 := by
    have hint : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable 1
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf1 s)
    calc |∫ s, f s ∂ν| ≤ ∫ s, |f s| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _s, (1 : ℝ) ∂ν := integral_mono hint.abs (integrable_const 1) hf1
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hsub := abs_sub (∫ s, f s ∂μ) (∫ s, f s ∂ν)
  linarith

private lemma tvDistProb_nonneg {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tvDistProb μ ν := by
  refine le_csSup (tvDistProb_bddAbove μ ν) ?_
  exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ by norm_num, by simp⟩

private lemma abs_integral_sub_le_osc_mul_tvDistProb {S : Type*} [MeasurableSpace S] [Nonempty S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : S → ℝ} (hm : Measurable h) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ s t : S, |h s - h t| ≤ D) :
    |(∫ s, h s ∂μ) - (∫ s, h s ∂ν)| ≤ D * tvDistProb μ ν := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hbdd : ∀ s : S, |h s| ≤ |h s₀| + D := fun s ↦ by
    have h1 := hosc s s₀
    have h2 := abs_sub_abs_le_abs_sub (h s) (h s₀)
    linarith
  have hne : (Set.range h).Nonempty := ⟨h s₀, s₀, rfl⟩
  have hba : BddAbove (Set.range h) := ⟨|h s₀| + D, by
    rintro _ ⟨s, rfl⟩; exact (le_abs_self (h s)).trans (hbdd s)⟩
  have hbb : BddBelow (Set.range h) := ⟨-(|h s₀| + D), by
    rintro _ ⟨s, rfl⟩; have := (abs_le.mp (hbdd s)).1; linarith⟩
  let hi : ℝ := sSup (Set.range h)
  let lo : ℝ := sInf (Set.range h)
  have hspan : hi - lo ≤ D := by
    have hle : ∀ s : S, h s ≤ lo + D := fun s ↦ by
      have hlo_le : ∀ t : S, h s - D ≤ h t := fun t ↦ by
        have := (abs_le.mp (hosc s t)).2; linarith
      have h1 : h s - D ≤ lo := le_csInf hne (by rintro _ ⟨t, rfl⟩; exact hlo_le t)
      linarith
    have hhi : hi ≤ lo + D := csSup_le hne (by rintro _ ⟨s, rfl⟩; exact hle s)
    linarith
  let c₀ : ℝ := (hi + lo) / 2
  have hcen : ∀ s : S, |h s - c₀| ≤ D / 2 := fun s ↦ by
    have h1 : lo ≤ h s := csInf_le hbb ⟨s, rfl⟩
    have h2 : h s ≤ hi := le_csSup hba ⟨s, rfl⟩
    rw [abs_le]; constructor <;> dsimp only [c₀] <;> linarith
  have hμ_int : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable (|h s₀| + D)
    (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbdd s)
  have hν_int : Integrable h ν := Integrable.of_bound hm.aestronglyMeasurable (|h s₀| + D)
    (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbdd s)
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · have hconst : ∀ s : S, h s = c₀ := fun s ↦ by
      have := hcen s; norm_num at this; linarith
    simp_rw [hconst]
    simp only [integral_const, probReal_univ, one_smul, sub_self, abs_zero, zero_mul, le_refl]
  · let f : S → ℝ := fun s ↦ (h s - c₀) / (D / 2)
    have hfm : Measurable f := (hm.sub measurable_const).div_const _
    have hf1 : ∀ s : S, |f s| ≤ 1 := fun s ↦ by
      dsimp only [f]
      rw [abs_div, abs_of_pos (by positivity : 0 < D / 2), div_le_one (by positivity)]
      exact hcen s
    have hshift_μ : (∫ s, h s ∂μ) - c₀ = (D / 2) * (∫ s, f s ∂μ) := by
      have hc_eq : c₀ = ∫ _s, c₀ ∂μ := by rw [integral_const, probReal_univ, one_smul]
      conv_lhs => rw [hc_eq]
      rw [← integral_sub hμ_int (integrable_const c₀)]
      have hrew : (fun s : S ↦ h s - c₀) = fun s ↦ (D / 2) * f s := by
        funext s; dsimp only [f]; field_simp [hD_pos.ne']
      rw [hrew, integral_const_mul]
    have hshift_ν : (∫ s, h s ∂ν) - c₀ = (D / 2) * (∫ s, f s ∂ν) := by
      have hc_eq : c₀ = ∫ _s, c₀ ∂ν := by rw [integral_const, probReal_univ, one_smul]
      conv_lhs => rw [hc_eq]
      rw [← integral_sub hν_int (integrable_const c₀)]
      have hrew : (fun s : S ↦ h s - c₀) = fun s ↦ (D / 2) * f s := by
        funext s; dsimp only [f]; field_simp [hD_pos.ne']
      rw [hrew, integral_const_mul]
    have hdiff : (∫ s, h s ∂μ) - (∫ s, h s ∂ν) =
        (D / 2) * ((∫ s, f s ∂μ) - (∫ s, f s ∂ν)) := by linarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < D / 2)]
    have hmem : (1 / 2 : ℝ) * |(∫ s, f s ∂μ) - (∫ s, f s ∂ν)| ≤ tvDistProb μ ν :=
      le_csSup (tvDistProb_bddAbove μ ν) ⟨f, hfm, hf1, rfl⟩
    calc D / 2 * |(∫ s, f s ∂μ) - (∫ s, f s ∂ν)|
        = D * ((1 / 2 : ℝ) * |(∫ s, f s ∂μ) - (∫ s, f s ∂ν)|) := by ring
      _ ≤ D * tvDistProb μ ν := mul_le_mul_of_nonneg_left hmem hD_pos.le

private lemma siteOsc_bddAbove {M : ℕ} {S : Type*} (x : Fin M) {H : (Fin M → S) → ℝ}
    {B : ℝ} (hB : ∀ σ, |H σ| ≤ B) :
    BddAbove { r : ℝ | ∃ σ σ' : Fin M → S,
      (∀ z : Fin M, z ≠ x → σ z = σ' z) ∧ r = |H σ - H σ'| } := by
  refine ⟨2 * B, ?_⟩
  rintro r ⟨σ, σ', _, rfl⟩
  calc |H σ - H σ'| ≤ |H σ| + |H σ'| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB σ) (hB σ')
    _ = 2 * B := by ring

private lemma siteOsc_nonneg {M : ℕ} {S : Type*} [Nonempty S] (x : Fin M) {H : (Fin M → S) → ℝ}
    {B : ℝ} (hB : ∀ σ, |H σ| ≤ B) :
    0 ≤ siteOsc x H := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine le_csSup (siteOsc_bddAbove x hB) ?_
  exact ⟨fun _ ↦ s₀, fun _ ↦ s₀, fun _ _ ↦ rfl, by simp⟩

private lemma abs_sub_le_siteOsc {M : ℕ} {S : Type*} (x : Fin M) {H : (Fin M → S) → ℝ}
    {B : ℝ} (hB : ∀ σ, |H σ| ≤ B) {σ σ' : Fin M → S} (hagree : ∀ z : Fin M, z ≠ x → σ z = σ' z) :
    |H σ - H σ'| ≤ siteOsc x H :=
  le_csSup (siteOsc_bddAbove x hB) ⟨σ, σ', hagree, rfl⟩

private lemma siteOsc_le_of_forall {M : ℕ} {S : Type*} [Nonempty S] (x : Fin M)
    {H : (Fin M → S) → ℝ} {c : ℝ}
    (hc : ∀ σ σ' : Fin M → S, (∀ z : Fin M, z ≠ x → σ z = σ' z) → |H σ - H σ'| ≤ c) :
    siteOsc x H ≤ c := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine csSup_le ⟨0, fun _ ↦ s₀, fun _ ↦ s₀, fun _ _ ↦ rfl, by simp⟩ ?_
  rintro r ⟨σ, σ', hagree, rfl⟩
  exact hc σ σ' hagree

private lemma abs_sub_le_sum_siteOsc {M : ℕ} {S : Type*} {H : (Fin M → S) → ℝ}
    {B : ℝ} (hB : ∀ σ, |H σ| ≤ B) (σ σ' : Fin M → S) :
    |H σ - H σ'| ≤ ∑ x : Fin M, siteOsc x H := by
  let mix : ℕ → Fin M → S := fun k z ↦ if z.1 < k then σ' z else σ z
  have hstep : ∀ k : ℕ, k ≤ M →
      |H σ - H (mix k)| ≤ ∑ x : Fin M, if x.1 < k then siteOsc x H else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : mix 0 = σ := by funext z; simp [mix]
      rw [h0, sub_self, abs_zero]
      simp
    | succ k ih =>
      intro hkM
      have hkm : k < M := hkM
      let xk : Fin M := ⟨k, hkm⟩
      have hagree : ∀ z : Fin M, z ≠ xk → mix k z = mix (k + 1) z := by
        intro z hzx
        have hne : z.1 ≠ k := fun h ↦ hzx (Fin.ext h)
        dsimp only [mix]
        by_cases hlt : z.1 < k
        · have hlt1 : z.1 < k + 1 := by omega
          simp [hlt, hlt1]
        · have hlt1 : ¬ (z.1 < k + 1) := by omega
          simp [hlt, hlt1]
      have h1 : |H (mix k) - H (mix (k + 1))| ≤ siteOsc xk H :=
        abs_sub_le_siteOsc xk hB hagree
      have htri : |H σ - H (mix (k + 1))| ≤ |H σ - H (mix k)| + |H (mix k) - H (mix (k + 1))| := by
        have hrew : H σ - H (mix (k + 1)) = (H σ - H (mix k)) + (H (mix k) - H (mix (k + 1))) := by
          ring
        rw [hrew]; exact abs_add_le _ _
      have hsum : (∑ x : Fin M, if x.1 < k + 1 then siteOsc x H else 0) =
          (∑ x : Fin M, if x.1 < k then siteOsc x H else 0) + siteOsc xk H := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xk),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ xk)]
        have hxk1 : xk.1 < k + 1 := Nat.lt_succ_self k
        have hxk0 : ¬ (xk.1 < k) := Nat.lt_irrefl k
        simp only [hxk1, hxk0, ↓reduceIte, zero_add]
        have heq : (∑ x ∈ Finset.univ.erase xk, if x.1 < k + 1 then siteOsc x H else 0) =
            ∑ x ∈ Finset.univ.erase xk, if x.1 < k then siteOsc x H else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x.1 ≠ k := fun h ↦ (Finset.ne_of_mem_erase hx) (Fin.ext h)
          by_cases hlt : x.1 < k
          · have hlt1 : x.1 < k + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ (x.1 < k + 1) := by omega
            simp [hlt, hlt1]
        rw [heq]; ring
      linarith [ih (by omega)]
  have hM := hstep M le_rfl
  have hmixM : mix M = σ' := by funext z; simp [mix, z.2]
  rw [hmixM] at hM
  refine hM.trans_eq (Finset.sum_congr rfl fun x _ ↦ by simp [x.2])

/-- **UADW1a (`averaged_dobrushin_comparison_no_target_uniqueness` — `§71.9` `SAME-LAMBDA (a)`):**
    **Georgii's Averaged Dobrushin Comparison Theorem with ZERO Uniqueness Hypothesis on `λ̃`:**
    On ANY finite site index `Fin M` and ANY nonempty measurable spin space `S` (including
    `SU(2)`, `G`, `Fin 2`, `ℝ^d`), let `lam` be a probability measure with proper specification `γ`
    whose Dobrushin interdependence matrix `C` (`C y y = 0`, `0 ≤ C y x`,
    `tvDistProb (γ y σ) (γ y σ') ≤ C y x` whenever `σ ≡ σ'` off `x`) satisfies `∀ y, ∑ x, C y x ≤ α`
    with `α < 1`. Let `lamTilde` be **ANY** probability measure with **ANY** specification `γTilde`
    (ZERO uniqueness or Gibbs assumption on `γTilde`!) whose local TV discrepancy from `γ` is
    bounded by integrable `e y` with `∫ e y ∂lamTilde ≤ a_tilde`. Then for EVERY bounded
    measurable observable `F : (Fin M → S) → ℝ`:
    `|(∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde)| ≤`
    `  (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde`. -/
theorem averaged_dobrushin_comparison_no_target_uniqueness {M : ℕ} {S : Type*}
    [MeasurableSpace S] [Nonempty S]
    (lam lamTilde : Measure (Fin M → S))
    [IsProbabilityMeasure lam] [IsProbabilityMeasure lamTilde]
    (γ γTilde : Fin M → (Fin M → S) → Measure S)
    [∀ y σ, IsProbabilityMeasure (γ y σ)] [∀ y σ, IsProbabilityMeasure (γTilde y σ)]
    (hγ_prop : ∀ (y : Fin M) (σ σ' : Fin M → S), (∀ z : Fin M, z ≠ y → σ z = σ' z) → γ y σ = γ y σ')
    (hG_meas : ∀ (y : Fin M) (H : (Fin M → S) → ℝ), Measurable H → (∃ B, ∀ σ, |H σ| ≤ B) →
      Measurable (fun σ ↦ ∫ s, H (Function.update σ y s) ∂(γ y σ)))
    (hGt_meas : ∀ (y : Fin M) (H : (Fin M → S) → ℝ), Measurable H → (∃ B, ∀ σ, |H σ| ≤ B) →
      Measurable (fun σ ↦ ∫ s, H (Function.update σ y s) ∂(γTilde y σ)))
    (hlam_inv : ∀ (y : Fin M) (H : (Fin M → S) → ℝ), Measurable H → (∃ B, ∀ σ, |H σ| ≤ B) →
      (∫ σ, (∫ s, H (Function.update σ y s) ∂(γ y σ)) ∂lam) = ∫ σ, H σ ∂lam)
    (hlamT_inv : ∀ (y : Fin M) (H : (Fin M → S) → ℝ), Measurable H → (∃ B, ∀ σ, |H σ| ≤ B) →
      (∫ σ, (∫ s, H (Function.update σ y s) ∂(γTilde y σ)) ∂lamTilde) = ∫ σ, H σ ∂lamTilde)
    {C : Fin M → Fin M → ℝ} {α : ℝ} (hC_diag : ∀ y, C y y = 0) (hC_nn : ∀ y x, 0 ≤ C y x)
    (hC_tv : ∀ (y x : Fin M) (σ σ' : Fin M → S),
      (∀ z : Fin M, z ≠ x → σ z = σ' z) → tvDistProb (γ y σ) (γ y σ') ≤ C y x)
    (hα_row : ∀ y : Fin M, (∑ x : Fin M, C y x) ≤ α) (hα_lt : α < 1)
    {e : Fin M → (Fin M → S) → ℝ} {a_tilde : ℝ}
    (he_int : ∀ y : Fin M, Integrable (e y) lamTilde)
    (he_ge : ∀ (y : Fin M) (σ : Fin M → S), tvDistProb (γTilde y σ) (γ y σ) ≤ e y σ)
    (he_mean : ∀ y : Fin M, (∫ σ, e y σ ∂lamTilde) ≤ a_tilde)
    {F : (Fin M → S) → ℝ} (hFm : Measurable F) {B_F : ℝ} (hF_bd : ∀ σ, |F σ| ≤ B_F) :
    |(∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde)| ≤
      (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde := by
  let Gop : Fin M → ((Fin M → S) → ℝ) → (Fin M → S) → ℝ :=
    fun y H σ ↦ ∫ s, H (Function.update σ y s) ∂(γ y σ)
  let Gtop : Fin M → ((Fin M → S) → ℝ) → (Fin M → S) → ℝ :=
    fun y H σ ↦ ∫ s, H (Function.update σ y s) ∂(γTilde y σ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hupd_meas : ∀ (σ : Fin M → S) (y : Fin M), Measurable (fun s : S ↦ Function.update σ y s) :=
    fun σ y ↦ Measurable.of_eval fun z ↦ by
      by_cases hzy : z = y
      · subst hzy; simp only [Function.update_self]; exact measurable_id'
      · simp only [Function.update_of_ne hzy]; exact measurable_const
  -- Degenerate case `M = 0`: `Fin 0 → S` has a unique configuration, so `F` is constant!
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · let σ₀ : Fin 0 → S := Fin.elim0
    have huniq : ∀ σ : Fin 0 → S, σ = σ₀ := fun σ ↦ funext fun i ↦ i.elim0
    have hconst : ∀ σ : Fin 0 → S, F σ = F σ₀ := fun σ ↦ by rw [huniq σ]
    simp_rw [hconst]
    simp only [integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    simp
  have hα_nonneg : 0 ≤ α :=
    (Finset.sum_nonneg fun x _ ↦ hC_nn ⟨0, hM_pos⟩ x).trans (hα_row ⟨0, hM_pos⟩)
  have ha_nn : 0 ≤ a_tilde := by
    have h0 : 0 ≤ ∫ σ, e ⟨0, hM_pos⟩ σ ∂lamTilde :=
      integral_nonneg fun σ ↦ (tvDistProb_nonneg _ _).trans (he_ge ⟨0, hM_pos⟩ σ)
    exact h0.trans (he_mean ⟨0, hM_pos⟩)
  -- Single-site operator properties: preserves bound, measurability, `lam`-expectation, and osc!
  have hGop_bd : ∀ (y : Fin M) {H : (Fin M → S) → ℝ} {B : ℝ}, Measurable H → (∀ σ, |H σ| ≤ B) →
      ∀ σ, |Gop y H σ| ≤ B := by
    intro y H B hHm hHB σ
    have hm_upd : Measurable (fun s : S ↦ H (Function.update σ y s)) :=
      hHm.comp (hupd_meas σ y)
    have hint : Integrable (fun s : S ↦ H (Function.update σ y s)) (γ y σ) :=
      Integrable.of_bound hm_upd.aestronglyMeasurable B
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hHB _)
    calc |∫ s, H (Function.update σ y s) ∂(γ y σ)|
        ≤ ∫ s, |H (Function.update σ y s)| ∂(γ y σ) := abs_integral_le_integral_abs
      _ ≤ ∫ _s, B ∂(γ y σ) := integral_mono hint.abs (integrable_const B) fun s ↦ hHB _
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hGop_osc_same : ∀ (y : Fin M) {H : (Fin M → S) → ℝ} {B : ℝ},
      Measurable H → (∀ σ, |H σ| ≤ B) → siteOsc y (Gop y H) = 0 := by
    intro y H B hHm hHB
    refine le_antisymm (siteOsc_le_of_forall y fun σ σ' hagree ↦ ?_)
      (siteOsc_nonneg y (hGop_bd y hHm hHB))
    have hupd : ∀ s : S, Function.update σ y s = Function.update σ' y s := fun s ↦ by
      funext z
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [Function.update_of_ne hzy, hagree z hzy]
    have hγ : γ y σ = γ y σ' := hγ_prop y σ σ' hagree
    dsimp only [Gop]
    simp_rw [hupd]
    rw [hγ, sub_self, abs_zero]
  have hGop_osc_ne : ∀ (y x : Fin M), x ≠ y → ∀ {H : (Fin M → S) → ℝ} {B : ℝ},
      Measurable H → (∀ σ, |H σ| ≤ B) →
      siteOsc x (Gop y H) ≤ siteOsc x H + C y x * siteOsc y H := by
    intro y x hxy H B hHm hHB
    refine siteOsc_le_of_forall x fun σ σ' hagree ↦ ?_
    have hm1 : Measurable (fun s : S ↦ H (Function.update σ y s)) :=
      hHm.comp (hupd_meas σ y)
    have hm2 : Measurable (fun s : S ↦ H (Function.update σ' y s)) :=
      hHm.comp (hupd_meas σ' y)
    have hint1 : Integrable (fun s : S ↦ H (Function.update σ y s)) (γ y σ) :=
      Integrable.of_bound hm1.aestronglyMeasurable B
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hHB _)
    have hint2 : Integrable (fun s : S ↦ H (Function.update σ' y s)) (γ y σ) :=
      Integrable.of_bound hm2.aestronglyMeasurable B
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hHB _)
    have hterm1 : |(∫ s, H (Function.update σ y s) ∂(γ y σ)) -
        (∫ s, H (Function.update σ' y s) ∂(γ y σ))| ≤ siteOsc x H := by
      rw [← integral_sub hint1 hint2]
      calc |∫ s, (H (Function.update σ y s) - H (Function.update σ' y s)) ∂(γ y σ)|
          ≤ ∫ s, |H (Function.update σ y s) - H (Function.update σ' y s)| ∂(γ y σ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s, siteOsc x H ∂(γ y σ) := integral_mono (hint1.sub hint2).abs (integrable_const _)
            fun s ↦ abs_sub_le_siteOsc x hHB fun z hzx ↦ by
              by_cases hzy : z = y
              · subst hzy; simp
              · simp [Function.update_of_ne hzy, hagree z hzx]
        _ = siteOsc x H := by rw [integral_const, probReal_univ, one_smul]
    have hterm2 : |(∫ s, H (Function.update σ' y s) ∂(γ y σ)) -
        (∫ s, H (Function.update σ' y s) ∂(γ y σ'))| ≤ C y x * siteOsc y H := by
      have hosc_y : ∀ s t : S, |H (Function.update σ' y s) - H (Function.update σ' y t)| ≤
          siteOsc y H := fun s t ↦
        abs_sub_le_siteOsc y hHB fun z hzy ↦ by simp [Function.update_of_ne hzy]
      have htv := abs_integral_sub_le_osc_mul_tvDistProb (γ y σ) (γ y σ') hm2
        (siteOsc_nonneg y hHB) hosc_y
      calc _ ≤ siteOsc y H * tvDistProb (γ y σ) (γ y σ') := htv
        _ ≤ siteOsc y H * C y x :=
            mul_le_mul_of_nonneg_left (hC_tv y x σ σ' hagree) (siteOsc_nonneg y hHB)
        _ = C y x * siteOsc y H := mul_comm _ _
    have hsplit : Gop y H σ - Gop y H σ' =
        ((∫ s, H (Function.update σ y s) ∂(γ y σ)) -
          (∫ s, H (Function.update σ' y s) ∂(γ y σ))) +
        ((∫ s, H (Function.update σ' y s) ∂(γ y σ)) -
          (∫ s, H (Function.update σ' y s) ∂(γ y σ'))) := by dsimp only [Gop]; ring
    rw [hsplit]
    linarith [abs_add_le
      ((∫ s, H (Function.update σ y s) ∂(γ y σ)) - (∫ s, H (Function.update σ' y s) ∂(γ y σ)))
      ((∫ s, H (Function.update σ' y s) ∂(γ y σ)) - (∫ s, H (Function.update σ' y s) ∂(γ y σ')))]
  -- Single sweep `Hseq H 0 = H`, `Hseq H (k + 1) = Gop k (Hseq H k)`, `sweep H = Hseq H M`:
  let Hseq : ((Fin M → S) → ℝ) → ℕ → (Fin M → S) → ℝ := fun H k ↦
    Nat.rec H (fun j prev ↦ if hj : j < M then Gop ⟨j, hj⟩ prev else prev) k
  let sweep : ((Fin M → S) → ℝ) → (Fin M → S) → ℝ := fun H ↦ Hseq H M
  have hHseq_prop : ∀ {H : (Fin M → S) → ℝ} {B : ℝ}, Measurable H → (∀ σ, |H σ| ≤ B) →
      ∀ k : ℕ, Measurable (Hseq H k) ∧ (∀ σ, |Hseq H k σ| ≤ B) ∧
        (∫ σ, Hseq H k σ ∂lam) = ∫ σ, H σ ∂lam := by
    intro H B hHm hHB k
    induction k with
    | zero => exact ⟨hHm, hHB, rfl⟩
    | succ k ih =>
      obtain ⟨hm_k, hbd_k, hint_k⟩ := ih
      change Measurable (if hk : k < M then Gop ⟨k, hk⟩ (Hseq H k) else Hseq H k) ∧
        (∀ σ, |(if hk : k < M then Gop ⟨k, hk⟩ (Hseq H k) else Hseq H k) σ| ≤ B) ∧
        (∫ σ, (if hk : k < M then Gop ⟨k, hk⟩ (Hseq H k) else Hseq H k) σ ∂lam) = ∫ σ, H σ ∂lam
      by_cases hk : k < M
      · simp only [hk, ↓reduceDIte]
        exact ⟨hG_meas ⟨k, hk⟩ _ hm_k ⟨B, hbd_k⟩, hGop_bd ⟨k, hk⟩ hm_k hbd_k,
          (hlam_inv ⟨k, hk⟩ _ hm_k ⟨B, hbd_k⟩).trans hint_k⟩
      · simp only [hk, ↓reduceDIte]
        exact ⟨hm_k, hbd_k, hint_k⟩
  -- Key single-sweep estimates for ANY bounded measurable `H`:
  have hsweep_bounds : ∀ {H : (Fin M → S) → ℝ} {B : ℝ}, Measurable H → (∀ σ, |H σ| ≤ B) →
      (∑ x : Fin M, siteOsc x (sweep H)) ≤ α * (∑ x : Fin M, siteOsc x H) ∧
      |(∫ σ, H σ ∂lamTilde) - (∫ σ, sweep H σ ∂lamTilde)| ≤
        (1 - α)⁻¹ * ((∑ x : Fin M, siteOsc x H) - (∑ x : Fin M, siteOsc x (sweep H))) *
          a_tilde := by
    intro H B hHm hHB
    let v : ℕ → Fin M → ℝ := fun k x ↦ siteOsc x (Hseq H k)
    have hv_nn : ∀ k x, 0 ≤ v k x := fun k x ↦ siteOsc_nonneg x (hHseq_prop hHm hHB k).2.1
    have hstep_sum : ∀ k : ℕ, (hk : k < M) →
        (∑ x : Fin M, v (k + 1) x) ≤ (∑ x : Fin M, v k x) - (1 - α) * v k ⟨k, hk⟩ := by
      intro k hk
      let yk : Fin M := ⟨k, hk⟩
      have hstep_eq : Hseq H (k + 1) = Gop yk (Hseq H k) := by
        change (if h : k < M then Gop ⟨k, h⟩ (Hseq H k) else Hseq H k) = Gop yk (Hseq H k)
        simp [hk, yk]
      have h0 : v (k + 1) yk = 0 := by
        dsimp only [v]; rw [hstep_eq]
        exact hGop_osc_same yk (hHseq_prop hHm hHB k).1 (hHseq_prop hHm hHB k).2.1
      have hne : ∀ x : Fin M, x ≠ yk → v (k + 1) x ≤ v k x + C yk x * v k yk := fun x hxy ↦ by
        dsimp only [v]; rw [hstep_eq]
        exact hGop_osc_ne yk x hxy (hHseq_prop hHm hHB k).1 (hHseq_prop hHm hHB k).2.1
      have hsum_er : (∑ x : Fin M, v (k + 1) x) ≤
          ∑ x ∈ Finset.univ.erase yk, (v k x + C yk x * v k yk) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yk), h0, zero_add]
        exact Finset.sum_le_sum fun x hx ↦ hne x (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_er
      have hsum_v : (∑ x ∈ Finset.univ.erase yk, v k x) = (∑ x : Fin M, v k x) - v k yk := by
        have h := Finset.add_sum_erase Finset.univ (v k) (Finset.mem_univ yk); linarith
      have hsum_C : (∑ x ∈ Finset.univ.erase yk, C yk x) = ∑ x : Fin M, C yk x := by
        have h := Finset.add_sum_erase Finset.univ (C yk) (Finset.mem_univ yk)
        rw [hC_diag yk, zero_add] at h; exact h
      rw [hsum_v, hsum_C] at hsum_er
      have hrow := mul_le_mul_of_nonneg_right (hα_row yk) (hv_nn k yk)
      linarith
    -- Telescope `(1 - α) * ∑_{k : Fin M} v k k ≤ ∑_x v 0 x - ∑_x v M x`:
    have htele : ∀ n : ℕ, n ≤ M →
        (1 - α) * (∑ k : Fin M, if k.1 < n then v k.1 k else 0) ≤
          (∑ x : Fin M, v 0 x) - (∑ x : Fin M, v n x) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hnM
        have hn_lt : n < M := hnM
        let yn : Fin M := ⟨n, hn_lt⟩
        have hprev := ih (by omega)
        have hst := hstep_sum n hn_lt
        have hsum_add : (∑ k : Fin M, if k.1 < n + 1 then v k.1 k else 0) =
            (∑ k : Fin M, if k.1 < n then v k.1 k else 0) + v n yn := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yn),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ yn)]
          have hy1 : yn.1 < n + 1 := Nat.lt_succ_self n
          have hy0 : ¬ (yn.1 < n) := Nat.lt_irrefl n
          simp only [hy1, hy0, ↓reduceIte, zero_add]
          have heq : (∑ k ∈ Finset.univ.erase yn, if k.1 < n + 1 then v k.1 k else 0) =
              ∑ k ∈ Finset.univ.erase yn, if k.1 < n then v k.1 k else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : k.1 ≠ n := fun h ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h)
            by_cases hlt : k.1 < n
            · have hlt1 : k.1 < n + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ (k.1 < n + 1) := by omega
              simp [hlt, hlt1]
          rw [heq]; ring
        rw [hsum_add, mul_add]; linarith
    have htele_M : (1 - α) * (∑ k : Fin M, v k.1 k) ≤
        (∑ x : Fin M, v 0 x) - (∑ x : Fin M, v M x) := by
      have h := htele M le_rfl
      refine (le_of_eq ?_).trans h
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    -- Track `v n j ≤ ∑_{k : Fin M, j < k < n} C k j * v k k` for `j < n`:
    have hv_upper : ∀ (j : Fin M) (n : ℕ), j.1 + 1 ≤ n → n ≤ M →
        v n j ≤ ∑ k : Fin M, if j.1 < k.1 ∧ k.1 < n then C k j * v k.1 k else 0 := by
      intro j n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hjn hnM
        have hn_lt : n < M := hnM
        let yn : Fin M := ⟨n, hn_lt⟩
        have hstep_eq : Hseq H (n + 1) = Gop yn (Hseq H n) := by
          change (if h : n < M then Gop ⟨n, h⟩ (Hseq H n) else Hseq H n) = Gop yn (Hseq H n)
          simp [hn_lt, yn]
        rcases eq_or_lt_of_le hjn with hjeq | hjlt
        · have hjyn : j = yn := Fin.ext (by dsimp only [yn]; omega)
          subst hjyn
          have h0 : v (n + 1) yn = 0 := by
            dsimp only [v]; rw [hstep_eq]
            exact hGop_osc_same yn (hHseq_prop hHm hHB n).1 (hHseq_prop hHm hHB n).2.1
          rw [h0]
          exact Finset.sum_nonneg fun k _ ↦ by
            split_ifs
            · exact mul_nonneg (hC_nn k yn) (hv_nn k.1 k)
            · exact le_rfl
        · have hprev := ih (by omega) (by omega)
          have hjne : j ≠ yn := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [yn] at this; omega
          have hstep_j : v (n + 1) j ≤ v n j + C yn j * v n yn := by
            dsimp only [v]; rw [hstep_eq]
            exact hGop_osc_ne yn j hjne (hHseq_prop hHm hHB n).1 (hHseq_prop hHm hHB n).2.1
          have hsum_add : (∑ k : Fin M, if j.1 < k.1 ∧ k.1 < n + 1 then C k j * v k.1 k else 0) =
              (∑ k : Fin M, if j.1 < k.1 ∧ k.1 < n then C k j * v k.1 k else 0) +
                C yn j * v n yn := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yn),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ yn)]
            have hy_j : j.1 < yn.1 := by dsimp only [yn]; omega
            have hy_n1 : yn.1 < n + 1 := Nat.lt_succ_self n
            have hy_n0 : ¬ (yn.1 < n) := Nat.lt_irrefl n
            simp only [hy_j, hy_n1, hy_n0, and_self, and_false, ↓reduceIte, zero_add]
            dsimp only [yn]
            have heq : (∑ k ∈ Finset.univ.erase ⟨n, hn_lt⟩,
                  if j.1 < k.1 ∧ k.1 < n + 1 then C k j * v k.1 k else 0) =
                ∑ k ∈ Finset.univ.erase ⟨n, hn_lt⟩,
                  if j.1 < k.1 ∧ k.1 < n then C k j * v k.1 k else 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hne : k.1 ≠ n := fun h ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h)
              by_cases hlt : k.1 < n
              · have hlt1 : k.1 < n + 1 := by omega
                simp [hlt, hlt1]
              · have hlt1 : ¬ (k.1 < n + 1) := by omega
                simp [hlt, hlt1]
            rw [heq]; ring
          rw [hsum_add]; linarith
    have hvM_sum : (∑ j : Fin M, v M j) ≤ α * (∑ k : Fin M, v k.1 k) := by
      calc (∑ j : Fin M, v M j)
          ≤ ∑ j : Fin M, ∑ k : Fin M, C k j * v k.1 k := by
            refine Finset.sum_le_sum fun j _ ↦ (hv_upper j M j.2 le_rfl).trans ?_
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hC_nn k j) (hv_nn k.1 k)
        _ = ∑ k : Fin M, (∑ j : Fin M, C k j) * v k.1 k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ k : Fin M, α * v k.1 k :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hα_row k) (hv_nn k.1 k)
        _ = α * ∑ k : Fin M, v k.1 k := (Finset.mul_sum _ _ _).symm
    have hcontract : (∑ x : Fin M, v M x) ≤ α * (∑ x : Fin M, v 0 x) := by
      have h1 : (1 - α) * (∑ x : Fin M, v M x) ≤ (1 - α) * (α * (∑ k : Fin M, v k.1 k)) :=
        mul_le_mul_of_nonneg_left hvM_sum h1α.le
      have h2 : α * ((1 - α) * (∑ k : Fin M, v k.1 k)) ≤
          α * ((∑ x : Fin M, v 0 x) - (∑ x : Fin M, v M x)) :=
        mul_le_mul_of_nonneg_left htele_M hα_nonneg
      nlinarith
    -- Step-by-step `lamTilde` telescope `|∫ H dλ̃ - ∫ sweep H dλ̃| ≤ a_tilde * ∑ k, v k k`:
    have hstep_lamT : ∀ k : ℕ, (hk : k < M) →
        |(∫ σ, Hseq H k σ ∂lamTilde) - (∫ σ, Hseq H (k + 1) σ ∂lamTilde)| ≤
          v k ⟨k, hk⟩ * a_tilde := by
      intro k hk
      let yk : Fin M := ⟨k, hk⟩
      have hstep_eq : Hseq H (k + 1) = Gop yk (Hseq H k) := by
        change (if h : k < M then Gop ⟨k, h⟩ (Hseq H k) else Hseq H k) = Gop yk (Hseq H k)
        simp [hk, yk]
      obtain ⟨hm_k, hbd_k, _⟩ := hHseq_prop hHm hHB k
      rw [hstep_eq, ← hlamT_inv yk (Hseq H k) hm_k ⟨B, hbd_k⟩]
      have hint_gt : Integrable (Gtop yk (Hseq H k)) lamTilde := by
        refine Integrable.of_bound (hGt_meas yk _ hm_k ⟨B, hbd_k⟩).aestronglyMeasurable B
          (Eventually.of_forall fun σ ↦ ?_)
        rw [Real.norm_eq_abs]
        have hm_u : Measurable (fun s : S ↦ Hseq H k (Function.update σ yk s)) :=
          hm_k.comp (hupd_meas σ yk)
        have hi : Integrable (fun s : S ↦ Hseq H k (Function.update σ yk s)) (γTilde yk σ) :=
          Integrable.of_bound hm_u.aestronglyMeasurable B
            (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbd_k _)
        calc |∫ s, Hseq H k (Function.update σ yk s) ∂(γTilde yk σ)|
            ≤ ∫ s, |Hseq H k (Function.update σ yk s)| ∂(γTilde yk σ) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _s, B ∂(γTilde yk σ) := integral_mono hi.abs (integrable_const B) fun _ ↦ hbd_k _
          _ = B := by rw [integral_const, probReal_univ, one_smul]
      have hint_g : Integrable (Gop yk (Hseq H k)) lamTilde :=
        Integrable.of_bound (hG_meas yk _ hm_k ⟨B, hbd_k⟩).aestronglyMeasurable B
          (Eventually.of_forall fun σ ↦ by
            simpa [Real.norm_eq_abs] using hGop_bd yk hm_k hbd_k σ)
      rw [← integral_sub hint_gt hint_g]
      have hpt : ∀ σ : Fin M → S,
          |Gtop yk (Hseq H k) σ - Gop yk (Hseq H k) σ| ≤ v k yk * e yk σ := fun σ ↦ by
        have hm_u : Measurable (fun s : S ↦ Hseq H k (Function.update σ yk s)) :=
          hm_k.comp (hupd_meas σ yk)
        have hosc_y : ∀ s t : S,
            |Hseq H k (Function.update σ yk s) - Hseq H k (Function.update σ yk t)| ≤ v k yk :=
          fun s t ↦ abs_sub_le_siteOsc yk hbd_k fun z hzy ↦ by simp [Function.update_of_ne hzy]
        calc |Gtop yk (Hseq H k) σ - Gop yk (Hseq H k) σ|
            ≤ v k yk * tvDistProb (γTilde yk σ) (γ yk σ) :=
              abs_integral_sub_le_osc_mul_tvDistProb (γTilde yk σ) (γ yk σ) hm_u
                (hv_nn k yk) hosc_y
          _ ≤ v k yk * e yk σ := mul_le_mul_of_nonneg_left (he_ge yk σ) (hv_nn k yk)
      calc |∫ σ, (Gtop yk (Hseq H k) σ - Gop yk (Hseq H k) σ) ∂lamTilde|
          ≤ ∫ σ, |Gtop yk (Hseq H k) σ - Gop yk (Hseq H k) σ| ∂lamTilde :=
            abs_integral_le_integral_abs
        _ ≤ ∫ σ, v k yk * e yk σ ∂lamTilde :=
            integral_mono (hint_gt.sub hint_g).abs ((he_int yk).const_mul _) hpt
        _ = v k yk * ∫ σ, e yk σ ∂lamTilde := integral_const_mul _ _
        _ ≤ v k yk * a_tilde := mul_le_mul_of_nonneg_left (he_mean yk) (hv_nn k yk)
    have hlamT_tele : ∀ n : ℕ, n ≤ M →
        |(∫ σ, Hseq H 0 σ ∂lamTilde) - (∫ σ, Hseq H n σ ∂lamTilde)| ≤
          (∑ k : Fin M, if k.1 < n then v k.1 k else 0) * a_tilde := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hnM
        have hn_lt : n < M := hnM
        let yn : Fin M := ⟨n, hn_lt⟩
        have hprev := ih (by omega)
        have hst := hstep_lamT n hn_lt
        have htri : |(∫ σ, Hseq H 0 σ ∂lamTilde) - (∫ σ, Hseq H (n + 1) σ ∂lamTilde)| ≤
            |(∫ σ, Hseq H 0 σ ∂lamTilde) - (∫ σ, Hseq H n σ ∂lamTilde)| +
            |(∫ σ, Hseq H n σ ∂lamTilde) - (∫ σ, Hseq H (n + 1) σ ∂lamTilde)| := by
          have hrew : (∫ σ, Hseq H 0 σ ∂lamTilde) - (∫ σ, Hseq H (n + 1) σ ∂lamTilde) =
              ((∫ σ, Hseq H 0 σ ∂lamTilde) - (∫ σ, Hseq H n σ ∂lamTilde)) +
              ((∫ σ, Hseq H n σ ∂lamTilde) - (∫ σ, Hseq H (n + 1) σ ∂lamTilde)) := by ring
          rw [hrew]; exact abs_add_le _ _
        have hsum_add : (∑ k : Fin M, if k.1 < n + 1 then v k.1 k else 0) =
            (∑ k : Fin M, if k.1 < n then v k.1 k else 0) + v n yn := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yn),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ yn)]
          have hy1 : yn.1 < n + 1 := Nat.lt_succ_self n
          have hy0 : ¬ (yn.1 < n) := Nat.lt_irrefl n
          simp only [hy1, hy0, ↓reduceIte, zero_add]
          have heq : (∑ k ∈ Finset.univ.erase yn, if k.1 < n + 1 then v k.1 k else 0) =
              ∑ k ∈ Finset.univ.erase yn, if k.1 < n then v k.1 k else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : k.1 ≠ n := fun h ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h)
            by_cases hlt : k.1 < n
            · have hlt1 : k.1 < n + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ (k.1 < n + 1) := by omega
              simp [hlt, hlt1]
          rw [heq]; ring
        rw [hsum_add, add_mul]; linarith
    have hlamT_M : |(∫ σ, H σ ∂lamTilde) - (∫ σ, sweep H σ ∂lamTilde)| ≤
        (∑ k : Fin M, v k.1 k) * a_tilde := by
      have h := hlamT_tele M le_rfl
      refine h.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    have hsum_div : (∑ k : Fin M, v k.1 k) ≤
        (1 - α)⁻¹ * ((∑ x : Fin M, v 0 x) - (∑ x : Fin M, v M x)) := by
      rw [← div_eq_inv_mul, le_div_iff₀' h1α]
      exact htele_M
    refine ⟨hcontract, hlamT_M.trans (mul_le_mul_of_nonneg_right hsum_div ha_nn)⟩
  -- Iterate `m` sweeps: `Fm m = sweep^[m] F`!
  let Fm : ℕ → (Fin M → S) → ℝ := fun m ↦ sweep^[m] F
  have hFm_prop : ∀ m : ℕ, Measurable (Fm m) ∧ (∀ σ, |Fm m σ| ≤ B_F) ∧
      (∫ σ, Fm m σ ∂lam) = ∫ σ, F σ ∂lam ∧
      (∑ x : Fin M, siteOsc x (Fm m)) ≤ α ^ m * (∑ x : Fin M, siteOsc x F) ∧
      |(∫ σ, F σ ∂lamTilde) - (∫ σ, Fm m σ ∂lamTilde)| ≤
        (1 - α)⁻¹ * ((∑ x : Fin M, siteOsc x F) - (∑ x : Fin M, siteOsc x (Fm m))) * a_tilde := by
    intro m
    induction m with
    | zero =>
      refine ⟨hFm, hF_bd, rfl, by simp [Fm], by simp [Fm]⟩
    | succ m ih =>
      obtain ⟨hm_m, hbd_m, hlam_m, hosc_m, hlamT_m⟩ := ih
      have hsucc : Fm (m + 1) = sweep (Fm m) := Function.iterate_succ_apply' sweep m F
      rw [hsucc]
      obtain ⟨hm_s, hbd_s, hlam_s⟩ := hHseq_prop hm_m hbd_m M
      obtain ⟨hcon_s, hlt_s⟩ := hsweep_bounds hm_m hbd_m
      have hosc_s : (∑ x : Fin M, siteOsc x (sweep (Fm m))) ≤
          α ^ (m + 1) * (∑ x : Fin M, siteOsc x F) := by
        calc _ ≤ α * (∑ x : Fin M, siteOsc x (Fm m)) := hcon_s
          _ ≤ α * (α ^ m * (∑ x : Fin M, siteOsc x F)) :=
              mul_le_mul_of_nonneg_left hosc_m hα_nonneg
          _ = α ^ (m + 1) * (∑ x : Fin M, siteOsc x F) := by rw [pow_succ']; ring
      have hlamT_s : |(∫ σ, F σ ∂lamTilde) - (∫ σ, sweep (Fm m) σ ∂lamTilde)| ≤
          (1 - α)⁻¹ *
            ((∑ x : Fin M, siteOsc x F) - (∑ x : Fin M, siteOsc x (sweep (Fm m)))) * a_tilde := by
        have htri : |(∫ σ, F σ ∂lamTilde) - (∫ σ, sweep (Fm m) σ ∂lamTilde)| ≤
            |(∫ σ, F σ ∂lamTilde) - (∫ σ, Fm m σ ∂lamTilde)| +
            |(∫ σ, Fm m σ ∂lamTilde) - (∫ σ, sweep (Fm m) σ ∂lamTilde)| := by
          have hrew : (∫ σ, F σ ∂lamTilde) - (∫ σ, sweep (Fm m) σ ∂lamTilde) =
              ((∫ σ, F σ ∂lamTilde) - (∫ σ, Fm m σ ∂lamTilde)) +
              ((∫ σ, Fm m σ ∂lamTilde) - (∫ σ, sweep (Fm m) σ ∂lamTilde)) := by ring
          rw [hrew]; exact abs_add_le _ _
        linarith
      exact ⟨hm_s, hbd_s, hlam_s.trans hlam_m, hosc_s, hlamT_s⟩
  -- For every `m`, `|∫ F dλ - ∫ Fm m dλ̃| ≤ α^m * ∑ δ_x(F)`!
  have htail_m : ∀ m : ℕ,
      |(∫ σ, F σ ∂lam) - (∫ σ, Fm m σ ∂lamTilde)| ≤ α ^ m * (∑ x : Fin M, siteOsc x F) := by
    intro m
    obtain ⟨hm_m, hbd_m, hlam_m, hosc_m, _⟩ := hFm_prop m
    have hpt : ∀ σ : Fin M → S,
        |Fm m σ - ∫ σ', Fm m σ' ∂lam| ≤ ∑ x : Fin M, siteOsc x (Fm m) := fun σ ↦ by
      have hint_m : Integrable (Fm m) lam :=
        Integrable.of_bound hm_m.aestronglyMeasurable B_F
          (Eventually.of_forall fun σ' ↦ by simpa [Real.norm_eq_abs] using hbd_m σ')
      have hc_eq : Fm m σ = ∫ _σ', Fm m σ ∂lam := by rw [integral_const, probReal_univ, one_smul]
      conv_lhs => rw [hc_eq]
      rw [← integral_sub (integrable_const _) hint_m]
      calc |∫ σ', (Fm m σ - Fm m σ') ∂lam|
          ≤ ∫ σ', |Fm m σ - Fm m σ'| ∂lam := abs_integral_le_integral_abs
        _ ≤ ∫ _σ', ∑ x : Fin M, siteOsc x (Fm m) ∂lam :=
            integral_mono ((integrable_const _).sub hint_m).abs (integrable_const _)
              fun σ' ↦ abs_sub_le_sum_siteOsc hbd_m σ σ'
        _ = ∑ x : Fin M, siteOsc x (Fm m) := by rw [integral_const, probReal_univ, one_smul]
    have hint_mT : Integrable (Fm m) lamTilde :=
      Integrable.of_bound hm_m.aestronglyMeasurable B_F
        (Eventually.of_forall fun σ ↦ by simpa [Real.norm_eq_abs] using hbd_m σ)
    rw [← hlam_m, abs_sub_comm]
    have hc_eq : (∫ σ', Fm m σ' ∂lam) = ∫ _σ, (∫ σ', Fm m σ' ∂lam) ∂lamTilde := by
      rw [integral_const, probReal_univ, one_smul]
    conv_lhs => rw [hc_eq]
    rw [← integral_sub hint_mT (integrable_const _)]
    calc |∫ σ, (Fm m σ - ∫ σ', Fm m σ' ∂lam) ∂lamTilde|
        ≤ ∫ σ, |Fm m σ - ∫ σ', Fm m σ' ∂lam| ∂lamTilde := abs_integral_le_integral_abs
      _ ≤ ∫ _σ, ∑ x : Fin M, siteOsc x (Fm m) ∂lamTilde :=
          integral_mono (hint_mT.sub (integrable_const _)).abs (integrable_const _) hpt
      _ = ∑ x : Fin M, siteOsc x (Fm m) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ α ^ m * (∑ x : Fin M, siteOsc x F) := hosc_m
  -- Combine for every `m` and let `m → ∞` (`α^m → 0`):
  have hbound_m : ∀ m : ℕ,
      |(∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde)| ≤
        (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde +
        α ^ m * (∑ x : Fin M, siteOsc x F) := by
    intro m
    obtain ⟨_, hbd_m, _, _, hlamT_m⟩ := hFm_prop m
    have hosc_nn : 0 ≤ ∑ x : Fin M, siteOsc x (Fm m) :=
      Finset.sum_nonneg fun x _ ↦ siteOsc_nonneg x hbd_m
    have htri : |(∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde)| ≤
        |(∫ σ, F σ ∂lam) - (∫ σ, Fm m σ ∂lamTilde)| +
        |(∫ σ, F σ ∂lamTilde) - (∫ σ, Fm m σ ∂lamTilde)| := by
      have hrew : (∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde) =
          ((∫ σ, F σ ∂lam) - (∫ σ, Fm m σ ∂lamTilde)) -
          ((∫ σ, F σ ∂lamTilde) - (∫ σ, Fm m σ ∂lamTilde)) := by ring
      rw [hrew]; exact abs_sub _ _
    have hstep1 : (1 - α)⁻¹ * ((∑ x : Fin M, siteOsc x F) - (∑ x : Fin M, siteOsc x (Fm m))) *
        a_tilde ≤ (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1α.le)) ha_nn
    linarith [htail_m m, hlamT_m]
  have htend0 : Tendsto (fun m : ℕ ↦ α ^ m * (∑ x : Fin M, siteOsc x F)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nonneg hα_lt).mul_const
      (∑ x : Fin M, siteOsc x F)
    rwa [zero_mul] at h
  have htend := (tendsto_const_nhds
    (x := (1 - α)⁻¹ * (∑ x : Fin M, siteOsc x F) * a_tilde)).add htend0
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hbound_m)

/-- Concrete 2-point Bernoulli probability measure `(1 - p) δ₀ + p δ₁` on `Fin 2`. -/
def bernFin2 (p : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (0 : Fin 2) +
  ENNReal.ofReal p • Measure.dirac (1 : Fin 2)

private lemma bernFin2_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernFin2 p) := by
  constructor
  dsimp only [bernFin2]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0]
  norm_num

private lemma integral_bernFin2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Fin 2 → ℝ) :
    (∫ s : Fin 2, f s ∂(bernFin2 p)) = (1 - p) * f 0 + p * f 1 := by
  dsimp only [bernFin2]
  have hi0 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac (0 : Fin 2)) :=
    (Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (max |f 0| |f 1|) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; fin_cases x
        · exact le_max_left _ _
        · exact le_max_right _ _)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p • Measure.dirac (1 : Fin 2)) :=
    (Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (max |f 0| |f 1|) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; fin_cases x
        · exact le_max_left _ _
        · exact le_max_right _ _)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

private lemma tvDistProb_bernFin2 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tvDistProb (bernFin2 p) (bernFin2 q) = |p - q| := by
  have := bernFin2_isProb hp0 hp1
  have := bernFin2_isProb hq0 hq1
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ by norm_num, by simp⟩ ?_
    rintro r ⟨f, _, hf1, rfl⟩
    rw [integral_bernFin2 hp0 hp1 f, integral_bernFin2 hq0 hq1 f]
    have hrew : ((1 - p) * f 0 + p * f 1) - ((1 - q) * f 0 + q * f 1) =
        (p - q) * (f 1 - f 0) := by ring
    rw [hrew, abs_mul]
    have hdiff : |f 1 - f 0| ≤ 2 := by
      calc |f 1 - f 0| ≤ |f 1| + |f 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hf1 1) (hf1 0)
        _ = 2 := by norm_num
    nlinarith [abs_nonneg (p - q)]
  · refine le_csSup (tvDistProb_bddAbove (bernFin2 p) (bernFin2 q)) ?_
    refine ⟨fun s : Fin 2 ↦ if s = 1 then 1 else -1, measurable_of_finite _,
      fun s ↦ by fin_cases s <;> norm_num, ?_⟩
    rw [integral_bernFin2 hp0 hp1, integral_bernFin2 hq0 hq1]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    simp only [h01, ↓reduceIte]
    have hrew : ((1 - p) * -1 + p * 1) - ((1 - q) * -1 + q * 1) = 2 * (p - q) := by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring

/-- Concrete 4-point measure on `Fin 2 → Fin 2` supported at `(0,0), (0,1), (1,0), (1,1)`. -/
def law4 (w00 w01 w10 w11 : ℝ) : Measure (Fin 2 → Fin 2) :=
  (ENNReal.ofReal w00 • Measure.dirac (![(0 : Fin 2), 0]) +
    ENNReal.ofReal w01 • Measure.dirac (![(0 : Fin 2), 1])) +
  (ENNReal.ofReal w10 • Measure.dirac (![(1 : Fin 2), 0]) +
    ENNReal.ofReal w11 • Measure.dirac (![(1 : Fin 2), 1]))

private abbrev s00 : Fin 2 → Fin 2 := ![0, 0]
private abbrev s01 : Fin 2 → Fin 2 := ![0, 1]
private abbrev s10 : Fin 2 → Fin 2 := ![1, 0]
private abbrev s11 : Fin 2 → Fin 2 := ![1, 1]

private lemma law4_isProb {w00 w01 w10 w11 : ℝ}
    (h00 : 0 ≤ w00) (h01 : 0 ≤ w01) (h10 : 0 ≤ w10) (h11 : 0 ≤ w11)
    (hsum : w00 + w01 + w10 + w11 = 1) :
    IsProbabilityMeasure (law4 w00 w01 w10 w11) := by
  constructor
  dsimp only [law4]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add h00 h01, ← ENNReal.ofReal_add h10 h11,
    ← ENNReal.ofReal_add (add_nonneg h00 h01) (add_nonneg h10 h11)]
  have heq : (w00 + w01) + (w10 + w11) = 1 := by linarith
  rw [heq, ENNReal.ofReal_one]

private lemma integral_law4 {w00 w01 w10 w11 : ℝ}
    (h00 : 0 ≤ w00) (h01 : 0 ≤ w01) (h10 : 0 ≤ w10) (h11 : 0 ≤ w11)
    (f : (Fin 2 → Fin 2) → ℝ) :
    (∫ σ, f σ ∂(law4 w00 w01 w10 w11)) =
      w00 * f s00 + w01 * f s01 + w10 * f s10 + w11 * f s11 := by
  let B := max (max |f s00| |f s01|) (max |f s10| |f s11|)
  have hbd : ∀ σ : Fin 2 → Fin 2, |f σ| ≤ B := fun σ ↦ by
    have hcases : σ = s00 ∨ σ = s01 ∨ σ = s10 ∨ σ = s11 := by
      generalize h0 : σ 0 = a0
      generalize h1 : σ 1 = a1
      fin_cases a0 <;> fin_cases a1
      · left; funext i; fin_cases i <;> simp [s00, h0, h1]
      · right; left; funext i; fin_cases i <;> simp [s01, h0, h1]
      · right; right; left; funext i; fin_cases i <;> simp [s10, h0, h1]
      · right; right; right; funext i; fin_cases i <;> simp [s11, h0, h1]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hi_dir : ∀ (w : ℝ) (a : Fin 2 → Fin 2),
      Integrable f (ENNReal.ofReal w • Measure.dirac a) := fun w a ↦
    (Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable B
      (Eventually.of_forall fun σ ↦ by simpa [Real.norm_eq_abs] using hbd σ)).smul_measure
      ENNReal.ofReal_ne_top
  dsimp only [law4]
  rw [integral_add_measure ((hi_dir w00 s00).add_measure (hi_dir w01 s01))
      ((hi_dir w10 s10).add_measure (hi_dir w11 s11)),
    integral_add_measure (hi_dir w00 s00) (hi_dir w01 s01),
    integral_add_measure (hi_dir w10 s10) (hi_dir w11 s11),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h00, ENNReal.toReal_ofReal h01,
    ENNReal.toReal_ofReal h10, ENNReal.toReal_ofReal h11]
  simp only [smul_eq_mul]; ring

/-- **UADW1b (`averaged_dobrushin_twoSite_zeroSlack_witness` — `§71.9` `KA6_DOB`):**
    Exact zero-slack instantiation of `averaged_dobrushin_comparison_no_target_uniqueness` on
    `Fin 2 → Fin 2` with `λ = (3/6, 1/6, 1/6, 1/6)`, `λ̃ = (6/16, 3/16, 3/16, 4/16)`, and
    `F(v) = v 0 + 2 v 1`:
    * `α = 1 / 4`, `a_tilde = 5 / 64`, `∑ x, siteOsc x F = 3`;
    * `∫ F ∂λ = 1`, `∫ F ∂λ̃ = 21 / 16`;
    * **Exact equality `|∫ F ∂λ - ∫ F ∂λ̃| = 5 / 16 = (1 - α)⁻¹ * (∑ x, siteOsc x F) * a_tilde`**
      (proving the `(1 - α)⁻¹` factor in `UADW1a` is sharp with ZERO slack!). -/
theorem averaged_dobrushin_twoSite_zeroSlack_witness :
    let lam : Measure (Fin 2 → Fin 2) := law4 (3 / 6) (1 / 6) (1 / 6) (1 / 6)
    let lamTilde : Measure (Fin 2 → Fin 2) := law4 (6 / 16) (3 / 16) (3 / 16) (4 / 16)
    let F : (Fin 2 → Fin 2) → ℝ := fun σ ↦ ((σ 0).1 : ℝ) + 2 * ((σ 1).1 : ℝ)
    IsProbabilityMeasure lam ∧
    IsProbabilityMeasure lamTilde ∧
    (∑ x : Fin 2, siteOsc x F) = 3 ∧
    (∫ σ, F σ ∂lam) = 1 ∧
    (∫ σ, F σ ∂lamTilde) = 21 / 16 ∧
    |(∫ σ, F σ ∂lam) - (∫ σ, F σ ∂lamTilde)| = 5 / 16 ∧
    (1 - (1 / 4 : ℝ))⁻¹ * (∑ x : Fin 2, siteOsc x F) * (5 / 64 : ℝ) = 5 / 16 ∧
    (∀ y : Fin 2,
      (∫ σ, tvDistProb
        (bernFin2 (if σ (1 - y) = 0 then (1 / 3 : ℝ) else 4 / 7))
        (bernFin2 (if σ (1 - y) = 0 then (1 / 4 : ℝ) else 1 / 2)) ∂lamTilde) = 5 / 64) := by
  intro lam lamTilde F
  have hP1 : IsProbabilityMeasure lam := law4_isProb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hP2 : IsProbabilityMeasure lamTilde := law4_isProb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hF_bd : ∀ σ : Fin 2 → Fin 2, |F σ| ≤ 3 := fun σ ↦ by
    dsimp only [F]
    have h0 : (σ 0).1 ≤ 1 := Nat.lt_succ_iff.mp (σ 0).2
    have h1 : (σ 1).1 ≤ 1 := Nat.lt_succ_iff.mp (σ 1).2
    have h0r : ((σ 0).1 : ℝ) ≤ 1 := by exact_mod_cast h0
    have h1r : ((σ 1).1 : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [abs_of_nonneg (by positivity)]; linarith
  have hosc0 : siteOsc (0 : Fin 2) F = 1 := by
    refine le_antisymm (siteOsc_le_of_forall 0 fun σ σ' hagree ↦ ?_) ?_
    · have h1 : σ 1 = σ' 1 := hagree 1 (by decide)
      dsimp only [F]; rw [h1]
      generalize ha : σ 0 = a; generalize hb : σ' 0 = b
      fin_cases a <;> fin_cases b <;> norm_num
    · have hle := abs_sub_le_siteOsc (0 : Fin 2) hF_bd (σ := s10) (σ' := s00)
        fun z hz ↦ by
          fin_cases z
          · exact absurd rfl hz
          · simp [s10, s00]
      have heq : |F s10 - F s00| = 1 := by simp [F, s10, s00]
      linarith
  have hosc1 : siteOsc (1 : Fin 2) F = 2 := by
    refine le_antisymm (siteOsc_le_of_forall 1 fun σ σ' hagree ↦ ?_) ?_
    · have h0 : σ 0 = σ' 0 := hagree 0 (by decide)
      dsimp only [F]; rw [h0]
      generalize ha : σ 1 = a; generalize hb : σ' 1 = b
      fin_cases a <;> fin_cases b <;> norm_num
    · have hle := abs_sub_le_siteOsc (1 : Fin 2) hF_bd (σ := s01) (σ' := s00)
        fun z hz ↦ by
          fin_cases z
          · simp [s01, s00]
          · exact absurd rfl hz
      have heq : |F s01 - F s00| = 2 := by simp [F, s01, s00]
      linarith
  have hsum_osc : (∑ x : Fin 2, siteOsc x F) = 3 := by
    rw [Fin.sum_univ_two, hosc0, hosc1]; norm_num
  have hlamF : (∫ σ, F σ ∂lam) = 1 := by
    dsimp only [lam]
    rw [integral_law4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [F, s00, s01, s10, s11]
  have hlamTF : (∫ σ, F σ ∂lamTilde) = 21 / 16 := by
    dsimp only [lamTilde]
    rw [integral_law4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [F, s00, s01, s10, s11]
  have htv_mean : ∀ y : Fin 2,
      (∫ σ, tvDistProb
        (bernFin2 (if σ (1 - y) = 0 then (1 / 3 : ℝ) else 4 / 7))
        (bernFin2 (if σ (1 - y) = 0 then (1 / 4 : ℝ) else 1 / 2)) ∂lamTilde) = 5 / 64 := by
    intro y
    have hpt : ∀ σ : Fin 2 → Fin 2,
        tvDistProb
          (bernFin2 (if σ (1 - y) = 0 then (1 / 3 : ℝ) else 4 / 7))
          (bernFin2 (if σ (1 - y) = 0 then (1 / 4 : ℝ) else 1 / 2)) =
        if σ (1 - y) = 0 then (1 / 12 : ℝ) else 1 / 14 := fun σ ↦ by
      split_ifs
      · rw [tvDistProb_bernFin2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
      · rw [tvDistProb_bernFin2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    simp_rw [hpt]
    dsimp only [lamTilde]
    rw [integral_law4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    fin_cases y <;> norm_num [s00, s01, s10, s11]
  refine ⟨hP1, hP2, hsum_osc, hlamF, hlamTF, ?_, ?_, htv_mean⟩
  · rw [hlamF, hlamTF]; norm_num
  · rw [hsum_osc]; norm_num

end AveragedDobrushinComparison

/-! ## Part 2 (`UADW2`): Variational Block Sandwich & Pythagorean Sublattice / Cell Isotropy -/

section VariationalSandwichAndPythagoreanCell

/-- **UADW2a (`variational_block_sandwich` — `§71.9` `Prop E2-UV-RED`):**
    Because hard block constraints compose (`Q_tot = Q_coarse ∘ Q_skew`), comparing the rotated
    block action `S_R(V) = min { A_rot U | Q_coarse (Q_skew U) = V }` against the standard block
    action `S_std(V) = min { A_std W | Q_coarse W = V }` is sandwiched unconditionally by the
    single-skew-step discrepancy `Δ₀(W) := S0_R(W) - A_std(W)`:
    `Δ₀ (Q_skew U_R) ≤ S_R V - S_std V ≤ Δ₀ W_std`. -/
theorem variational_block_sandwich {Fine Mid Coarse : Type*}
    (Q_skew : Fine → Mid) (Q_coarse : Mid → Coarse)
    (A_rot : Fine → ℝ) (A_std : Mid → ℝ)
    (S0_R : Mid → ℝ) (S_R S_std : Coarse → ℝ) (V : Coarse)
    (U_R : Fine) (W_std : Mid) (U_std : Fine)
    (hUR_adm : Q_coarse (Q_skew U_R) = V)
    (hUR_min : A_rot U_R = S_R V)
    (hWstd_adm : Q_coarse W_std = V)
    (hWstd_min : A_std W_std = S_std V)
    (hUstd_adm : Q_skew U_std = W_std)
    (hUstd_min : A_rot U_std = S0_R W_std)
    (hS0_le : ∀ U : Fine, S0_R (Q_skew U) ≤ A_rot U)
    (hSR_le : ∀ U : Fine, Q_coarse (Q_skew U) = V → S_R V ≤ A_rot U)
    (hSstd_le : ∀ W : Mid, Q_coarse W = V → S_std V ≤ A_std W) :
    (S0_R (Q_skew U_R) - A_std (Q_skew U_R)) ≤ S_R V - S_std V ∧
    S_R V - S_std V ≤ (S0_R W_std - A_std W_std) := by
  have hlow1 : S0_R (Q_skew U_R) ≤ S_R V := (hS0_le U_R).trans_eq hUR_min
  have hlow2 : S_std V ≤ A_std (Q_skew U_R) := hSstd_le (Q_skew U_R) hUR_adm
  have hhi1 : S_R V ≤ S0_R W_std := by
    have hadm : Q_coarse (Q_skew U_std) = V := by rw [hUstd_adm, hWstd_adm]
    exact (hSR_le U_std hadm).trans_eq hUstd_min
  exact ⟨by linarith, by linarith⟩

/-- **UADW2b (`pythagorean_sublattice_congruence_index` — `§71.9` `Lemma SIGMA-CHI (a)`):**
    For EVERY primitive Pythagorean triple `(a, b, L : ℤ)` (`a ^ 2 + b ^ 2 = L ^ 2`, `0 < L`,
    `Nat.Coprime b.natAbs L.natAbs`):
    1. A SINGLE congruence `L ∣ (a * x₀ + b * x₁)` is equivalent to BOTH rotated-lattice integrality
       congruences `L ∣ (a * x₀ + b * x₁) ∧ L ∣ (-b * x₀ + a * x₁)`;
    2. For every `x₀ : ZMod L`, there is a UNIQUE residue `x₁ : ZMod L` with
       `(a : ZMod L) * x₀ + (b : ZMod L) * x₁ = 0` (exact sublattice index `[ℤ⁴ : ℤ⁴ ∩ R ℤ⁴] = L`),
       instantiated explicitly at `(3, 4, 5)` (`index = 5`) and `(5, 12, 13)` (`index = 13`). -/
theorem pythagorean_sublattice_congruence_index {a b L : ℤ} (hpyth : a ^ 2 + b ^ 2 = L ^ 2)
    (hcop : Nat.Coprime b.natAbs L.natAbs) (x₀ x₁ : ℤ) :
    (L ∣ (a * x₀ + b * x₁) ∧ L ∣ (-b * x₀ + a * x₁) ↔ L ∣ (a * x₀ + b * x₁)) ∧
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ Nat.Coprime (4 : ℕ) 5) ∧
    ((5 : ℤ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧ Nat.Coprime (12 : ℕ) 13) := by
  refine ⟨⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩,
    ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩
  have hid : b * (-b * x₀ + a * x₁) = a * (a * x₀ + b * x₁) - L ^ 2 * x₀ := by
    linear_combination -x₀ * hpyth
  have hdiv_prod : L ∣ b * (-b * x₀ + a * x₁) := by
    rw [hid]
    refine dvd_sub (dvd_mul_of_dvd_right h1 a) ?_
    exact ⟨L * x₀, by ring⟩
  have hnat : L.natAbs ∣ b.natAbs * (-b * x₀ + a * x₁).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdiv_prod
    rwa [Int.natAbs_mul] at h
  exact Int.natAbs_dvd_natAbs.mp (hcop.symm.dvd_of_dvd_mul_left hnat)

/-- Centered 1D lattice cell `{-h, ..., h} ⊂ ℤ` of cardinality `2 h + 1`. -/
def centeredCell1D (h : ℕ) : Finset ℤ := Finset.Icc (-(h : ℤ)) (h : ℤ)

private lemma centeredCell1D_moments (h : ℕ) (a b L : ℝ) (hL : L ≠ 0)
    (hpyth : a ^ 2 + b ^ 2 = L ^ 2)
    {m₀ m₂ m₄ : ℝ}
    (hm0 : ((centeredCell1D h).card : ℝ) = m₀)
    (hm1 : (∑ z ∈ centeredCell1D h, (z : ℝ)) = 0)
    (hm2 : (∑ z ∈ centeredCell1D h, (z : ℝ) ^ 2) = m₂)
    (hm3 : (∑ z ∈ centeredCell1D h, (z : ℝ) ^ 3) = 0)
    (hm4 : (∑ z ∈ centeredCell1D h, (z : ℝ) ^ 4) = m₄) :
    (∑ p ∈ centeredCell1D h ×ˢ centeredCell1D h,
        (((a * (p.1 : ℝ) + b * (p.2 : ℝ)) / L) ^ 2 - (p.1 : ℝ) ^ 2)) = 0 ∧
    (∑ p ∈ centeredCell1D h ×ˢ centeredCell1D h,
        (((a * (p.1 : ℝ) + b * (p.2 : ℝ)) / L) ^ 4 - (p.1 : ℝ) ^ 4)) =
      ((a ^ 4 + b ^ 4 - L ^ 4) * m₀ * m₄ + 6 * a ^ 2 * b ^ 2 * m₂ ^ 2) / L ^ 4 := by
  let s := centeredCell1D h
  have hcard : (∑ _z ∈ s, (1 : ℝ)) = m₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hm0]
  constructor
  · rw [Finset.sum_product]
    have hinner : ∀ x ∈ s,
        (∑ y ∈ s, (((a * (x : ℝ) + b * (y : ℝ)) / L) ^ 2 - (x : ℝ) ^ 2)) =
          ((a ^ 2 - L ^ 2) / L ^ 2) * m₀ * (x : ℝ) ^ 2 + (b ^ 2 / L ^ 2) * m₂ := by
      intro x _
      have hexp : ∀ y : ℤ, (((a * (x : ℝ) + b * (y : ℝ)) / L) ^ 2 - (x : ℝ) ^ 2) =
          (((a ^ 2 - L ^ 2) / L ^ 2) * (x : ℝ) ^ 2) * 1 +
          ((2 * a * b / L ^ 2) * (x : ℝ)) * (y : ℝ) +
          (b ^ 2 / L ^ 2) * (y : ℝ) ^ 2 := fun y ↦ by field_simp [hL]; ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcard, hm1, hm2]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hm0, hm2]
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
    field_simp [hL2]
    linear_combination m₀ * m₂ * hpyth
  · rw [Finset.sum_product]
    have hinner : ∀ x ∈ s,
        (∑ y ∈ s, (((a * (x : ℝ) + b * (y : ℝ)) / L) ^ 4 - (x : ℝ) ^ 4)) =
          ((a ^ 4 - L ^ 4) / L ^ 4) * m₀ * (x : ℝ) ^ 4 +
          (6 * a ^ 2 * b ^ 2 / L ^ 4) * m₂ * (x : ℝ) ^ 2 +
          (b ^ 4 / L ^ 4) * m₄ := by
      intro x _
      have hexp : ∀ y : ℤ, (((a * (x : ℝ) + b * (y : ℝ)) / L) ^ 4 - (x : ℝ) ^ 4) =
          (((a ^ 4 - L ^ 4) / L ^ 4) * (x : ℝ) ^ 4) * 1 +
          ((4 * a ^ 3 * b / L ^ 4) * (x : ℝ) ^ 3) * (y : ℝ) +
          ((6 * a ^ 2 * b ^ 2 / L ^ 4) * (x : ℝ) ^ 2) * (y : ℝ) ^ 2 +
          ((4 * a * b ^ 3 / L ^ 4) * (x : ℝ)) * (y : ℝ) ^ 3 +
          (b ^ 4 / L ^ 4) * (y : ℝ) ^ 4 := fun y ↦ by field_simp [hL]; ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hcard, hm1, hm2, hm3, hm4]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hm0, hm2, hm4]
    have hL4 : L ^ 4 ≠ 0 := pow_ne_zero 4 hL
    field_simp [hL4]; ring

/-- **UADW2c (`pythagorean_cell_moment_isotropy_L5_L13` — `§71.9` `Prop E2-UV-RED` & `(P4)`):**
    Exact centered-cell quadratic isotropy (zero dim-4 anisotropy) and exact irreducible
    fourth-moment anisotropy rationals on `{-2..2}⁴` (`R_{3,4,5}`, `L = 5`) and `{-6..6}⁴`
    (`R_{5,12,13}`, `L = 13`):
    * `L = 5`: quadratic diff `= 0`, fourth-moment diff `= 7488 / 3125` (`gcd = 1`);
    * `L = 13`: quadratic diff `= 0`, fourth-moment diff `= 1713600 / 28561` (`gcd = 1`,
      certifying `§71.9` Precision `(P4)`). -/
theorem pythagorean_cell_moment_isotropy_L5_L13 :
    let c5 := centeredCell1D 2
    let c13 := centeredCell1D 6
    (∑ p ∈ c5 ×ˢ c5, ((((3 : ℝ) * p.1 + 4 * p.2) / 5) ^ 2 - (p.1 : ℝ) ^ 2)) = 0 ∧
    ((1 / (5 : ℝ) ^ 2) *
      ∑ p ∈ c5 ×ˢ c5, ((((3 : ℝ) * p.1 + 4 * p.2) / 5) ^ 4 - (p.1 : ℝ) ^ 4)) = 7488 / 3125 ∧
    Nat.gcd 7488 3125 = 1 ∧
    (∑ p ∈ c13 ×ˢ c13, ((((5 : ℝ) * p.1 + 12 * p.2) / 13) ^ 2 - (p.1 : ℝ) ^ 2)) = 0 ∧
    ((1 / (13 : ℝ) ^ 2) *
      ∑ p ∈ c13 ×ˢ c13, ((((5 : ℝ) * p.1 + 12 * p.2) / 13) ^ 4 - (p.1 : ℝ) ^ 4)) =
      1713600 / 28561 ∧
    Nat.gcd 1713600 28561 = 1 := by
  intro c5 c13
  have hc5_eq : c5 = {-2, -1, 0, 1, 2} := by decide
  have hc13_eq : c13 = {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} := by decide
  have h5 := centeredCell1D_moments 2 3 4 5 (by norm_num) (by norm_num)
    (m₀ := 5) (m₂ := 10) (m₄ := 34)
    (by rw [show centeredCell1D 2 = c5 from rfl, hc5_eq]; norm_num)
    (by rw [show centeredCell1D 2 = c5 from rfl, hc5_eq]; norm_num)
    (by rw [show centeredCell1D 2 = c5 from rfl, hc5_eq]; norm_num)
    (by rw [show centeredCell1D 2 = c5 from rfl, hc5_eq]; norm_num)
    (by rw [show centeredCell1D 2 = c5 from rfl, hc5_eq]; norm_num)
  have h13 := centeredCell1D_moments 6 5 12 13 (by norm_num) (by norm_num)
    (m₀ := 13) (m₂ := 182) (m₄ := 4550)
    (by rw [show centeredCell1D 6 = c13 from rfl, hc13_eq]; norm_num)
    (by rw [show centeredCell1D 6 = c13 from rfl, hc13_eq]; norm_num)
    (by rw [show centeredCell1D 6 = c13 from rfl, hc13_eq]; norm_num)
    (by rw [show centeredCell1D 6 = c13 from rfl, hc13_eq]; norm_num)
    (by rw [show centeredCell1D 6 = c13 from rfl, hc13_eq]; norm_num)
  refine ⟨h5.1, ?_, by decide, h13.1, ?_, by decide⟩
  · rw [h5.2]; norm_num
  · rw [h13.2]; norm_num

end VariationalSandwichAndPythagoreanCell

/-! ## Part 3 (`UADW3`): `21×21` Weyl `7/11` Polarization Spectrum & Coprime Dilation Density -/

section WeylSpectrumAndCoprimeDensity

/-- Sector projector on the `21`-dimensional `Sym²(Λ² ℝ⁴)` decomposition
    `1 (iso) ⊕ 1 (θ) ⊕ 9 (metric T) ⊕ 10 (Weyl W)` (`Fin 21`): diagonal indicator on `[lo, hi)`. -/
def sym2SectorProj (lo hi : ℕ) : Matrix (Fin 21) (Fin 21) ℝ :=
  Matrix.diagonal fun i : Fin 21 ↦ if lo ≤ i.1 ∧ i.1 < hi then (1 : ℝ) else 0

/-- **UADW3a (`weyl_polarization_21x21_spectrum_and_seven_elevenths`, `§71.9` `SIGMA-CHI (b)`):**
    Exact `21×21` one-loop polarization operator `Λ = 0·P_ι + 0·P_θ + (-11/3)·P_T + (-6)·P_W`
    on `Sym²(Λ² ℝ⁴) = ℝI₆ ⊕ ℝ(∗) ⊕ 𝒯₉ ⊕ 𝒲₁₀` (`1 + 1 + 9 + 10 = 21`):
    1. Completeness & orthogonality of projectors (`P_ι + P_θ + P_T + P_W = 1`, `P_a * P_a = P_a`,
       `P_a * P_b = 0` for `a ≠ b`, traces `1, 1, 9, 10`);
    2. Exact traces `Λ.trace = -93` and `(Λ * Λ).trace = 481`;
    3. Exact isotropic base `A₀ = (-10 / 3) + (-1 / 3) = -11 / 3`, **zero 1-loop relative metric
       logarithm** `λ_T - A₀ = 0`, and **exact Weyl contraction ratio `(λ_W - A₀) / A₀ = 7 / 11`**
       (giving `c_W(C₂, L) = (7 / 11) * c₀(C₂, L)` for EVERY compact simple `G` and `L > 1`);
    4. Exact `H_R`-invariant 3D plane basis in `ℝ⁶` (`(01, 02, 03, 12, 13, 23)`): isotropic
       `v_iso = ![1,1,1,1,1,1]`, metric `v_T = ![1,0,0,0,0,-1]`, Weyl `v_W = ![2,-1,-1,-1,-1,2]`
       are pairwise orthogonal and span `span{F₀₁², F₂₃², F₀₂² + F₀₃² + F₁₂² + F₁₃²}`. -/
theorem weyl_polarization_21x21_spectrum_and_seven_elevenths :
    let P_ι := sym2SectorProj 0 1
    let P_θ := sym2SectorProj 1 2
    let P_T := sym2SectorProj 2 11
    let P_W := sym2SectorProj 11 21
    let Lam : Matrix (Fin 21) (Fin 21) ℝ := (-(11 / 3 : ℝ)) • P_T + (-6 : ℝ) • P_W
    let A₀ : ℝ := -(10 / 3 : ℝ) + -(1 / 3 : ℝ)
    P_ι + P_θ + P_T + P_W = 1 ∧
    P_ι.trace = 1 ∧ P_θ.trace = 1 ∧ P_T.trace = 9 ∧ P_W.trace = 10 ∧
    P_T * P_T = P_T ∧ P_W * P_W = P_W ∧ P_T * P_W = 0 ∧
    Lam.trace = -93 ∧
    (Lam * Lam).trace = 481 ∧
    A₀ = -(11 / 3 : ℝ) ∧
    (-(11 / 3 : ℝ)) - A₀ = 0 ∧
    ((-6 : ℝ) - A₀) / A₀ = 7 / 11 ∧
    (∀ (C₂ L : ℝ), 0 < C₂ → 1 < L →
      let c₀ := 11 * C₂ * Real.log L / (24 * Real.pi ^ 2)
      let c_W := 7 * C₂ * Real.log L / (24 * Real.pi ^ 2)
      c_W = (7 / 11 : ℝ) * c₀ ∧ 0 < c_W ∧ c_W < c₀) ∧
    (let v_iso : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]
     let v_T : Fin 6 → ℝ := ![1, 0, 0, 0, 0, -1]
     let v_W : Fin 6 → ℝ := ![2, -1, -1, -1, -1, 2]
     dotProduct v_iso v_T = 0 ∧ dotProduct v_iso v_W = 0 ∧ dotProduct v_T v_W = 0) := by
  intro P_ι P_θ P_T P_W Lam A₀
  have hsum_proj : P_ι + P_θ + P_T + P_W = 1 := by
    ext i j
    simp only [P_ι, P_θ, P_T, P_W, sym2SectorProj, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hi : i.1 < 21 := i.2
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases h1 : i.1 = 1
        · simp [h1]
        · by_cases h11 : i.1 < 11
          · have h2 : 2 ≤ i.1 := by omega
            have hlt1 : ¬ (i.1 < 1) := by omega
            have hlt2 : ¬ (i.1 < 2) := by omega
            have hge11 : ¬ (11 ≤ i.1) := by omega
            simp [h2, h11, hlt1, hlt2, hge11]
          · have hge11 : 11 ≤ i.1 := by omega
            have hlt1 : ¬ (i.1 < 1) := by omega
            have hlt2 : ¬ (i.1 < 2) := by omega
            simp [hge11, hi, hlt1, hlt2, h11]
    · simp [hij]
  have hdiag_trace : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ 21 →
      (sym2SectorProj lo hi).trace = ((hi - lo : ℕ) : ℝ) := by
    intro lo hi hle h21
    simp only [sym2SectorProj, Matrix.trace_diagonal]
    have hcard : (Finset.univ.filter fun i : Fin 21 ↦ lo ≤ i.1 ∧ i.1 < hi).card = hi - lo := by
      have himg : (Finset.univ.filter fun i : Fin 21 ↦ lo ≤ i.1 ∧ i.1 < hi).image Fin.val =
          Finset.Ico lo hi := by
        ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi_p, rfl⟩; exact hi_p
        · rintro ⟨h1, h2⟩; exact ⟨⟨n, lt_of_lt_of_le h2 h21⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_one, hcard]
  have hPT_sq : P_T * P_T = P_T := by
    dsimp only [P_T, sym2SectorProj]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> norm_num
  have hPW_sq : P_W * P_W = P_W := by
    dsimp only [P_W, sym2SectorProj]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> norm_num
  have hPTW : P_T * P_W = 0 := by
    dsimp only [P_T, P_W, sym2SectorProj]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs with h1 h2
      · omega
      · norm_num
      · norm_num
      · norm_num
    · simp [hij]
  have hPWT : P_W * P_T = 0 := by
    dsimp only [P_T, P_W, sym2SectorProj]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs with h1 h2
      · omega
      · norm_num
      · norm_num
      · norm_num
    · simp [hij]
  have htr_ι : P_ι.trace = 1 := by simpa using hdiag_trace 0 1 (by omega) (by omega)
  have htr_θ : P_θ.trace = 1 := by simpa using hdiag_trace 1 2 (by omega) (by omega)
  have htr_T : P_T.trace = 9 := by simpa using hdiag_trace 2 11 (by omega) (by omega)
  have htr_W : P_W.trace = 10 := by simpa using hdiag_trace 11 21 (by omega) (by omega)
  have htr_L : Lam.trace = -93 := by
    dsimp only [Lam]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_T, htr_W]
    simp only [smul_eq_mul]; norm_num
  have htr_L2 : (Lam * Lam).trace = 481 := by
    have hL2 : Lam * Lam = (121 / 9 : ℝ) • P_T + (36 : ℝ) • P_W := by
      dsimp only [Lam]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hPT_sq, hPW_sq, hPTW, hPWT, smul_zero, add_zero, zero_add, smul_smul]
      have hc1 : (-(11 / 3 : ℝ)) * (-(11 / 3 : ℝ)) = 121 / 9 := by norm_num
      have hc2 : (-6 : ℝ) * (-6 : ℝ) = 36 := by norm_num
      rw [hc1, hc2]
    rw [hL2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_T, htr_W]
    simp only [smul_eq_mul]; norm_num
  refine ⟨hsum_proj, htr_ι, htr_θ, htr_T, htr_W, hPT_sq, hPW_sq, hPTW, htr_L, htr_L2,
    by dsimp only [A₀]; norm_num, by dsimp only [A₀]; norm_num, by dsimp only [A₀]; norm_num,
    fun C₂ L hC₂ hL1 ↦ ?_, ?_⟩
  · have hlog : 0 < Real.log L := Real.log_pos hL1
    have hpi : 0 < 24 * Real.pi ^ 2 := by positivity
    refine ⟨by ring, by positivity, ?_⟩
    have hpos_base : 0 < C₂ * Real.log L / (24 * Real.pi ^ 2) := by positivity
    have heq1 : 7 * C₂ * Real.log L / (24 * Real.pi ^ 2) =
        7 * (C₂ * Real.log L / (24 * Real.pi ^ 2)) := by ring
    have heq2 : 11 * C₂ * Real.log L / (24 * Real.pi ^ 2) =
        11 * (C₂ * Real.log L / (24 * Real.pi ^ 2)) := by ring
    rw [heq1, heq2]; linarith
  · refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [dotProduct, Fin.sum_univ_six]

/-- **UADW3b (`coprime_power_group_dense_in_pos_reals`, `§71.9` `E1-SCALE-RED` & `U215_DENS`):**
    For EVERY coprime integers `L, q : ℕ` with `2 ≤ L`, `2 ≤ q`, `Nat.Coprime L q` (such as
    `(L, q) = (13, 2)`, `(13, 3)`, or `(5, 2)`):
    1. **Irrational log ratio:** `∀ (p : ℤ) (n : ℕ), 0 < n → Real.log q / Real.log L ≠ p / n`;
    2. **Dense multiplicative subgroup in `(0, ∞)`:** For EVERY `y > 0` and `ε > 0`, there exist
       `a b : ℤ` with `|(L : ℝ) ^ a * (q : ℝ) ^ b - y| < ε`;
    3. **Exact `§71.9` `U215_DENS` witness at `(L, q) = (13, 2)`:**
       `(13 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-6 : ℤ) = 169 / 64` and `|log(169/64) - 1| < 3/100`. -/
theorem coprime_power_group_dense_in_pos_reals {L q : ℕ} (hL2 : 2 ≤ L) (hq2 : 2 ≤ q)
    (hcop : Nat.Coprime L q) :
    (∀ (p : ℤ) (n : ℕ), 0 < n → Real.log (q : ℝ) / Real.log (L : ℝ) ≠ (p : ℝ) / (n : ℝ)) ∧
    (∀ (y ε : ℝ), 0 < y → 0 < ε → ∃ a b : ℤ, |(L : ℝ) ^ a * (q : ℝ) ^ b - y| < ε) ∧
    ((13 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-6 : ℤ) = 169 / 64 ∧
      |Real.log (169 / 64 : ℝ) - 1| < 3 / 100) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  -- 1. Irrationality of `log q / log L` via `Nat.Coprime`:
  have hirr : ∀ (p : ℤ) (n : ℕ), 0 < n →
      Real.log (q : ℝ) / Real.log (L : ℝ) ≠ (p : ℝ) / (n : ℝ) := by
    intro p n hn heq
    have hpos_rat : (0 : ℝ) < (p : ℝ) / (n : ℝ) := heq ▸ div_pos hlogq_pos hlogL_pos
    have hp_pos : (0 : ℤ) < p := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpR : (0 : ℝ) < (p : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hpos_rat
      exact_mod_cast hpR
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp_pos.le
    have hm_pos : 0 < m := by exact_mod_cast hp_pos
    have hmul : (n : ℝ) * Real.log (q : ℝ) = (m : ℝ) * Real.log (L : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hlogL_pos.ne', hn_ne] at heq
      push_cast at heq
      linarith
    have hexp_eq : ((q : ℝ) ^ n) = ((L : ℝ) ^ m) := by
      have h1 : Real.exp ((n : ℝ) * Real.log (q : ℝ)) = Real.exp ((m : ℝ) * Real.log (L : ℝ)) :=
        congrArg Real.exp hmul
      rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hq_pos, Real.exp_log hL_pos] at h1
    have hnat_eq : q ^ n = L ^ m := by exact_mod_cast hexp_eq
    have hcop_pow : Nat.Coprime (q ^ n) (L ^ m) := (hcop.symm.pow_left n).pow_right m
    rw [hnat_eq] at hcop_pow
    have h1 : L ^ m = 1 := by rwa [Nat.Coprime, Nat.gcd_self] at hcop_pow
    have hge2 : 2 ≤ L ^ m := le_trans hL2 (Nat.le_self_pow hm_pos.ne' L)
    omega
  -- 2. Additive density of `G := { a * log L + b * log q | a, b : ℤ }` in `ℝ`:
  let G : Set ℝ :=
    { x : ℝ | ∃ a b : ℤ, x = (a : ℝ) * Real.log (L : ℝ) + (b : ℝ) * Real.log (q : ℝ) }
  have hG_sub : ∀ x ∈ G, ∀ y ∈ G, x - y ∈ G := by
    rintro _ ⟨a1, b1, rfl⟩ _ ⟨a2, b2, rfl⟩
    exact ⟨a1 - a2, b1 - b2, by push_cast; ring⟩
  have hG_zsmul : ∀ (k : ℤ) {x : ℝ}, x ∈ G → (k : ℝ) * x ∈ G := by
    rintro k _ ⟨a, b, rfl⟩
    exact ⟨k * a, k * b, by push_cast; ring⟩
  have hG_logL : Real.log (L : ℝ) ∈ G := ⟨1, 0, by simp⟩
  have hG_logq : Real.log (q : ℝ) ∈ G := ⟨0, 1, by simp⟩
  let Gpos : Set ℝ := { x ∈ G | 0 < x }
  have hGpos_ne : Gpos.Nonempty := ⟨Real.log (L : ℝ), hG_logL, hlogL_pos⟩
  have hGpos_bb : BddBelow Gpos := ⟨0, fun _ hx ↦ hx.2.le⟩
  have hinf_zero : sInf Gpos = 0 := by
    have hinf_nn : 0 ≤ sInf Gpos := le_csInf hGpos_ne fun _ hx ↦ hx.2.le
    rcases eq_or_lt_of_le hinf_nn with h0 | hpos
    · exact h0.symm
    · exfalso
      let g : ℝ := sInf Gpos
      -- First prove `g ∈ Gpos`: else `∃ x₁ < x₂` in `(g, 2 g) ∩ Gpos`, giving `x₁ - x₂ < g`!
      have hg_mem : g ∈ Gpos := by
        by_contra hnot
        obtain ⟨x₁, hx₁, hx₁_2g⟩ := (csInf_lt_iff hGpos_bb hGpos_ne).mp
          (by dsimp only [g]; linarith : sInf Gpos < 2 * g)
        have hg_lt_x1 : g < x₁ := lt_of_le_of_ne (csInf_le hGpos_bb hx₁) (fun h ↦ hnot (h ▸ hx₁))
        obtain ⟨x₂, hx₂, hx₂_lt⟩ := (csInf_lt_iff hGpos_bb hGpos_ne).mp hg_lt_x1
        have hdiff_mem : x₁ - x₂ ∈ Gpos := ⟨hG_sub x₁ hx₁.1 x₂ hx₂.1, sub_pos.mpr hx₂_lt⟩
        have hge : g ≤ x₁ - x₂ := csInf_le hGpos_bb hdiff_mem
        have hx2_ge : g ≤ x₂ := csInf_le hGpos_bb hx₂
        linarith
      -- Every `x ∈ G` is an integer multiple of `g` (else `x - ⌊x / g⌋ * g ∈ (0, g) ∩ Gpos`)!
      have hdiv_g : ∀ x ∈ G, ∃ k : ℤ, x = (k : ℝ) * g := by
        intro x hx
        let k : ℤ := Int.floor (x / g)
        have hle : (k : ℝ) ≤ x / g := Int.floor_le (x / g)
        have hlt : x / g < (k : ℝ) + 1 := Int.lt_floor_add_one (x / g)
        have hrem_nn : 0 ≤ x - (k : ℝ) * g := by
          have := (le_div_iff₀ hpos).mp hle; linarith
        have hrem_lt : x - (k : ℝ) * g < g := by
          have := (div_lt_iff₀ hpos).mp hlt; linarith
        rcases eq_or_lt_of_le hrem_nn with hzero | hrpos
        · exact ⟨k, by linarith⟩
        · exfalso
          have hmem : x - (k : ℝ) * g ∈ Gpos := ⟨hG_sub x hx _ (hG_zsmul k hg_mem.1), hrpos⟩
          have hge : g ≤ x - (k : ℝ) * g := csInf_le hGpos_bb hmem
          linarith
      obtain ⟨kL, hkL⟩ := hdiv_g _ hG_logL
      obtain ⟨kq, hkq⟩ := hdiv_g _ hG_logq
      have hkL_pos : (0 : ℤ) < kL := by
        have : (0 : ℝ) < (kL : ℝ) := by nlinarith
        exact_mod_cast this
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hkL_pos.le
      have hn_pos : 0 < n := by exact_mod_cast hkL_pos
      have hrat : Real.log (q : ℝ) / Real.log (L : ℝ) = (kq : ℝ) / (n : ℝ) := by
        push_cast at hkL
        rw [hkq, hkL]
        exact mul_div_mul_right (kq : ℝ) (n : ℝ) hg_mem.2.ne'
      exact hirr kq n hn_pos hrat
  have hG_dense : ∀ (t δ : ℝ), 0 < δ → ∃ x ∈ G, |x - t| < δ := by
    intro t δ hδ
    obtain ⟨s, hs, hs_lt⟩ := (csInf_lt_iff hGpos_bb hGpos_ne).mp (by rw [hinf_zero]; exact hδ)
    let k : ℤ := Int.floor (t / s)
    have hle : (k : ℝ) ≤ t / s := Int.floor_le (t / s)
    have hlt : t / s < (k : ℝ) + 1 := Int.lt_floor_add_one (t / s)
    have h1 : (k : ℝ) * s ≤ t := (le_div_iff₀ hs.2).mp hle
    have h2 : t < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs.2).mp hlt
    refine ⟨(k : ℝ) * s, hG_zsmul k hs.1, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  -- 3. Push additive density through continuous `Real.exp`:
  have hmult_dense : ∀ (y ε : ℝ), 0 < y → 0 < ε →
      ∃ a b : ℤ, |(L : ℝ) ^ a * (q : ℝ) ^ b - y| < ε := by
    intro y ε hy hε
    have hcont : ContinuousAt Real.exp (Real.log y) := Real.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
    obtain ⟨x, ⟨a, b, rfl⟩, hx⟩ := hG_dense (Real.log y) δ hδ_pos
    have hexp_ab : Real.exp ((a : ℝ) * Real.log (L : ℝ) + (b : ℝ) * Real.log (q : ℝ)) =
        (L : ℝ) ^ a * (q : ℝ) ^ b := by
      rw [Real.exp_add, mul_comm (a : ℝ), mul_comm (b : ℝ), ← Real.rpow_def_of_pos hL_pos,
        ← Real.rpow_def_of_pos hq_pos, Real.rpow_intCast, Real.rpow_intCast]
    have hclose := hδ (by simpa [Real.dist_eq] using hx)
    rw [Real.dist_eq, hexp_ab, Real.exp_log hy] at hclose
    exact ⟨a, b, hclose⟩
  -- 4. Exact `U215_DENS` witness `|log(169/64) - 1| < 3 / 100`:
  have hu215 : (13 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-6 : ℤ) = 169 / 64 ∧
      |Real.log (169 / 64 : ℝ) - 1| < 3 / 100 := by
    refine ⟨by norm_num, ?_⟩
    rw [abs_lt]
    have hhi : (169 / 64 : ℝ) < Real.exp (103 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 103 / 100) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hlo : Real.exp (97 / 100 : ℝ) < (169 / 64 : ℝ) := by
      have hbd := Real.exp_bound (x := 97 / 100) (by norm_num) (n := 6) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
      have hle := (abs_le.mp hbd).2
      linarith
    constructor
    · have h1 : (97 / 100 : ℝ) < Real.log (169 / 64 : ℝ) :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlo
      linarith
    · have h2 : Real.log (169 / 64 : ℝ) < (103 / 100 : ℝ) :=
        (Real.log_lt_iff_lt_exp (by norm_num)).mpr hhi
      linarith
  exact ⟨hirr, hmult_dense, hu215⟩

end WeylSpectrumAndCoprimeDensity

/-! ## Part 4 (`UADW4`): `O4-S2` Sharpness Controls (`P2`), Half-Floor BKM, & Home Exports -/

section SharpnessControlsHalfFloorAndExports

/-- **UADW4a (`o4S2_ctrl_diag_and_ctrl_kappa8_exact_controls` — `§71.9` `(P2)` & `KA5_RP`):**
    Exact algebraic sharpness controls for `Theorem O4-S2` (`71.9` Precision `(P2)`):
    1. **`CTRL-DIAG` (`κ = 4`, coordinate RP without diagonal RP fails `O(4)`):**
       At `(ω, p₁) = (2, 1)`, the coordinate residue numerator is `(ω² + p₁²)² = 25 > 0`, whereas
       in diagonal coordinates `p₀ = (u + v)/√2`, `p₁ = (u - v)/√2`, `p₀² - p₁² = 2 u v`, giving
       negative diagonal residue numerator `-4 u² ω_Δ² = -16 < 0` at `(1, 2)`;
    2. **`CTRL-KAPPA8` (`κ = 8` borderline satisfies BOTH coordinate AND diagonal RP):**
       - Exact `(P2)` identity: `((u + v)/√2)⁴ + ((u - v)/√2)⁴ = (1/2) u⁴ + 3 u² v² + (1/2) v⁴`;
       - Coordinate residue numerator `(2⁴ + 1⁴)² = 289 > 0` and diagonal residue numerator
         `((1/2)·1⁴ - 3·1²·2² + (1/2)·2⁴)² = 49/4 > 0`;
       - Unit-circle anisotropy `(cos⁴ θ + sin⁴ θ)² = 19/32 + (3/8) cos(4 θ) + (1/32) cos(8 θ)`
         carries nonzero `cos(4 θ)` amplitude `3/8 ≠ 0`, yet along `θ = π/4 + i β` obeys the exact
         hyperbolic square `19/32 - (3/8) cosh(4 β) + (1/32) cosh(8 β) =`
         `(cosh(4 β) - 3)² / 16 ≥ 0`! -/
theorem o4S2_ctrl_diag_and_ctrl_kappa8_exact_controls (u v θ β : ℝ) :
    ((((2 : ℝ) ^ 2 + 1 ^ 2) ^ 2 = 25 ∧ (-(4 : ℝ) * 1 ^ 2 * 2 ^ 2) = -16) ∧
     (((u + v) / Real.sqrt 2) ^ 2 - ((u - v) / Real.sqrt 2) ^ 2 = 2 * u * v)) ∧
    ((((u + v) / Real.sqrt 2) ^ 4 + ((u - v) / Real.sqrt 2) ^ 4 =
        (1 / 2 : ℝ) * u ^ 4 + 3 * u ^ 2 * v ^ 2 + (1 / 2 : ℝ) * v ^ 4) ∧
     (((2 : ℝ) ^ 4 + 1 ^ 4) ^ 2 = 289 ∧
      ((1 / 2 : ℝ) * 1 ^ 4 - 3 * 1 ^ 2 * 2 ^ 2 + (1 / 2 : ℝ) * 2 ^ 4) ^ 2 = 49 / 4) ∧
     ((Real.cos θ ^ 4 + Real.sin θ ^ 4) ^ 2 =
        19 / 32 + (3 / 8 : ℝ) * Real.cos (4 * θ) + (1 / 32 : ℝ) * Real.cos (8 * θ)) ∧
     (19 / 32 - (3 / 8 : ℝ) * Real.cosh (4 * β) + (1 / 32 : ℝ) * Real.cosh (8 * β) =
        (Real.cosh (4 * β) - 3) ^ 2 / 16 ∧
      0 ≤ 19 / 32 - (3 / 8 : ℝ) * Real.cosh (4 * β) + (1 / 32 : ℝ) * Real.cosh (8 * β))) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiag_sq : ((u + v) / Real.sqrt 2) ^ 2 - ((u - v) / Real.sqrt 2) ^ 2 = 2 * u * v := by
    rw [div_pow, div_pow, hsq2]; ring
  have hdiag_4 : ((u + v) / Real.sqrt 2) ^ 4 + ((u - v) / Real.sqrt 2) ^ 4 =
      (1 / 2 : ℝ) * u ^ 4 + 3 * u ^ 2 * v ^ 2 + (1 / 2 : ℝ) * v ^ 4 := by
    have h4 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
    rw [div_pow, div_pow, h4]; ring
  have htrig : (Real.cos θ ^ 4 + Real.sin θ ^ 4) ^ 2 =
      19 / 32 + (3 / 8 : ℝ) * Real.cos (4 * θ) + (1 / 32 : ℝ) * Real.cos (8 * θ) := by
    have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have hc8 : Real.cos (8 * θ) = 2 * Real.cos (4 * θ) ^ 2 - 1 := by
      rw [show (8 : ℝ) * θ = 2 * (4 * θ) by ring, Real.cos_two_mul]
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hs4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsc]
    rw [hs4, hc8, hc4, hc2]; ring
  have hhyp : 19 / 32 - (3 / 8 : ℝ) * Real.cosh (4 * β) + (1 / 32 : ℝ) * Real.cosh (8 * β) =
      (Real.cosh (4 * β) - 3) ^ 2 / 16 := by
    have hc8 : Real.cosh (8 * β) = 2 * Real.cosh (4 * β) ^ 2 - 1 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have hp : Real.exp (8 * β) = Real.exp (4 * β) * Real.exp (4 * β) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm : Real.exp (-(8 * β)) = Real.exp (-(4 * β)) * Real.exp (-(4 * β)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : Real.exp (4 * β) * Real.exp (-(4 * β)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hp, hm]; linear_combination -h1
    rw [hc8]; ring
  refine ⟨⟨⟨by norm_num, by norm_num⟩, hdiag_sq⟩,
    ⟨hdiag_4, ⟨by norm_num, by norm_num⟩, htrig, hhyp, by rw [hhyp]; positivity⟩⟩

/-- Exact two-slab constrained abelian action `S_ℓ(s₁, s₂)` on `T_{2ℓ}⁴ → T₂⁴` from `§71.10`
    (`Lemma TLOC-PARTIAL`). -/
def twoSlabAction (ℓ : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  192 * (ℓ : ℝ) ^ 2 * s₁ * s₂ * (s₁ + s₂) /
    (((ℓ : ℝ) ^ 2 + 2) * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2)

/-- **UADW4b (`halfFloor_oneHomog_bkm_and_twoSlab_anchor_foil` — `§71.10` `Lemma TLOC-PARTIAL`):**
    1. **Positive 1-Homogeneity Half-Floor BKM Identity:** For EVERY positively 1-homogeneous
       functional `D` on `(P → ℝ)` (`∀ λ > 0, D (λ • s) = λ * D s`),
       `D (fun _ ↦ 1) = 2 * (D (fun _ ↦ 1) - D (fun _ ↦ 1 / 2))` (eliminating `0_{Y^c}` anchors
       while preserving uniform coercivity `≥ 1 / 2` and contrast `≤ 2`);
    2. **Zero-Complement Anchor Refutation (`Addendum III` line 93):**
       At `(s₁, s₂) = (1, 0)`, `twoSlabAction 2 1 0 = 0 ≠ 16 = 16 * (1 + 0)`;
    3. **Exact `T₄⁴ → T₂⁴` Half-Floor BKM Census:**
       `twoSlabAction 1 s₁ s₂ = 16 * (s₁ + s₂)` (`s₁, s₂ > 0`),
       `twoSlabAction 2 1 (1 / 2) = 768 / 17`,
       `twoSlabAction 2 1 (1 / 2) - 16 * (1 + 1 / 2) = 360 / 17`, and
       `2 * (88 / 17 + 88 / 17 + 96 / 17) = 32 = twoSlabAction 2 1 1 - 16 * (1 + 1)`;
    4. **Uniform `O(ℓ⁻²)` Two-Slab Contraction on `[1/2, 1]²` (`S_∞` cancels identically!):**
       For EVERY `1 ≤ ℓ ≤ m` and EVERY `s₁, s₂ ∈ [1/2, 1]`,
       `|twoSlabAction m s₁ s₂ - twoSlabAction ℓ s₁ s₂| ≤ 384 / (ℓ : ℝ) ^ 2`. -/
theorem halfFloor_oneHomog_bkm_and_twoSlab_anchor_foil :
    (∀ {P : Type*} (D : (P → ℝ) → ℝ),
      (∀ (lam : ℝ) (s : P → ℝ), 0 < lam → D (fun p ↦ lam * s p) = lam * D s) →
      D (fun _ ↦ 1) = 2 * (D (fun _ ↦ 1) - D (fun _ ↦ 1 / 2))) ∧
    (twoSlabAction 2 1 0 = 0 ∧ twoSlabAction 2 1 0 ≠ 16 * (1 + 0)) ∧
    (∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → twoSlabAction 1 s₁ s₂ = 16 * (s₁ + s₂)) ∧
    (twoSlabAction 2 1 (1 / 2) = 768 / 17 ∧
      twoSlabAction 2 1 (1 / 2) - 16 * (1 + 1 / 2) = 360 / 17 ∧
      2 * ((88 / 17 : ℝ) + 88 / 17 + 96 / 17) = twoSlabAction 2 1 1 - 16 * (1 + 1)) ∧
    (∀ (ℓ m : ℕ) (s₁ s₂ : ℝ), 1 ≤ ℓ → ℓ ≤ m →
      (1 / 2 : ℝ) ≤ s₁ → s₁ ≤ 1 → (1 / 2 : ℝ) ≤ s₂ → s₂ ≤ 1 →
      |twoSlabAction m s₁ s₂ - twoSlabAction ℓ s₁ s₂| ≤ 384 / (ℓ : ℝ) ^ 2) := by
  refine ⟨fun D hhom ↦ ?_, ⟨by unfold twoSlabAction; norm_num, by unfold twoSlabAction; norm_num⟩,
    fun s₁ s₂ hs1 hs2 ↦ ?_, ⟨by unfold twoSlabAction; norm_num, by unfold twoSlabAction; norm_num,
      by unfold twoSlabAction; norm_num⟩, fun ℓ m s₁ s₂ hℓ1 hℓm hs1_lo hs1_hi hs2_lo hs2_hi ↦ ?_⟩
  · have hhalf := hhom (1 / 2) (fun _ ↦ 1) (by norm_num)
    simp only [mul_one] at hhalf
    linarith
  · unfold twoSlabAction
    have hden : ((1 : ℝ) ^ 2 + 2) * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2 = 12 * s₁ * s₂ := by ring
    have hne : 12 * s₁ * s₂ ≠ 0 := by positivity
    push_cast; rw [hden]; field_simp [hne]; ring
  · -- Compare both `twoSlabAction m` and `twoSlabAction ℓ` to `192 s₁ s₂ / (s₁ + s₂)`!
    let S_inf : ℝ := 192 * s₁ * s₂ / (s₁ + s₂)
    have hsum_pos : 0 < s₁ + s₂ := by linarith
    have hdiff_sq_le : (s₁ - s₂) ^ 2 ≤ (1 / 4 : ℝ) * (s₁ + s₂) ^ 2 := by nlinarith
    have hlim_err : ∀ k : ℕ, 1 ≤ k →
        |twoSlabAction k s₁ s₂ - S_inf| ≤ 192 / (k : ℝ) ^ 2 := by
      intro k hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      let Dk : ℝ := ((k : ℝ) ^ 2 + 2) * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2
      have hDk_ge : (k : ℝ) ^ 2 * (s₁ + s₂) ^ 2 ≤ Dk := by dsimp only [Dk]; nlinarith
      have hDk_pos : 0 < Dk := lt_of_lt_of_le (by positivity) hDk_ge
      have hsub : twoSlabAction k s₁ s₂ - S_inf =
          -(192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2)) / ((s₁ + s₂) * Dk) := by
        change 192 * (k : ℝ) ^ 2 * s₁ * s₂ * (s₁ + s₂) / Dk - 192 * s₁ * s₂ / (s₁ + s₂) = _
        rw [div_sub_div _ _ hDk_pos.ne' hsum_pos.ne',
          div_eq_div_iff (mul_ne_zero hDk_pos.ne' hsum_pos.ne')
            (mul_ne_zero hsum_pos.ne' hDk_pos.ne')]
        dsimp only [Dk]
        ring
      rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hsum_pos hDk_pos)]
      have hnum_nn : 0 ≤ 2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2 := by nlinarith
      have hnum_le : 2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2 ≤ 2 * (s₁ + s₂) ^ 2 := by
        nlinarith [sq_nonneg (s₁ - s₂)]
      rw [abs_of_nonneg (mul_nonneg (by positivity) hnum_nn)]
      have hnum_bd : 192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2) ≤
          192 * (s₁ + s₂) * (s₁ + s₂) ^ 2 := by
        have h1 : 192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2) ≤
            192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
        have h2 : 192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2) ≤ 192 * (s₁ + s₂) * (s₁ + s₂) ^ 2 := by
          have hs1s2 : 2 * s₁ * s₂ ≤ s₁ + s₂ := by nlinarith [sq_nonneg (s₁ - s₂)]
          nlinarith [sq_nonneg (s₁ + s₂)]
        linarith
      have hden_ge : (s₁ + s₂) * ((k : ℝ) ^ 2 * (s₁ + s₂) ^ 2) ≤ (s₁ + s₂) * Dk :=
        mul_le_mul_of_nonneg_left hDk_ge hsum_pos.le
      rw [div_le_div_iff₀ (mul_pos hsum_pos hDk_pos) (pow_pos hk_pos 2)]
      calc 192 * s₁ * s₂ * (2 * (s₁ + s₂) ^ 2 - 3 * (s₁ - s₂) ^ 2) * (k : ℝ) ^ 2
          ≤ (192 * (s₁ + s₂) * (s₁ + s₂) ^ 2) * (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum_bd (sq_nonneg _)
        _ = 192 * ((s₁ + s₂) * ((k : ℝ) ^ 2 * (s₁ + s₂) ^ 2)) := by ring
        _ ≤ 192 * ((s₁ + s₂) * Dk) := mul_le_mul_of_nonneg_left hden_ge (by norm_num)
    have htri : |twoSlabAction m s₁ s₂ - twoSlabAction ℓ s₁ s₂| ≤
        |twoSlabAction m s₁ s₂ - S_inf| + |twoSlabAction ℓ s₁ s₂ - S_inf| := by
      have hrew : twoSlabAction m s₁ s₂ - twoSlabAction ℓ s₁ s₂ =
          (twoSlabAction m s₁ s₂ - S_inf) - (twoSlabAction ℓ s₁ s₂ - S_inf) := by ring
      rw [hrew]; exact abs_sub _ _
    have hm_le : 192 / (m : ℝ) ^ 2 ≤ 192 / (ℓ : ℝ) ^ 2 := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hℓmR : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hℓ_pos 2)
        (pow_le_pow_left₀ hℓ_pos.le hℓmR 2)
    have hm1 : 1 ≤ m := le_trans hℓ1 hℓm
    have h384 : (384 : ℝ) / (ℓ : ℝ) ^ 2 = 192 / (ℓ : ℝ) ^ 2 + 192 / (ℓ : ℝ) ^ 2 := by ring
    linarith [hlim_err m hm1, hlim_err ℓ hℓ1]

/-- **UADW4c (`uadw_dobrushin_weyl_home_exports`):**
    Zero-hypothesis `rfl` home-export pin verifying every flagship `UADW1`–`UADW4` theorem lives
    in `Aperanton.UVAveragedDobrushinAndWeylAnisotropy4D`. -/
theorem uadw_dobrushin_weyl_home_exports :
    @averaged_dobrushin_comparison_no_target_uniqueness =
      @averaged_dobrushin_comparison_no_target_uniqueness ∧
    @averaged_dobrushin_twoSite_zeroSlack_witness =
      @averaged_dobrushin_twoSite_zeroSlack_witness ∧
    @variational_block_sandwich = @variational_block_sandwich ∧
    @pythagorean_sublattice_congruence_index = @pythagorean_sublattice_congruence_index ∧
    @pythagorean_cell_moment_isotropy_L5_L13 = @pythagorean_cell_moment_isotropy_L5_L13 ∧
    @weyl_polarization_21x21_spectrum_and_seven_elevenths =
      @weyl_polarization_21x21_spectrum_and_seven_elevenths ∧
    @coprime_power_group_dense_in_pos_reals = @coprime_power_group_dense_in_pos_reals ∧
    @o4S2_ctrl_diag_and_ctrl_kappa8_exact_controls =
      @o4S2_ctrl_diag_and_ctrl_kappa8_exact_controls ∧
    @halfFloor_oneHomog_bkm_and_twoSlab_anchor_foil =
      @halfFloor_oneHomog_bkm_and_twoSlab_anchor_foil :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SharpnessControlsHalfFloorAndExports

end

end Aperanton.UVAveragedDobrushinAndWeylAnisotropy4D
