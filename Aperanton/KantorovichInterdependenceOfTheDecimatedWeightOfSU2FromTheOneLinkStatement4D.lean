/-
  Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
  The Kantorovich interdependence of the decimated weight of SU(2), from the statement
  `TiltKR` on tilted one-link laws. On a box with every side even and at least three, at
  `t ≥ 0`, under `TiltKR k (6 t)` and `12 k t < 1`, the decimated weight satisfies `KrInterdep`
  for the chordal distance with a matrix `rowC k t` of row sums at most
  `150 (2 k t)² / (1 - 6 (2 k t)²)`.
-/
import Aperanton.CrossoverColdWindowKantorovichEngine4D
import Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
import Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

set_option linter.style.header false

/-!
# The Kantorovich row of the decimated weight of SU(2), from the one-link statement

## What it binds
Root 497's `decimatedWeight`, `KeptLink`, `CoverLink`, `triPlaq`, `medPlaq`; root 464's
`commonPlaq`; root 1293's `KrInterdep` and `su2ChordDist`; `TiltKR` and `canonical_star_kr` of
`Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D`; `factor_pair` of
`Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D`.

## The statement it supplies
`su2_decimated_krInterdep` with `rowC_nonneg` and `rowC_row_le` is the family of matrices
that root 1407's `su2ColdWindowUpTo_of_krInterdep` asks, with the row sum
`150 (2 k t)² / (1 - 6 (2 k t)²)`: `Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D`
passes it there.

## What it proves
* `rowC`: the matrix `(2 k t)² / (1 - 6 (2 k t)²) · (5 Σ_a triPlaq a x y + Σ_a medPlaq a x y)`
  between two distinct kept links, the sums over the cover links `a`, and `0` on the diagonal.
* `leaf_data`: for a link `a` and two other links `x`, `y`, the one-link integral of the star
  of `a` as a function of the value of `x`, before and after a move of `y`, in the canonical
  form with the coupling `τ = t · commonPlaq a x` and two matrices with `τ + √qn ≤ 6 t`.
* `su2_decimated_krInterdep`: on a box with every side even and at least three, for `t ≥ 0`,
  `k ≥ 0`, under `TiltKR k (6 t)` and `12 k t < 1`: the decimated weight of SU(2) at `t`
  satisfies `KrInterdep` for the chordal distance with the matrix `rowC k t`.
* `rowC_nonneg`, `rowC_row_le`: for `6 (2 k t)² < 1` the matrix is nonnegative, and on a box
  with every side even and at least two its row sums are at most
  `150 (2 k t)² / (1 - 6 (2 k t)²)`.

## From which hypotheses
`TiltKR k (6 t)` is a hypothesis of `su2_decimated_krInterdep`. The bounds of `rowC` take
`6 (2 k t)² < 1` and the sides named.

## The domain of the theorems
The decimated weight of SU(2) with its fundamental character on the periodic four-dimensional
lattice with every side even.
-/

set_option autoImplicit false

namespace Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The matrix of the Kantorovich row.** -/
noncomputable def rowC (k t : ℝ) (x y : KeptLink N) : ℝ :=
  if x = y then 0 else
    (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) *
      (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
        ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ))

/-- **The star of one link, before and after a move of a third link, in the canonical form.** -/
theorem leaf_data (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {a x y : Link4D N} (hax : a ≠ x) (hay : a ≠ y)
    (hxy : x ≠ y) (Ω : Link4D N → SU2Group) (h₁ : SU2Group) {t k : ℝ} (ht : 0 ≤ t)
    (hk : 0 ≤ k) :
    ∃ (τ : ℝ) (Nm Nm' : Matrix (Fin 2) (Fin 2) ℂ) (c c' : ℝ),
      τ = t * (commonPlaq a x : ℝ) ∧ τ ^ 2 = t * τ ∧ QShape Nm ∧ QShape Nm' ∧
      τ + Real.sqrt (qn Nm) ≤ 6 * t ∧ τ + Real.sqrt (qn Nm') ≤ 6 * t ∧ 0 < c ∧ 0 < c' ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ (Function.update Ω x g) a h) ∂(probHaar SU2Group) =
          c * ∫ h, Real.exp (pr ((τ : ℂ) • su2FundRep.ρ g + Nm) h) ∂(probHaar SU2Group)) ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ
            (Function.update (Function.update Ω y h₁) x g) a h) ∂(probHaar SU2Group) =
          c' * ∫ h, Real.exp (pr ((τ : ℂ) • su2FundRep.ρ g + Nm') h) ∂(probHaar SU2Group)) ∧
      2 * k * Real.sqrt (qn (Nm' - Nm)) * (2 * k * τ) ≤
        (2 * k * t) ^ 2 *
          (su2ChordDist (Ω y) h₁ * (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hδ0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 (Ω y) h₁
  by_cases hcp : ∃ p₀ : Plaquette4D N, a ∈ plaqBoundary p₀ ∧ x ∈ plaqBoundary p₀
  · obtain ⟨p₀, hap, hxp⟩ := hcp
    have hcomm : commonPlaq a x = 1 := by
      unfold commonPlaq
      rw [Finset.card_eq_one]
      refine ⟨p₀, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hp ↦ plaq_unique_of_two_links h3 hax hp.1 hp.2 hap hxp,
        fun hp ↦ hp ▸ ⟨hap, hxp⟩⟩
    obtain ⟨Nm, Nm', hQ, hQ', hn, hn', hf, hf', hdiff⟩ :=
      factor_pair h3 hax hay hxy hap hxp Ω h₁ ht
    refine ⟨t, Nm, Nm', 1, 1, ?_, by ring, hQ, hQ', by linarith, by linarith, one_pos, one_pos,
      fun g ↦ by rw [one_mul]; exact hf g, fun g ↦ by rw [one_mul]; exact hf' g, ?_⟩
    · rw [hcomm, Nat.cast_one, mul_one]
    · have h4 : 0 ≤ 2 * k * (2 * k * t) := by positivity
      calc 2 * k * Real.sqrt (qn (Nm' - Nm)) * (2 * k * t)
          = 2 * k * (2 * k * t) * Real.sqrt (qn (Nm' - Nm)) := by ring
        _ ≤ 2 * k * (2 * k * t) * (t * (su2ChordDist (Ω y) h₁ *
              (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdiff h4
        _ = (2 * k * t) ^ 2 * (su2ChordDist (Ω y) h₁ *
              (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) := by ring
  · have hcomm : commonPlaq a x = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun p _ hp ↦ hcp ⟨p, hp⟩
    have hno : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∉ plaqBoundary p :=
      fun p hp hx ↦ hcp ⟨p, hp, hx⟩
    have hone : ∀ g : SU2Group,
        ∫ h : SU2Group, Real.exp (pr (((0 : ℝ) : ℂ) • su2FundRep.ρ g + 0) h)
          ∂(probHaar SU2Group) = 1 := fun g ↦ by
      simp [pr_zero]
    have hrhs : (0 : ℝ) ≤ (2 * k * t) ^ 2 *
        (su2ChordDist (Ω y) h₁ * (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hδ0 (by positivity))
    refine ⟨0, 0, 0, ∫ h, Real.exp (t * stapleEnergy χ Ω a h) ∂(probHaar SU2Group),
      ∫ h, Real.exp (t * stapleEnergy χ (Function.update Ω y h₁) a h) ∂(probHaar SU2Group),
      ?_, by ring, qShape_zero, qShape_zero, ?_, ?_, factor_pos hN t Ω a,
      factor_pos hN t (Function.update Ω y h₁) a, fun g ↦ ?_, fun g ↦ ?_, ?_⟩
    · rw [hcomm, Nat.cast_zero, mul_zero]
    · rw [qn_zero, Real.sqrt_zero]
      linarith
    · rw [qn_zero, Real.sqrt_zero]
      linarith
    · rw [hone g, mul_one]
      simp_rw [stapleEnergy_update_of_no_common χ Ω hno g]
    · rw [hone g, mul_one]
      simp_rw [stapleEnergy_update_of_no_common χ (Function.update Ω y h₁) hno g]
    · rw [mul_zero, mul_zero]
      exact hrhs

/-- **THE KANTOROVICH ROW OF THE DECIMATED WEIGHT, FROM (K).** -/
theorem su2_decimated_krInterdep (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hK : TiltKR k (6 * t)) (h12 : 12 * k * t < 1) :
    KrInterdep (probHaar SU2Group) su2ChordDist
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) (rowC k t) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hWt := decimated_weight (N := N) continuous_chi su2_abs_charPlaq_le t
  intro x y hxy ω h₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Link4D N → SU2Group, Ω = merge (fun _ ↦ 1) ω := ⟨_, rfl⟩
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hax : ∀ a : CoverLink N, a.1 ≠ x.1 := fun a h ↦ x.2 (h ▸ a.2)
  have hay : ∀ a : CoverLink N, a.1 ≠ y.1 := fun a h ↦ y.2 (h ▸ a.2)
  have hΩy : Ω y.1 = ω y := by
    rw [hΩ]
    exact merge_kept _ _ y.2
  have hdata := fun a : CoverLink N ↦ leaf_data h3 (hax a) (hay a) hxy' Ω h₁ ht hk
  choose τ Nm Nm' c c' hτ hτsq hNm hNm' hl hl' hc hc' hF hF' hbd using hdata
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 2 * k * t := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    positivity
  have hγ6 : 6 * γ < 1 := by
    rw [hγ]
    linarith
  have hden : 0 < 1 - 6 * γ ^ 2 := by nlinarith
  have hsum6 : ∑ a : CoverLink N, (commonPlaq a.1 x.1 : ℝ) = 6 := by
    have h := sum_commonPlaq_cover h2 hE x.1
    exact_mod_cast h
  have hτ0 : ∀ a, 0 ≤ τ a := fun a ↦ by
    rw [hτ a]
    exact mul_nonneg ht (Nat.cast_nonneg _)
  have hτsum : ∑ a, τ a = 6 * t := by
    simp_rw [hτ]
    rw [← Finset.mul_sum, hsum6]
    ring
  have hγ1 : ∑ a, 2 * k * τ a < 1 := by
    rw [← Finset.mul_sum, hτsum]
    linarith
  have hsq : ∑ a, (2 * k * τ a) ^ 2 = 6 * γ ^ 2 := by
    have e : ∀ a, (2 * k * τ a) ^ 2 = (4 * k ^ 2 * t) * τ a := fun a ↦ by
      rw [mul_pow, hτsq a]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, hτsum, hγ]
    ring
  have hDec : ∀ g : SU2Group, decimatedWeight χ t (Function.update ω x g) =
      (∏ a, c a) * starP τ Nm g := fun g ↦ by
    rw [decimatedWeight_eq_prod h2 hE χ t (Function.update ω x g)]
    unfold starP
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have h := hF a g
    rw [hΩ, ← merge_update_kept] at h
    exact h
  have hDec' : ∀ g : SU2Group,
      decimatedWeight χ t (Function.update (Function.update ω y h₁) x g) =
        (∏ a, c' a) * starP τ Nm' g := fun g ↦ by
    rw [decimatedWeight_eq_prod h2 hE χ t (Function.update (Function.update ω y h₁) x g)]
    unfold starP
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have h := hF' a g
    rw [hΩ, ← merge_update_kept, ← merge_update_kept] at h
    exact h
  have hcpos : 0 < ∏ a, c a := Finset.prod_pos fun a _ ↦ hc a
  have hcpos' : 0 < ∏ a, c' a := Finset.prod_pos fun a _ ↦ hc' a
  have hcond : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x ω g =
        starP τ Nm g / ∫ g', starP τ Nm g' ∂(probHaar SU2Group) := fun g ↦ by
    unfold Measure.cond Measure.zsite
    rw [hDec g]
    simp_rw [hDec]
    rw [integral_const_mul, mul_div_mul_left _ _ hcpos.ne']
  have hcond' : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x (Function.update ω y h₁) g =
        starP τ Nm' g / ∫ g', starP τ Nm' g' ∂(probHaar SU2Group) := fun g ↦ by
    unfold Measure.cond Measure.zsite
    rw [hDec' g]
    simp_rw [hDec']
    rw [integral_const_mul, mul_div_mul_left _ _ hcpos'.ne']
  have hd0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 (ω y) h₁
  refine ⟨?_, fun ψ hψ hψl ↦ ?_⟩
  · unfold rowC
    rw [ite_eq_right hxy, ← hγ]
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hden.le) (by positivity)) hd0
  · have hψb : ∀ g : SU2Group, |ψ g| ≤ |ψ 1| + 2 := fun g ↦ by
      have h1 := hψl g 1
      have h2' := su2ChordDist_isBoundedPseudometric.2.2.2.2 g 1
      have h3' := abs_sub_abs_le_abs_sub (ψ g) (ψ 1)
      linarith
    have hint := (Measure.cond_integrable (μ := probHaar SU2Group) hWt x ω).mul_bdd
        hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hψb g)
    have hint' := (Measure.cond_integrable (μ := probHaar SU2Group) hWt x
      (Function.update ω y h₁)).mul_bdd
      hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hψb g)
    have hA : ∫ g, Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x ω g * ψ g
          ∂(probHaar SU2Group) =
        (∫ g, ψ g * starP τ Nm g ∂(probHaar SU2Group)) /
          ∫ g, starP τ Nm g ∂(probHaar SU2Group) := by
      rw [← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
        change Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x ω g * ψ g = _
        rw [hcond g]
        ring)
    have hA' : ∫ g, Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x (Function.update ω y h₁) g *
            ψ g ∂(probHaar SU2Group) =
        (∫ g, ψ g * starP τ Nm' g ∂(probHaar SU2Group)) /
          ∫ g, starP τ Nm' g ∂(probHaar SU2Group) := by
      rw [← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
        change Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x (Function.update ω y h₁) g *
            ψ g = _
        rw [hcond' g]
        ring)
    have hsplit : ∫ g, (Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x ω g -
        Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x (Function.update ω y h₁) g) *
          ψ g ∂(probHaar SU2Group) =
        (∫ g, Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x ω g * ψ g
          ∂(probHaar SU2Group)) -
        ∫ g, Measure.cond (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x (Function.update ω y h₁) g *
            ψ g ∂(probHaar SU2Group) := by
      rw [← integral_sub hint hint']
      exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by ring)
    rw [hsplit, hA, hA', abs_sub_comm]
    have key := canonical_star_kr hk hK hτ0 hτsum.le hγ1 hNm hNm' hl hl' hψ hψl
    refine le_trans key ?_
    rw [hsq]
    unfold rowC
    rw [ite_eq_right hxy, ← hγ]
    have hnum : ∑ a, 2 * k * Real.sqrt (qn (Nm' a - Nm a)) * (2 * k * τ a) ≤
        γ ^ 2 * (su2ChordDist (ω y) h₁ *
          (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
            ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ))) := by
      calc ∑ a, 2 * k * Real.sqrt (qn (Nm' a - Nm a)) * (2 * k * τ a)
          ≤ ∑ a : CoverLink N, γ ^ 2 * (su2ChordDist (ω y) h₁ *
              (5 * (triPlaq a.1 x.1 y.1 : ℝ) + (medPlaq a.1 x.1 y.1 : ℝ))) :=
            Finset.sum_le_sum fun a _ ↦ by
              have h := hbd a
              rw [hΩy, ← hγ] at h
              exact h
        _ = γ ^ 2 * (su2ChordDist (ω y) h₁ *
              (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
                ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ))) := by
            rw [Nat.cast_sum, Nat.cast_sum, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_add_distrib, ← Finset.mul_sum]
    calc (∑ a, 2 * k * Real.sqrt (qn (Nm' a - Nm a)) * (2 * k * τ a)) / (1 - 6 * γ ^ 2)
        ≤ (γ ^ 2 * (su2ChordDist (ω y) h₁ *
            (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
              ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)))) / (1 - 6 * γ ^ 2) :=
          div_le_div_of_nonneg_right hnum hden.le
      _ = γ ^ 2 / (1 - 6 * γ ^ 2) *
            (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
              ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)) *
            su2ChordDist (ω y) h₁ := by ring

/-- `rowC` is nonnegative where `6 (2 k t)² < 1`. -/
lemma rowC_nonneg {k t : ℝ} (h6 : 6 * (2 * k * t) ^ 2 < 1) (x y : KeptLink N) :
    0 ≤ rowC k t x y := by
  unfold rowC
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity)

/-- **THE ROW SUMS: at most `150 (2 k t)² / (1 - 6 (2 k t)²)`.** -/
theorem rowC_row_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k t : ℝ}
    (h6 : 6 * (2 * k * t) ^ 2 < 1) (x : KeptLink N) :
    ∑ y : KeptLink N, rowC k t x y ≤ 150 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) := by
  have hD := sum_triPlaq_le h2 hE x
  have hM := sum_medPlaq_le h2 hE x
  have hpos : 0 < 1 - 6 * (2 * k * t) ^ 2 := by linarith
  have hcoef : 0 ≤ (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) := div_nonneg (sq_nonneg _) hpos.le
  have hxx : rowC k t x x = 0 := by
    unfold rowC
    rw [ite_eq_left rfl]
  have hsplit : ∑ y : KeptLink N, rowC k t x y = ∑ y ∈ Finset.univ.erase x, rowC k t x y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hxx, add_zero]
  have hterm : ∀ y ∈ Finset.univ.erase x, rowC k t x y =
      (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) *
        (5 * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
          ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)) := fun y hy ↦ by
    unfold rowC
    rw [ite_eq_right (Finset.ne_of_mem_erase hy).symm]
  rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  have hD' : ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) ≤
      12 := by exact_mod_cast hD
  have hM' : ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) ≤
      90 := by exact_mod_cast hM
  have hle : (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) *
      (5 * ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
        ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)) ≤
      (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) * 150 :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  calc (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) *
        (5 * ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
          ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ))
      ≤ (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) * 150 := hle
    _ = 150 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2) := by ring


end Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
