/-
  Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
  The facts of SU(2) that the class average uses: the diagonal members `dg θ`, the conjugacy
  of every member to one of them, the reflection `g ↦ -g⁻¹`, the pairings `pr` on conjugates
  and reflections, and the chordal distance between diagonal members and between conjugates of
  one diagonal member.
-/
import Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
import Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D
import Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

set_option linter.style.header false

/-!
# Diagonal members, the reflection and chords of SU(2), for the class average

## What it binds
Root 482's `pr`, `tracelessRef`, `pwEquiv`; root 92's diagonal members `su2Diag` and
`su2_exists_conj_diag`; root 1407's `su2Refl` and `measurePreserving_su2Refl`; root 1293's
`su2ChordDist`; root 117's central member `su2NegOne`.

## The statement it supplies
The class average of
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D` is taken over
the conjugates `k · dg θ · k⁻¹`; this module holds their matrices, pairings and distances.

## What it proves
* `dg`, `rho_dg_explicit`, `tracelessRef_eq`, `exp_I_mul`, `rho_dg`: `dg θ` is the member
  `diag (e^{iθ}, e^{-iθ})`, and `ρ (dg θ) = cos θ · 1 + sin θ · ρ tracelessRef`.
* `rho_conj`, `rho_conj_dg`, `pr_of_rho`, `pr_conj_dg`:
  `ρ (k · dg θ · k⁻¹) = cos θ · 1 + sin θ · ρ (k · tracelessRef · k⁻¹)` and
  `pr M (k · dg θ · k⁻¹) = cos θ · pr M 1 + sin θ · pr M (k · tracelessRef · k⁻¹)`.
* `exists_conj_dg`, `chi_le_two`: every member `g` is conjugate to `dg (arccos (χ g / 2))`, and
  `|χ g / 2| ≤ 1`.
* `rho_add_conjTranspose`, `pr_inv'`: `ρ g + (ρ g)ᴴ = χ g · 1` and
  `pr M g⁻¹ = χ g · pr M 1 - pr M g`.
* `negOne_comm`, `pr_negOne_mul`, `reflNeg`, `refl_eq`, `refl_refl`, `chi_refl`, `chord_refl`,
  `refl_conj`, `pr_refl`: the reflection `reflNeg g = -g⁻¹` is an involution that commutes with
  conjugation, changes the sign of `χ / 2`, moves `g` by the chordal distance `2 |χ g / 2|`,
  and leaves `pr M` unchanged when `pr M 1 = 0`.
* `chord_conj`, `chord_le_two`, `chord_nonneg`, `chord_dg_le`, `chord_conj_dg_le`: the chordal
  distance is invariant under conjugation and at most `2`; `d (dg a, dg b) ≤ |a - b|`; two
  conjugates of `dg θ` with `sin θ ≥ 0` are at distance at most `2 sin θ`.
* `measurable_conj`, `measurable_conj₂`, `measurable_refl`, `map_refl`: conjugation and the
  reflection are measurable, and the reflection preserves Haar measure.

## The domain of the theorems
SU(2) with its fundamental representation `ρ`, its character `χ` and probability Haar
measure.
-/

set_option autoImplicit false

namespace Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D (sqrt_qn_smul_sub)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "negOne" => ClayYangMillsDefs.su2NegOne

/-- The diagonal member `diag(e^{iθ}, e^{-iθ})`. -/
noncomputable def dg (θ : ℝ) : SU2Group := pwEquiv (Aperanton.PeterWeylSU2.su2Diag θ)

lemma rho_dg_explicit (θ : ℝ) : su2FundRep.ρ (dg θ) =
    !![Complex.exp (Complex.I * θ), 0; -star (0 : ℂ), star (Complex.exp (Complex.I * θ))] := rfl

lemma tracelessRef_eq : tracelessRef = dg (Real.arccos 0) := rfl

lemma exp_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma rho_dg (θ : ℝ) : su2FundRep.ρ (dg θ) =
    ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((Real.sin θ : ℝ) : ℂ) • su2FundRep.ρ tracelessRef := by
  rw [tracelessRef_eq, rho_dg_explicit, rho_dg_explicit, Real.arccos_zero, exp_I_mul θ,
    exp_I_mul (Real.pi / 2), Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

lemma rho_conj (k g : SU2Group) : su2FundRep.ρ (k * g * k⁻¹) =
    su2FundRep.ρ k * su2FundRep.ρ g * (su2FundRep.ρ k)ᴴ := by
  rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, rho_inv]

lemma rho_conj_dg (k : SU2Group) (θ : ℝ) : su2FundRep.ρ (k * dg θ * k⁻¹) =
    ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((Real.sin θ : ℝ) : ℂ) • su2FundRep.ρ (k * tracelessRef * k⁻¹) := by
  have h1 : su2FundRep.ρ k * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (su2FundRep.ρ k)ᴴ = 1 := by
    have h := rho_conj k 1
    rw [su2FundRep.ρ_one] at h
    rw [← h, mul_one, mul_inv_cancel, su2FundRep.ρ_one]
  rw [rho_conj, rho_dg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, h1, ← rho_conj]

/-- A pairing of a member whose matrix is `a · 1 + b · ρ j`. -/
lemma pr_of_rho {M : Matrix (Fin 2) (Fin 2) ℂ} {g j : SU2Group} {a b : ℝ}
    (h : su2FundRep.ρ g = (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • su2FundRep.ρ j) :
    pr M g = a * pr M 1 + b * pr M j := by
  unfold pr
  rw [h, su2FundRep.ρ_one]
  simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]

lemma pr_conj_dg (M : Matrix (Fin 2) (Fin 2) ℂ) (k : SU2Group) (θ : ℝ) :
    pr M (k * dg θ * k⁻¹) = Real.cos θ * pr M 1 + Real.sin θ * pr M (k * tracelessRef * k⁻¹) :=
  pr_of_rho (rho_conj_dg k θ)

/-- Every member is conjugate to the diagonal member of its class angle. -/
lemma exists_conj_dg (g : SU2Group) :
    ∃ v : SU2Group, g = v * dg (Real.arccos (χ g / 2)) * v⁻¹ := by
  have h := Aperanton.PeterWeylSU2.su2_exists_conj_diag (pwEquiv.symm g)
  dsimp only at h
  obtain ⟨-, -, -, w, hw⟩ := h
  have hx : (Aperanton.PeterWeylSU2.su2Mat (pwEquiv.symm g) 0 0).re = χ g / 2 := by
    change (su2FundRep.ρ g 0 0).re = χ g / 2
    rw [chi_eq]
    ring
  rw [hx] at hw
  have h2 : pwEquiv (w⁻¹ * pwEquiv.symm g * w) = (pwEquiv w)⁻¹ * g * pwEquiv w := by
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [hw] at h2
  refine ⟨pwEquiv w, ?_⟩
  unfold dg
  rw [h2]
  group

lemma chi_le_two (g : SU2Group) : |χ g / 2| ≤ 1 := by
  have h := abs_su2AxisCoord_le_one 1 g
  simpa [su2AxisCoord] using h

/-- `ρ g + (ρ g)ᴴ = χ g · 1`. -/
lemma rho_add_conjTranspose (g : SU2Group) : su2FundRep.ρ g + (su2FundRep.ρ g)ᴴ =
    ((χ g : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h11, h01⟩ := qShape_rho g
  have hχ := chi_eq g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, h11, h01, hχ, Complex.ext_iff] <;> ring

lemma pr_inv' (M : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr M g⁻¹ = χ g * pr M 1 - pr M g := by
  have h2 : (su2FundRep.ρ g)ᴴ =
      ((χ g : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - su2FundRep.ρ g := by
    rw [← rho_add_conjTranspose g, add_sub_cancel_left]
  unfold pr
  rw [rho_inv, h2, su2FundRep.ρ_one]
  simp [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul]

lemma negOne_comm (g : SU2Group) : negOne * g = g * negOne :=
  (Subgroup.mem_center_iff.mp
    ((ClayYangMillsDefs.su2_mem_center_iff ClayYangMillsDefs.su2NegOne).mpr (Or.inr rfl)) g).symm

lemma pr_negOne_mul (M : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr M (negOne * g) = -pr M g := by
  have hρ : su2FundRep.ρ ClayYangMillsDefs.su2NegOne = -1 := ClayYangMillsDefs.su2NegOne_val
  unfold pr
  rw [su2FundRep.ρ_mul, hρ, neg_one_mul, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- The reflection `g ↦ -g⁻¹`. -/
noncomputable def reflNeg (g : SU2Group) : SU2Group := su2Refl 1 g

lemma refl_eq (g : SU2Group) : reflNeg g = negOne * g⁻¹ := by
  simp [reflNeg, su2Refl]

lemma refl_refl (g : SU2Group) : reflNeg (reflNeg g) = g := su2Refl_su2Refl 1 g

lemma chi_refl (g : SU2Group) : χ (reflNeg g) / 2 = -(χ g / 2) := by
  have h := su2AxisCoord_su2Refl 1 g
  simpa [su2AxisCoord, reflNeg] using h

lemma chord_refl (g : SU2Group) : su2ChordDist g (reflNeg g) = 2 * |χ g / 2| := by
  have h := su2ChordDist_su2Refl 1 g
  simpa [su2AxisCoord, reflNeg] using h

lemma refl_conj (k g : SU2Group) : k * reflNeg g * k⁻¹ = reflNeg (k * g * k⁻¹) := by
  rw [refl_eq, refl_eq, mul_inv_rev, mul_inv_rev, inv_inv]
  calc k * (negOne * g⁻¹) * k⁻¹ = (k * negOne) * g⁻¹ * k⁻¹ := by group
    _ = (negOne * k) * g⁻¹ * k⁻¹ := by rw [negOne_comm k]
    _ = negOne * (k * (g⁻¹ * k⁻¹)) := by group

/-- A pairing with a matrix of trace-part zero is unchanged by the reflection. -/
lemma pr_refl {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : pr M 1 = 0) (g : SU2Group) :
    pr M (reflNeg g) = pr M g := by
  rw [refl_eq, pr_negOne_mul, pr_inv', hM]
  ring

lemma chord_conj (k u v : SU2Group) :
    su2ChordDist (k * u * k⁻¹) (k * v * k⁻¹) = su2ChordDist u v := by
  rw [(su2ChordDist_biinvariant_and_inv k⁻¹ (k * u) (k * v)).2.1,
    (su2ChordDist_biinvariant_and_inv k u v).1]

lemma chord_le_two (u v : SU2Group) : su2ChordDist u v ≤ 2 :=
  su2ChordDist_isBoundedPseudometric.2.2.2.2 u v

lemma chord_nonneg (u v : SU2Group) : 0 ≤ su2ChordDist u v :=
  su2ChordDist_isBoundedPseudometric.2.2.2.1 u v

/-- The chord between two diagonal members is at most the difference of their angles. -/
lemma chord_dg_le (a b : ℝ) : su2ChordDist (dg a) (dg b) ≤ |a - b| := by
  have hq : qn (su2FundRep.ρ (dg a) - su2FundRep.ρ (dg b)) =
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
    rw [rho_dg_explicit, rho_dg_explicit, exp_I_mul a, exp_I_mul b]
    simp [qn, Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  have h1 : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := a - b)
    rw [Real.cos_sub] at h2
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  unfold su2ChordDist
  rw [hq]
  calc Real.sqrt ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2)
      ≤ Real.sqrt ((a - b) ^ 2) := Real.sqrt_le_sqrt h1
    _ = |a - b| := Real.sqrt_sq_eq_abs _

/-- Two conjugates of `dg θ` are at distance at most `2 sin θ`. -/
lemma chord_conj_dg_le {θ : ℝ} (hθ : 0 ≤ Real.sin θ) (k k' : SU2Group) :
    su2ChordDist (k * dg θ * k⁻¹) (k' * dg θ * k'⁻¹) ≤ 2 * Real.sin θ := by
  have h : su2ChordDist (k * dg θ * k⁻¹) (k' * dg θ * k'⁻¹) =
      Real.sin θ * su2ChordDist (k * tracelessRef * k⁻¹) (k' * tracelessRef * k'⁻¹) := by
    rw [← sqrt_qn_smul_sub hθ]
    unfold su2ChordDist
    rw [rho_conj_dg, rho_conj_dg, add_sub_add_left_eq_sub]
  rw [h]
  nlinarith [chord_le_two (k * tracelessRef * k⁻¹) (k' * tracelessRef * k'⁻¹)]

/-! ### Measurability -/

lemma measurable_conj (g : SU2Group) : Measurable fun k : SU2Group ↦ k * g * k⁻¹ :=
  ((continuous_id.mul continuous_const).mul continuous_inv).measurable

lemma measurable_conj₂ : Measurable fun p : SU2Group × SU2Group ↦ p.2 * p.1 * p.2⁻¹ :=
  (measurable_snd.mul measurable_fst).mul measurable_snd.inv

lemma measurable_refl : Measurable reflNeg := (measurePreserving_su2Refl 1).measurable

lemma map_refl : Measure.map reflNeg (probHaar SU2Group) = probHaar SU2Group :=
  (measurePreserving_su2Refl 1).map_eq

end Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
