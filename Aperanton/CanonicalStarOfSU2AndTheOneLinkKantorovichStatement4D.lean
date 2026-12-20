/-
  Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
  The canonical star of SU(2): a centre and leaves, each leaf joined to the centre by one
  trace and carrying the pairing with a matrix of its own. The statement `TiltKR k R` on two
  tilted one-link laws is defined here. Under it the means of a chordal Lipschitz function of
  the centre under two stars that differ in the matrices of their leaves differ by at most
  `(∑ a, 2 k √qn (N' a - N a) * (2 k τ a)) / (1 - ∑ a, (2 k τ a) ^ 2)`.
-/
import Aperanton.CrossoverColdWindowKantorovichEngine4D
import Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

set_option linter.style.header false

/-!
# The canonical star of SU(2) and the one-link Kantorovich statement

## What it binds
Root 1293's `KrBounded`, `KrInterdep`, `KrDiscrep`, `su2ChordDist`; root 482's pairing `pr` and
norm `qn` (`pr_add`, `pr_rho`, `qn_rho`, `qn_smul`, `sqrt_qn_add_le`); root 468's
`QShape`; `star_comparison` of `Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D`.

## The statement it supplies
`TiltKR k R` is the hypothesis of the modules that carry the star to the decimated weight
(`Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D`,
`Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D`), and
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D` proves it
at `k = 307/1000`, `R = 78/100`. `canonical_star_kr` is the comparison of the star of one
cover link before and after a move of a third link.

## What it proves
* `tiltDens`, `TiltKR`: `tiltDens B g = exp (pr B g) / ∫ exp (pr B ·)` is the density of the
  tilted one-link law of the tilt `B` against Haar measure. `TiltKR k R`: for all `B`, `B'` of
  the shape with `√qn B ≤ R` and `√qn B' ≤ R`, the laws of `B` and `B'` satisfy `KrBounded`
  for the chordal distance with the bound `2 k √qn (B' - B)`.
* `krBounded_self`, `sqrt_qn_smul_rho`, `sqrt_qn_smul_sub`: a density is at distance `0` from
  itself; for `τ ≥ 0`, `√qn (τ • ρ g) = τ` and
  `√qn (τ • ρ h - τ • ρ h') = τ * su2ChordDist h h'`.
* `integral_pi_option`: Fubini for a product measure over `Option ι`: the centre first.
* `starE`, `starW`, `starP`: on the sites `Option ι`, the energy
  `∑ a, (τ a * χ (σ none * σ (some a)) + pr (N a) (σ (some a)))`, its weight `exp`, and the
  product over the leaves of their one-link integrals as a function of the value of the centre.
* `starE_leaf`, `starE_centre`, `cond_starW_some`, `cond_starW_none`, `starW_weight`: the
  one-site law of the star at a leaf `a` is the tilted law of `τ a • ρ (σ none) + N a`, and at
  the centre that of `∑ a, τ a • ρ (σ (some a))`; the weight is bounded above and below.
* `centre_tilt_update`, `sqrt_qn_centre_le`, `sqrt_qn_leaf_le`: the tilt of the centre moves by
  `τ a • ρ h - τ a • ρ (σ (some a))` when the leaf `a` moves to `h`; its norm is at most
  `∑ a, τ a`; the norm of the tilt of a leaf is at most `τ a + √qn (N a)`.
* `star_krInterdep`: under `TiltKR k R`, with `τ ≥ 0`, `∑ a, τ a ≤ R`, matrices `N a` of the
  shape and `τ a + √qn (N a) ≤ R`: the weight of the star satisfies `KrInterdep` for the
  chordal distance with the matrix `starC fun a ↦ 2 * k * τ a`.
* `star_krDiscrep`: under the same hypotheses for `N` and `N'`, the stars of `N` and `N'`
  satisfy `KrDiscrep` with `0` at the centre and `2 k √qn (N' a - N a)` at the leaf `a`.
* `starW_cases`, `gibbs_star_eq`: the Gibbs mean of a function of the centre under the weight
  of the star is its mean under `starP`.
* `canonical_star_kr`: under `TiltKR k R` with `k ≥ 0`, `∑ a, τ a ≤ R`, `∑ a, 2 k τ a < 1`
  and the leaf bounds for `N` and `N'`: for `ψ` measurable with
  `|ψ x - ψ y| ≤ su2ChordDist x y`,
  `|∫ ψ starP τ N' / ∫ starP τ N' - ∫ ψ starP τ N / ∫ starP τ N|` is at most
  `(∑ a, 2 k √qn (N' a - N a) * (2 k τ a)) / (1 - ∑ a, (2 k τ a) ^ 2)`.

## From which hypotheses
`TiltKR k R` is a hypothesis of `star_krInterdep`, `star_krDiscrep` and `canonical_star_kr`.
The other statements take what each names.

## The domain of the theorems
SU(2) with its fundamental character `χ` and probability Haar measure; a finite type `ι` of
leaves; matrices of the shape `QShape`.
-/

set_option autoImplicit false

namespace Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The density of a tilted one-link law. -/
noncomputable def tiltDens (B : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  Real.exp (pr B g) / ∫ g', Real.exp (pr B g') ∂(probHaar SU2Group)

/-- **(K) at `(k, R)`.** -/
def TiltKR (k R : ℝ) : Prop :=
  ∀ B B' : Matrix (Fin 2) (Fin 2) ℂ, QShape B → QShape B' →
    Real.sqrt (qn B) ≤ R → Real.sqrt (qn B') ≤ R →
    KrBounded (probHaar SU2Group) su2ChordDist (tiltDens B) (tiltDens B')
      (2 * k * Real.sqrt (qn (B' - B)))

lemma krBounded_self (p : SU2Group → ℝ) :
    KrBounded (probHaar SU2Group) su2ChordDist p p 0 :=
  ⟨le_rfl, fun ψ _ _ ↦ by simp⟩

lemma sqrt_qn_smul_rho {τ : ℝ} (hτ : 0 ≤ τ) (g : SU2Group) :
    Real.sqrt (qn ((τ : ℂ) • su2FundRep.ρ g)) = τ := by
  rw [qn_smul, qn_rho, mul_one, Real.sqrt_sq hτ]

lemma sqrt_qn_smul_sub {τ : ℝ} (hτ : 0 ≤ τ) (h h' : SU2Group) :
    Real.sqrt (qn ((τ : ℂ) • su2FundRep.ρ h - (τ : ℂ) • su2FundRep.ρ h')) =
      τ * su2ChordDist h h' := by
  rw [← smul_sub, qn_smul, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ]
  rfl

/-- Fubini for a product over `Option ι`: the centre outside, the leaves inside. -/
theorem integral_pi_option {ι : Type*} [Fintype ι] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (F : (Option ι → G) → ℝ)
    (hF : Integrable F (Measure.pi fun _ : Option ι ↦ μ)) :
    ∫ σ, F σ ∂(Measure.pi fun _ : Option ι ↦ μ) =
      ∫ g, ∫ u : ι → G, F (fun o : Option ι ↦ Option.casesOn o g u)
        ∂(Measure.pi fun _ : ι ↦ μ) ∂μ := by
  have hsymm : ∀ (u : ι → G) (g : G),
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ G)).symm (u, g) =
        fun o : Option ι ↦ Option.casesOn o g u := fun u g ↦ by
    funext o
    cases o <;> rfl
  have hmap := Measure.pi_map_piOptionEquivProd (fun _ : Option ι ↦ μ)
  have hint : Integrable (fun p : (ι → G) × G ↦
      F ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ G)).symm p))
      ((Measure.pi fun _ : ι ↦ μ).prod μ) := by
    have h := hF
    rw [← hmap] at h
    exact (integrable_map_equiv _ _).mp h
  rw [← hmap, integral_map_equiv, integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  exact congrArg F (hsymm u g)

section Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The energy of the canonical star: each leaf is joined to the centre by `τ a` times one trace
and carries the pairing with its own matrix `N a`. -/
noncomputable def starE (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Option ι → SU2Group) : ℝ :=
  ∑ a, (τ a * χ (σ none * σ (some a)) + pr (N a) (σ (some a)))

/-- The weight of the canonical star. -/
noncomputable def starW (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Option ι → SU2Group) : ℝ :=
  Real.exp (starE τ N σ)

/-- The product over the leaves of their one-link integrals, at the value `g` of the centre. -/
noncomputable def starP (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  ∏ a, ∫ h, Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ g + N a) h) ∂(probHaar SU2Group)

lemma starE_leaf (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) (σ : Option ι → SU2Group)
    (a : ι) (h : SU2Group) :
    starE τ N (Function.update σ (some a) h) =
      pr ((τ a : ℂ) • su2FundRep.ρ (σ none) + N a) h +
        ∑ a' ∈ Finset.univ.erase a,
          (τ a' * χ (σ none * σ (some a')) + pr (N a') (σ (some a'))) := by
  unfold starE
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hnone : Function.update σ (some a) h none = σ none :=
    Function.update_of_ne (Option.some_ne_none a).symm h σ
  have hrest : ∀ a' ∈ Finset.univ.erase a,
      (τ a' * χ (Function.update σ (some a) h none * Function.update σ (some a) h (some a')) +
        pr (N a') (Function.update σ (some a) h (some a'))) =
      (τ a' * χ (σ none * σ (some a')) + pr (N a') (σ (some a'))) := fun a' ha' ↦ by
    have hne : (some a' : Option ι) ≠ some a := fun e ↦
      (Finset.ne_of_mem_erase ha') (Option.some.inj e)
    rw [hnone, Function.update_of_ne hne]
  rw [Finset.sum_congr rfl hrest, hnone, Function.update_self, pr_add, pr_smul, pr_rho]

lemma starE_centre (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) (σ : Option ι → SU2Group)
    (g : SU2Group) :
    starE τ N (Function.update σ none g) =
      pr (∑ a, (τ a : ℂ) • su2FundRep.ρ (σ (some a))) g + ∑ a, pr (N a) (σ (some a)) := by
  unfold starE
  have hterm : ∀ a ∈ (Finset.univ : Finset ι),
      (τ a * χ (Function.update σ none g none * Function.update σ none g (some a)) +
        pr (N a) (Function.update σ none g (some a))) =
      pr ((τ a : ℂ) • su2FundRep.ρ (σ (some a))) g + pr (N a) (σ (some a)) := fun a _ ↦ by
    rw [Function.update_self, Function.update_of_ne (Option.some_ne_none a), pr_smul, pr_rho,
      class_comm chi_conj_all]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, pr_sum]

/-- The law of a leaf, given the rest, is a tilted law. -/
lemma cond_starW_some (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Option ι → SU2Group) (a : ι) :
    Measure.cond (probHaar SU2Group) (starW τ N) (some a) σ =
      tiltDens ((τ a : ℂ) • su2FundRep.ρ (σ none) + N a) := by
  funext h
  have hW : ∀ h' : SU2Group, starW τ N (Function.update σ (some a) h') =
      Real.exp (∑ a' ∈ Finset.univ.erase a,
          (τ a' * χ (σ none * σ (some a')) + pr (N a') (σ (some a')))) *
        Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ (σ none) + N a) h') := fun h' ↦ by
    unfold starW
    rw [starE_leaf, ← Real.exp_add, add_comm]
  unfold Measure.cond Measure.zsite tiltDens
  rw [hW h]
  simp_rw [hW]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The law of the centre, given the leaves, is a tilted law. -/
lemma cond_starW_none (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Option ι → SU2Group) :
    Measure.cond (probHaar SU2Group) (starW τ N) none σ =
      tiltDens (∑ a, (τ a : ℂ) • su2FundRep.ρ (σ (some a))) := by
  funext g
  have hW : ∀ g' : SU2Group, starW τ N (Function.update σ none g') =
      Real.exp (∑ a, pr (N a) (σ (some a))) *
        Real.exp (pr (∑ a, (τ a : ℂ) • su2FundRep.ρ (σ (some a))) g') := fun g' ↦ by
    unfold starW
    rw [starE_centre, ← Real.exp_add, add_comm]
  unfold Measure.cond Measure.zsite tiltDens
  rw [hW g]
  simp_rw [hW]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

omit [DecidableEq ι] in
/-- The weight of the star is a weight. -/
lemma starW_weight (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ m M : ℝ, Measure.Weight (starW τ N : (Option ι → SU2Group) → ℝ) m M := by
  choose c hc using fun a ↦ exists_abs_pr_le (N a)
  have hbd : ∀ σ : Option ι → SU2Group, |starE τ N σ| ≤ ∑ a, (2 * |τ a| + c a) := fun σ ↦ by
    unfold starE
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ ↦ ?_)
    have h1 : |τ a * χ (σ none * σ (some a))| ≤ 2 * |τ a| := by
      rw [abs_mul]
      have h2 := su2_abs_charPlaq_le (σ none * σ (some a))
      nlinarith [abs_nonneg (τ a)]
    exact le_trans (abs_add_le _ _) (add_le_add h1 (hc a (σ (some a))))
  have hcont : Continuous (starE τ N : (Option ι → SU2Group) → ℝ) := by
    unfold starE
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact (continuous_const.mul (continuous_chi.comp
      ((continuous_apply none).mul (continuous_apply (some a))))).add
      ((continuous_pr (N a)).comp (continuous_apply (some a)))
  have hmeas : Measurable (starW τ N : (Option ι → SU2Group) → ℝ) :=
    (Real.continuous_exp.comp hcont).measurable
  refine ⟨Real.exp (-(∑ a, (2 * |τ a| + c a))), Real.exp (∑ a, (2 * |τ a| + c a)),
    ⟨hmeas, Real.exp_pos _, fun σ ↦ ?_, fun σ ↦ ?_⟩⟩
  · exact Real.exp_le_exp.mpr (abs_le.mp (hbd σ)).1
  · exact Real.exp_le_exp.mpr (abs_le.mp (hbd σ)).2

lemma centre_tilt_update (τ : ι → ℝ) (σ : Option ι → SU2Group) (a : ι) (h : SU2Group) :
    (∑ a', (τ a' : ℂ) • su2FundRep.ρ (Function.update σ (some a) h (some a'))) -
        ∑ a', (τ a' : ℂ) • su2FundRep.ρ (σ (some a')) =
      (τ a : ℂ) • su2FundRep.ρ h - (τ a : ℂ) • su2FundRep.ρ (σ (some a)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [Function.update_self]
  · intro a' _ hne
    have hne' : (some a' : Option ι) ≠ some a := fun e ↦ hne (Option.some.inj e)
    rw [Function.update_of_ne hne', sub_self]
  · intro hna
    exact absurd (Finset.mem_univ a) hna

omit [DecidableEq ι] in
lemma sqrt_qn_centre_le {τ : ι → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (u : ι → SU2Group) :
    Real.sqrt (qn (∑ a, (τ a : ℂ) • su2FundRep.ρ (u a))) ≤ ∑ a, τ a := by
  calc Real.sqrt (qn (∑ a, (τ a : ℂ) • su2FundRep.ρ (u a)))
      ≤ ∑ a, Real.sqrt (qn ((τ a : ℂ) • su2FundRep.ρ (u a))) := sqrt_qn_sum_le _ _
    _ = ∑ a, τ a := Finset.sum_congr rfl fun a _ ↦ sqrt_qn_smul_rho (hτ0 a) _

lemma sqrt_qn_leaf_le {τ : ℝ} (hτ : 0 ≤ τ) (g : SU2Group) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Real.sqrt (qn ((τ : ℂ) • su2FundRep.ρ g + N)) ≤ τ + Real.sqrt (qn N) := by
  have h := sqrt_qn_add_le ((τ : ℂ) • su2FundRep.ρ g) N
  rw [sqrt_qn_smul_rho hτ] at h
  exact h

/-- **The interdependence of the star.** -/
theorem star_krInterdep {k R : ℝ} (hK : TiltKR k R) {τ : ι → ℝ} (hτ0 : ∀ a, 0 ≤ τ a)
    (hτR : ∑ a, τ a ≤ R) {N : ι → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ a, QShape (N a))
    (hleaf : ∀ a, τ a + Real.sqrt (qn (N a)) ≤ R) :
    KrInterdep (probHaar SU2Group) su2ChordDist (starW τ N)
      (starC fun a ↦ 2 * k * τ a) := by
  have hsymm := su2ChordDist_isBoundedPseudometric.2.1
  have hQc : ∀ u : ι → SU2Group, QShape (∑ a, (τ a : ℂ) • su2FundRep.ρ (u a)) := fun u ↦
    qShape_sum _ _ fun a _ ↦ qShape_smul (qShape_rho (u a)) (τ a)
  have hQl : ∀ (a : ι) (g : SU2Group), QShape ((τ a : ℂ) • su2FundRep.ρ g + N a) := fun a g ↦
    qShape_add (qShape_smul (qShape_rho g) (τ a)) (hN a)
  intro s t' hst σ h
  cases s with
  | none =>
    cases t' with
    | none => exact absurd rfl hst
    | some a =>
      rw [cond_starW_none, cond_starW_none]
      have h1 := hK _ _ (hQc fun a' ↦ σ (some a'))
        (hQc fun a' ↦ Function.update σ (some a) h (some a'))
        (le_trans (sqrt_qn_centre_le hτ0 _) hτR) (le_trans (sqrt_qn_centre_le hτ0 _) hτR)
      rw [centre_tilt_update, sqrt_qn_smul_sub (hτ0 a), hsymm h (σ (some a))] at h1
      have e : starC (fun a ↦ 2 * k * τ a) none (some a) * su2ChordDist (σ (some a)) h =
          2 * k * (τ a * su2ChordDist (σ (some a)) h) := by
        rw [starC_none_some]
        ring
      rw [e]
      exact h1
  | some a =>
    cases t' with
    | none =>
      rw [cond_starW_some, cond_starW_some, Function.update_self]
      have h1 := hK _ _ (hQl a (σ none)) (hQl a h)
        (le_trans (sqrt_qn_leaf_le (hτ0 a) _ _) (hleaf a))
        (le_trans (sqrt_qn_leaf_le (hτ0 a) _ _) (hleaf a))
      rw [add_sub_add_right_eq_sub, sqrt_qn_smul_sub (hτ0 a), hsymm h (σ none)] at h1
      have e : starC (fun a ↦ 2 * k * τ a) (some a) none * su2ChordDist (σ none) h =
          2 * k * (τ a * su2ChordDist (σ none) h) := by
        rw [starC_some_none]
        ring
      rw [e]
      exact h1
    | some a' =>
      have hnone : Function.update σ (some a') h none = σ none :=
        Function.update_of_ne (Option.some_ne_none a').symm h σ
      rw [cond_starW_some, cond_starW_some, hnone, starC_some_some, zero_mul]
      exact krBounded_self _

/-- **The discrepancy of two stars that differ in the matrices of their leaves.** -/
theorem star_krDiscrep {k R : ℝ} (hK : TiltKR k R) {τ : ι → ℝ} (hτ0 : ∀ a, 0 ≤ τ a)
    {N N' : ι → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ a, QShape (N a)) (hN' : ∀ a, QShape (N' a))
    (hleaf : ∀ a, τ a + Real.sqrt (qn (N a)) ≤ R)
    (hleaf' : ∀ a, τ a + Real.sqrt (qn (N' a)) ≤ R) :
    KrDiscrep (probHaar SU2Group) su2ChordDist (starW τ N) (starW τ N')
      (fun o : Option ι ↦ Option.casesOn o 0
        (fun a ↦ 2 * k * Real.sqrt (qn (N' a - N a)))) := by
  intro s σ
  cases s with
  | none =>
    rw [cond_starW_none, cond_starW_none]
    exact krBounded_self _
  | some a =>
    rw [cond_starW_some, cond_starW_some]
    have h1 := hK _ _ (qShape_add (qShape_smul (qShape_rho (σ none)) (τ a)) (hN a))
      (qShape_add (qShape_smul (qShape_rho (σ none)) (τ a)) (hN' a))
      (le_trans (sqrt_qn_leaf_le (hτ0 a) _ _) (hleaf a))
      (le_trans (sqrt_qn_leaf_le (hτ0 a) _ _) (hleaf' a))
    rw [add_sub_add_left_eq_sub] at h1
    exact h1

omit [DecidableEq ι] in
lemma starW_cases (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group)
    (u : ι → SU2Group) :
    starW τ N (fun o : Option ι ↦ Option.casesOn o g u) =
      ∏ a, Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ g + N a) (u a)) := by
  unfold starW starE
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [pr_add, pr_smul, pr_rho]

omit [DecidableEq ι] in
/-- **The Gibbs mean of a function of the centre is its mean under `starP`.** -/
lemma gibbs_star_eq (τ : ι → ℝ) (N : ι → Matrix (Fin 2) (Fin 2) ℂ) {m M : ℝ}
    (hW : Measure.Weight (starW τ N : (Option ι → SU2Group) → ℝ) m M)
    {ψ : SU2Group → ℝ} {K : ℝ}
    (hf : Measure.Obs (fun σ : Option ι → SU2Group ↦ ψ (σ none)) K) :
    Measure.gibbs (probHaar SU2Group) (starW τ N) (fun σ ↦ ψ (σ none)) =
      (∫ g, ψ g * starP τ N g ∂(probHaar SU2Group)) /
        (∫ g, starP τ N g ∂(probHaar SU2Group)) := by
  classical
  have hprod : ∀ g : SU2Group,
      ∫ u : ι → SU2Group, ∏ a, Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ g + N a) (u a))
          ∂(Measure.pi fun _ : ι ↦ probHaar SU2Group) = starP τ N g := fun g ↦
    integral_fintype_prod_eq_prod
      (fun (a : ι) (h : SU2Group) ↦ Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ g + N a) h))
  have hnum : ∫ σ, starW τ N σ * ψ (σ none)
        ∂(Measure.pi fun _ : Option ι ↦ probHaar SU2Group) =
      ∫ g, ψ g * starP τ N g ∂(probHaar SU2Group) := by
    rw [integral_pi_option (probHaar SU2Group) _ (Measure.integrable_W_mul hW hf)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have hinner : ∀ u : ι → SU2Group,
        starW τ N (fun o : Option ι ↦ Option.casesOn o g u) * ψ g =
          (∏ a, Real.exp (pr ((τ a : ℂ) • su2FundRep.ρ g + N a) (u a))) * ψ g := fun u ↦ by
      rw [starW_cases]
    change ∫ u : ι → SU2Group, starW τ N (fun o : Option ι ↦ Option.casesOn o g u) * ψ g
        ∂(Measure.pi fun _ : ι ↦ probHaar SU2Group) = ψ g * starP τ N g
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_mul_const, hprod g,
      mul_comm]
  have hden : ∫ σ, starW τ N σ ∂(Measure.pi fun _ : Option ι ↦ probHaar SU2Group) =
      ∫ g, starP τ N g ∂(probHaar SU2Group) := by
    rw [integral_pi_option (probHaar SU2Group) _ (Measure.integrable_W hW)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ∫ u : ι → SU2Group, starW τ N (fun o : Option ι ↦ Option.casesOn o g u)
        ∂(Measure.pi fun _ : ι ↦ probHaar SU2Group) = starP τ N g
    rw [integral_congr_ae (Filter.Eventually.of_forall fun u ↦ starW_cases τ N g u)]
    exact hprod g
  unfold Measure.gibbs
  rw [hnum, hden]

omit [DecidableEq ι] in
/-- **THE CANONICAL STAR.** Under (K) at `(k, R)`: the means of a chordal Lipschitz function of
the centre under two stars that differ in the matrices of their leaves. -/
theorem canonical_star_kr {k R : ℝ} (hk : 0 ≤ k) (hK : TiltKR k R) {τ : ι → ℝ}
    (hτ0 : ∀ a, 0 ≤ τ a) (hτR : ∑ a, τ a ≤ R) (hγ1 : ∑ a, 2 * k * τ a < 1)
    {N N' : ι → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ a, QShape (N a)) (hN' : ∀ a, QShape (N' a))
    (hleaf : ∀ a, τ a + Real.sqrt (qn (N a)) ≤ R)
    (hleaf' : ∀ a, τ a + Real.sqrt (qn (N' a)) ≤ R)
    {ψ : SU2Group → ℝ} (hψ : Measurable ψ) (hψl : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    |(∫ g, ψ g * starP τ N' g ∂(probHaar SU2Group)) / (∫ g, starP τ N' g ∂(probHaar SU2Group)) -
        (∫ g, ψ g * starP τ N g ∂(probHaar SU2Group)) /
          (∫ g, starP τ N g ∂(probHaar SU2Group))| ≤
      (∑ a, 2 * k * Real.sqrt (qn (N' a - N a)) * (2 * k * τ a)) /
        (1 - ∑ a, (2 * k * τ a) ^ 2) := by
  classical
  obtain ⟨m, M, hW⟩ := starW_weight τ N
  obtain ⟨m', M', hW'⟩ := starW_weight τ N'
  have hγ0 : ∀ a, 0 ≤ 2 * k * τ a := fun a ↦ mul_nonneg (mul_nonneg zero_le_two hk) (hτ0 a)
  have hb0 : ∀ o : Option ι, 0 ≤ (Option.casesOn o 0
      (fun a ↦ 2 * k * Real.sqrt (qn (N' a - N a))) : ℝ) := fun o ↦ by
    cases o with
    | none => exact le_rfl
    | some a => exact mul_nonneg (mul_nonneg zero_le_two hk) (Real.sqrt_nonneg _)
  have key := star_comparison (probHaar SU2Group) su2ChordDist_isBoundedPseudometric hW hW'
    hγ0 hγ1 (star_krInterdep hK hτ0 hτR hN hleaf) _ hb0
    (star_krDiscrep hK hτ0 hN hN' hleaf hleaf') hψ hψl
  obtain ⟨x₀⟩ : Nonempty SU2Group := inferInstance
  have hf : Measure.Obs (fun σ : Option ι → SU2Group ↦ ψ (σ none)) (|ψ x₀| + 2) :=
    ⟨hψ.comp (measurable_pi_apply none), fun σ ↦ by
      have h1 := hψl (σ none) x₀
      have h2 := su2ChordDist_isBoundedPseudometric.2.2.2.2 (σ none) x₀
      have h3 := abs_sub_abs_le_abs_sub (ψ (σ none)) (ψ x₀)
      linarith⟩
  rw [gibbs_star_eq τ N' hW' hf, gibbs_star_eq τ N hW hf] at key
  dsimp only at key
  rw [zero_add] at key
  exact key

end Star


end Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
