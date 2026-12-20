/-
  Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
  The Kantorovich comparison of two Gibbs weights on a finite set of sites, with the bound of
  the removed mass as a hypothesis, and its value on a star: a centre joined to each leaf `a`
  with a weight `γ a` in both directions. The Gibbs means of a Lipschitz function of the centre
  under two weights differ by at most `(b none + ∑ a, b (some a) * γ a) / (1 - ∑ a, γ a ^ 2)`.
-/
import Aperanton.KantorovichDobrushinAndS3Hessian4D

set_option linter.style.header false

/-!
# The Kantorovich comparison of two Gibbs weights on a star

## What it binds
Root 1293's `KrInterdep`, `KrDiscrep`, `LipBound`, `IsBoundedPseudometric` and its comparison
of two Gibbs weights; root 25's `removed`; the Gibbs means, conditional expectations and
sweeps of the library's Dobrushin modules (`Measure.gibbs`, `Measure.condExp`,
`Measure.sweep`, `Measure.Weight`, `Measure.Obs`).

## The statement it supplies
`star_comparison` is the comparison that
`Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D` applies to the star of one
cover link of the decimated weight of SU(2).

## What it proves
* `abs_gibbs_condExp_sub_le_kr'`, `abs_gibbs'_sweep_sub_le_kr'`: the two lemmas of root 1293 on
  one conditional expectation and on a sweep, which are private there, with their proofs.
* `comparison_removed_kr`: the comparison of root 1293 with the bound of the removed mass as a
  hypothesis: for an interdependence matrix `C ≥ 0` of row sums at most `α < 1` and a
  discrepancy vector `b ≥ 0`, if `removed C L d t ≤ r t` for every list `L` of sites, then the
  Gibbs means of an observable with Lipschitz vector `d` under the two weights differ by at
  most `∑ t, b t * r t`.
* `starC`, `starC_none_none`, `starC_none_some`, `starC_some_none`, `starC_some_some`,
  `starC_nonneg`, `centreVec`, `centreVec_none`, `centreVec_some`: on the sites `Option ι`, the
  matrix `starC γ` joins the centre `none` and the leaf `some a` with the weight `γ a` in both
  directions and is `0` elsewhere; `centreVec` is `1` at the centre and `0` at the leaves.
* `star_removed_le`: for `γ ≥ 0` with `∑ a, γ a ^ 2 < 1` the removed mass of the vector of the
  centre is at most `1 / (1 - ∑ a, γ a ^ 2)` at the centre and `γ a / (1 - ∑ a, γ a ^ 2)` at
  the leaf `a`, for every list of sites.
* `star_comparison`: for `γ ≥ 0` with `∑ a, γ a < 1`, a weight `W` with `KrInterdep` for
  `starC γ`, a second weight `W'` with `KrDiscrep` for a vector `b ≥ 0`, and `ψ` measurable
  with `|ψ x - ψ y| ≤ ρ_dist x y`: the Gibbs means of `ψ` at the centre under `W'` and under
  `W` differ by at most `(b none + ∑ a, b (some a) * γ a) / (1 - ∑ a, γ a ^ 2)`.

## From which hypotheses
As named in each statement: a probability measure, a bounded pseudometric, two weights bounded
above and below, the interdependence of the first and the discrepancy of the two.

## The domain of the theorems
Finite sets of sites `S` and `Option ι`, every probability measure on a measurable space,
every bounded pseudometric.
-/

set_option autoImplicit false

namespace Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D

open MeasureTheory
open Aperanton
open Aperanton.KantorovichDobrushinAndS3Hessian4D

/-- The private lemma `abs_gibbs_condExp_sub_le_kr` of root 1293. -/
theorem abs_gibbs_condExp_sub_le_kr' {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (b : S → ℝ) (hb : KrDiscrep μ ρ_dist W W' b)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (s : S) :
    |Measure.gibbs μ W' (Measure.condExp μ W s f) - Measure.gibbs μ W' f| ≤
      b s * d s := by
  rw [← Measure.gibbs_condExp hW' s hf,
    ← Measure.gibbs_sub hW' (Measure.condExp_obs hW s hf) (Measure.condExp_obs hW' s hf)]
  refine Measure.abs_gibbs_le hW'
    ⟨(Measure.condExp_obs hW s hf).meas.sub (Measure.condExp_obs hW' s hf).meas,
      fun ω ↦ le_trans (abs_sub _ _)
        (add_le_add (Measure.abs_condExp_le hW s hf ω)
          (Measure.abs_condExp_le hW' s hf ω))⟩ (b s * d s) fun ω ↦ ?_
  have hmeas : Measurable fun x ↦ f (Function.update ω s x) :=
    hf.meas.comp (Measure.measurable_update_spin ω s)
  have hpt : Measure.condExp μ W s f ω - Measure.condExp μ W' s f ω =
      ∫ g, (Measure.cond μ W s ω g - Measure.cond μ W' s ω g) *
        f (Function.update ω s g) ∂μ := by
    unfold Measure.condExp
    rw [← integral_sub
      ((Measure.cond_integrable hW s ω).mul_bdd hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hf.bd _))
      ((Measure.cond_integrable hW' s ω).mul_bdd hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hf.bd _))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  change |Measure.condExp μ W s f ω - Measure.condExp μ W' s f ω| ≤ b s * d s
  rw [hpt]
  exact abs_integral_sub_mul_le_of_krBounded μ
    (Measure.cond_integrable hW s ω) (Measure.cond_integrable hW' s ω)
    (by rw [Measure.cond_integral hW s ω, Measure.cond_integral hW' s ω])
    (hb s ω) hmeas (hfd.1 s) fun x x' ↦ hfd.2 s ω x x'

/-- The private lemma `abs_gibbs'_sweep_sub_le_kr` of root 1293. -/
theorem abs_gibbs'_sweep_sub_le_kr' {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (b : S → ℝ) (hb : KrDiscrep μ ρ_dist W W' b) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Measure.Obs f K → ∀ d : S → ℝ, LipBound ρ_dist f d →
      |Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.sweep μ W L f)| ≤
        ∑ t, b t * removed C L d t := by
  induction L with
  | nil => intro f K _ d _; simp [Measure.sweep, removed]
  | cons s L ih =>
      intro f K hf d hfd
      have h1 := abs_gibbs_condExp_sub_le_kr' μ hW hW' b hb hf d hfd s
      have h2 := ih (Measure.condExp_obs hW s hf) (stepB C s d)
        (lipBound_condExp μ hρ hW C hC0 hCW hf d hfd s)
      have hsum : ∑ t, b t * removed C (s :: L) d t =
          b s * d s + ∑ t, b t * removed C L (stepB C s d) t := by
        simp only [removed, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, Measure.sweep]
      rw [abs_sub_comm] at h1
      calc |Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f))|
          = |(Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.condExp μ W s f)) +
              (Measure.gibbs μ W' (Measure.condExp μ W s f) -
                Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f)))| := by
              rw [sub_add_sub_cancel]
        _ ≤ |Measure.gibbs μ W' f - Measure.gibbs μ W' (Measure.condExp μ W s f)| +
              |Measure.gibbs μ W' (Measure.condExp μ W s f) -
                Measure.gibbs μ W' (Measure.sweep μ W L (Measure.condExp μ W s f))| :=
              abs_add_le _ _
        _ ≤ b s * d s + ∑ t, b t * removed C L (stepB C s d) t := add_le_add h1 h2

/-- **THE COMPARISON WITH A BOUND OF THE REMOVED MASS.** The comparison theorem of root 1293,
with the mass removed at each site bounded by a vector `r` in the place of the level argument. -/
theorem comparison_removed_kr {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (b : S → ℝ) (hb0 : ∀ t, 0 ≤ b t) (hb : KrDiscrep μ ρ_dist W W' b)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d)
    (r : S → ℝ) (hr : ∀ (L : List S) (t : S), removed C L d t ≤ r t) :
    |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤ ∑ t, b t * r t := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  have hd0 : ∀ t, 0 ≤ d t := hfd.1
  have hm : ∀ n : ℕ, |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      (∑ t, b t * r t) + α ^ n * (D_max * ∑ t, d t) := by
    intro n
    have hA := abs_gibbs'_sweep_sub_le_kr' μ hρ hW hW' C hC hCW b hb (fullSweeps S n) hf d hfd
    have hlip_n := lipBound_sweep μ hρ hW C hC hCW (fullSweeps S n) hf d hfd
    have hosc_n : Measure.OscBound (Measure.sweep μ W (fullSweeps S n) f)
        (fun t ↦ D_max * applyB C (fullSweeps S n) d t) := fun s ω g g' ↦ by
      calc |Measure.sweep μ W (fullSweeps S n) f (Function.update ω s g) -
              Measure.sweep μ W (fullSweeps S n) f (Function.update ω s g')|
          ≤ applyB C (fullSweeps S n) d s * ρ_dist g g' := hlip_n.2 s ω g g'
        _ ≤ applyB C (fullSweeps S n) d s * D_max :=
              mul_le_mul_of_nonneg_left (hρ.2.2.2.2 g g') (hlip_n.1 s)
        _ = D_max * applyB C (fullSweeps S n) d s := mul_comm _ _
    have hB : |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
          Measure.gibbs μ W (Measure.sweep μ W (fullSweeps S n) f)| ≤
        α ^ n * (D_max * ∑ t, d t) := by
      have hglob := fun ω ω' ↦ Measure.abs_sub_le_sum_osc _ _ hosc_n ω ω'
      have hstep1 := Measure.abs_gibbs_sub_gibbs_le (μ := μ) hW hW'
        (Measure.sweep_obs hW (fullSweeps S n) hf) _ hglob
      have hstep2 : ∑ t, D_max * applyB C (fullSweeps S n) d t ≤
          α ^ n * (D_max * ∑ t, d t) := by
        rw [← Finset.mul_sum]
        have hit := applyB_iter_le C hC α hα0 hα1.le hrow n d hd0
        have hm1 := mul_le_mul_of_nonneg_left hit hD0
        linarith
      exact le_trans hstep1 hstep2
    have hremsum : ∑ t, b t * removed C (fullSweeps S n) d t ≤ ∑ t, b t * r t :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hr _ t) (hb0 t)
    rw [Measure.gibbs_sweep hW (fullSweeps S n) hf] at hB
    calc |Measure.gibbs μ W' f - Measure.gibbs μ W f|
        = |(Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)) +
            (Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f)| := by rw [sub_add_sub_cancel]
      _ ≤ |Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)| +
            |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f| := abs_add_le _ _
      _ ≤ (∑ t, b t * r t) + α ^ n * (D_max * ∑ t, d t) :=
          add_le_add (le_trans hA hremsum) hB
  by_contra hcon
  have hlt : ∑ t, b t * r t < |Measure.gibbs μ W' f - Measure.gibbs μ W f| := not_le.mp hcon
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = D_max * ∑ t, d t := ⟨_, rfl⟩
  have hM0 : 0 ≤ Mt := by
    rw [hMt]
    exact mul_nonneg hD0 (Finset.sum_nonneg fun t _ ↦ hd0 t)
  have hden : (0 : ℝ) < Mt + 1 := by linarith
  have hgap : 0 < |Measure.gibbs μ W' f - Measure.gibbs μ W f| - ∑ t, b t * r t := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hgap hden) hα1
  have h3 : α ^ n * (Mt + 1) < |Measure.gibbs μ W' f - Measure.gibbs μ W f| - ∑ t, b t * r t :=
    (lt_div_iff₀ hden).mp hn
  have hpow0 : 0 ≤ α ^ n := pow_nonneg hα0 n
  have h4 : α ^ n * Mt ≤ α ^ n * (Mt + 1) := mul_le_mul_of_nonneg_left (by linarith) hpow0
  have h5 := hm n
  rw [← hMt] at h5
  linarith

/-! ## The star -/

/-- The matrix of a star: the centre `none` and each leaf `some a` are joined with the weight
`γ a` in both directions; no two leaves are joined. -/
def starC {ι : Type*} (γ : ι → ℝ) (s t : Option ι) : ℝ :=
  match s, t with
  | none, some a => γ a
  | some a, none => γ a
  | _, _ => 0

@[simp] lemma starC_none_none {ι : Type*} (γ : ι → ℝ) : starC γ none none = 0 := rfl
@[simp] lemma starC_none_some {ι : Type*} (γ : ι → ℝ) (a : ι) : starC γ none (some a) = γ a := rfl
@[simp] lemma starC_some_none {ι : Type*} (γ : ι → ℝ) (a : ι) : starC γ (some a) none = γ a := rfl
@[simp] lemma starC_some_some {ι : Type*} (γ : ι → ℝ) (a a' : ι) :
    starC γ (some a) (some a') = 0 := rfl

lemma starC_nonneg {ι : Type*} {γ : ι → ℝ} (hγ : ∀ a, 0 ≤ γ a) (s t : Option ι) :
    0 ≤ starC γ s t := by
  cases s with
  | none =>
    cases t with
    | none => exact le_rfl
    | some a => exact hγ a
  | some a =>
    cases t with
    | none => exact hγ a
    | some a' => exact le_rfl

/-- The vector of an observable that reads the centre alone. -/
def centreVec {ι : Type*} (t : Option ι) : ℝ :=
  match t with
  | none => 1
  | some _ => 0

@[simp] lemma centreVec_none {ι : Type*} : centreVec (none : Option ι) = 1 := rfl
@[simp] lemma centreVec_some {ι : Type*} (a : ι) : centreVec (some a) = 0 := rfl

/-- **The removed mass on a star.** -/
theorem star_removed_le {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → ℝ}
    (hγ : ∀ a, 0 ≤ γ a) (hΛ : ∑ a, γ a ^ 2 < 1) (L : List (Option ι)) :
    removed (starC γ) L centreVec none ≤ 1 / (1 - ∑ a, γ a ^ 2) ∧
      ∀ a, removed (starC γ) L centreVec (some a) ≤ γ a / (1 - ∑ a, γ a ^ 2) := by
  have hC := starC_nonneg hγ
  have hd0 : ∀ t : Option ι, 0 ≤ centreVec t := fun t ↦ by
    cases t with
    | none => exact zero_le_one
    | some a => exact le_rfl
  obtain ⟨R, hR⟩ : ∃ R : Option ι → ℝ, R = removed (starC γ) L centreVec := ⟨_, rfl⟩
  have hR0 : ∀ t, 0 ≤ R t := fun t ↦ by
    rw [hR]
    exact removed_nonneg (starC γ) hC L centreVec hd0 t
  have hinv : ∀ t, R t ≤ centreVec t + CT (starC γ) R t := fun t ↦ by
    have h1 := removed_invariant (starC γ) hC L centreVec hd0 t
    have h2 := applyB_nonneg (starC γ) hC L centreVec hd0 t
    rw [hR]
    linarith
  have hleaf : ∀ a, R (some a) ≤ γ a * R none := fun a ↦ by
    have h := hinv (some a)
    unfold CT at h
    rw [Fintype.sum_option] at h
    simp only [starC_none_some, starC_some_some, zero_mul, Finset.sum_const_zero, add_zero,
      centreVec_some, zero_add] at h
    exact h
  have hcentre : R none ≤ 1 + ∑ a, γ a * R (some a) := by
    have h := hinv none
    unfold CT at h
    rw [Fintype.sum_option] at h
    simp only [starC_none_none, starC_some_none, zero_mul, zero_add, centreVec_none] at h
    exact h
  have hsum : ∑ a, γ a * R (some a) ≤ (∑ a, γ a ^ 2) * R none := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hleaf a) (hγ a)
    have e : γ a * (γ a * R none) = γ a ^ 2 * R none := by ring
    rw [e] at h
    exact h
  have hpos : 0 < 1 - ∑ a, γ a ^ 2 := by linarith
  have hcen : R none ≤ 1 / (1 - ∑ a, γ a ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [hR0 none]
  refine ⟨hR ▸ hcen, fun a ↦ ?_⟩
  have h1 := hleaf a
  have h2 : γ a * R none ≤ γ a * (1 / (1 - ∑ a, γ a ^ 2)) :=
    mul_le_mul_of_nonneg_left hcen (hγ a)
  have e : γ a * (1 / (1 - ∑ a, γ a ^ 2)) = γ a / (1 - ∑ a, γ a ^ 2) := by ring
  rw [e] at h2
  rw [← hR]
  exact le_trans h1 h2

/-- **THE SHARP COMPARISON ON A STAR.** Two weights on the sites `Option ι`; the first has the
interdependence of a star with weights `γ`, and the one-site laws of the two differ by `b`.
Then the Gibbs means of a Lipschitz function of the centre differ by at most
`(b none + ∑ a, b (some a) * γ a) / (1 - ∑ a, γ a ^ 2)`. -/
theorem star_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W W' : (Option ι → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    {γ : ι → ℝ} (hγ : ∀ a, 0 ≤ γ a) (hγ1 : ∑ a, γ a < 1)
    (hCW : KrInterdep μ ρ_dist W (starC γ))
    (b : Option ι → ℝ) (hb0 : ∀ t, 0 ≤ b t) (hb : KrDiscrep μ ρ_dist W W' b)
    {ψ : G → ℝ} (hψ : Measurable ψ) (hψl : ∀ x y, |ψ x - ψ y| ≤ ρ_dist x y) :
    |Measure.gibbs μ W' (fun σ ↦ ψ (σ none)) - Measure.gibbs μ W (fun σ ↦ ψ (σ none))| ≤
      (b none + ∑ a, b (some a) * γ a) / (1 - ∑ a, γ a ^ 2) := by
  have hle : ∀ a, γ a ≤ ∑ a, γ a := fun a ↦
    Finset.single_le_sum (fun i _ ↦ hγ i) (Finset.mem_univ a)
  have hΛ : ∑ a, γ a ^ 2 < 1 := by
    have h1 : ∑ a, γ a ^ 2 ≤ ∑ a, γ a := Finset.sum_le_sum fun a _ ↦ by
      have h := hle a
      nlinarith [hγ a]
    linarith
  have hpos : 0 < 1 - ∑ a, γ a ^ 2 := by linarith
  obtain ⟨x₀⟩ : Nonempty G := inferInstance
  have hf : Measure.Obs (fun σ : Option ι → G ↦ ψ (σ none)) (|ψ x₀| + D_max) :=
    ⟨hψ.comp (measurable_pi_apply none), fun σ ↦ by
      have h1 := hψl (σ none) x₀
      have h2 := hρ.2.2.2.2 (σ none) x₀
      have h3 := abs_sub_abs_le_abs_sub (ψ (σ none)) (ψ x₀)
      linarith⟩
  have hfd : LipBound ρ_dist (fun σ : Option ι → G ↦ ψ (σ none)) centreVec := by
    refine ⟨fun t ↦ ?_, fun s ω g g' ↦ ?_⟩
    · cases t with
      | none => exact zero_le_one
      | some a => exact le_rfl
    · cases s with
      | none =>
        simp only [Function.update_self, centreVec_none, one_mul]
        exact hψl g g'
      | some a =>
        have hne : (none : Option ι) ≠ some a := (Option.some_ne_none a).symm
        simp only [Function.update_of_ne hne, sub_self, abs_zero, centreVec_some, zero_mul,
          le_refl]
  have hrow : ∀ s, ∑ t, starC γ s t ≤ ∑ a, γ a := fun s ↦ by
    rw [Fintype.sum_option]
    cases s with
    | none => simp
    | some a =>
      simp only [starC_some_none, starC_some_some, Finset.sum_const_zero, add_zero]
      exact hle a
  obtain ⟨r, hrdef⟩ : ∃ r : Option ι → ℝ, r = fun t ↦
      match t with
      | none => 1 / (1 - ∑ a, γ a ^ 2)
      | some a => γ a / (1 - ∑ a, γ a ^ 2) := ⟨_, rfl⟩
  have hr : ∀ (L : List (Option ι)) (t : Option ι),
      removed (starC γ) L centreVec t ≤ r t := fun L t ↦ by
    have h := star_removed_le hγ hΛ L
    rw [hrdef]
    cases t with
    | none => exact h.1
    | some a => exact h.2 a
  have key := comparison_removed_kr μ hρ hW hW' (starC γ) (starC_nonneg hγ) hCW (∑ a, γ a)
    (Finset.sum_nonneg fun a _ ↦ hγ a) hγ1 hrow b hb0 hb hf centreVec hfd r hr
  have hsum : ∑ t, b t * r t = (b none + ∑ a, b (some a) * γ a) / (1 - ∑ a, γ a ^ 2) := by
    rw [Fintype.sum_option, hrdef]
    simp only
    rw [add_div, Finset.sum_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum] at key
  exact key


end Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
