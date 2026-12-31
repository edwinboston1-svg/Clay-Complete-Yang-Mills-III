/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheEffectiveWeightOfATowerIsAnIntegralOverCellsWithAWeightForTheTurnsOfEverySite4D

/-!
# The effective weight of a tower splits across a clean layer, with the inputs read in any gauge

Namespace `Aperanton.EffectiveWeightOfATowerInAnyGauge4D`.

## What it binds

The tower of block steps over Wilson's weight with random frames, a side, a radius and two
sharpnesses for each step. `effWeight` is the effective weight of its coarsest field: the integral
of the density of the tower over all finer links and all frames with Haar measure (root 3086). Its
links and frames are held by the cells of root 3087, one cell for all frames of a site and one for
each link. `Gives` says of probability measures `σ` on the cells that the integral of the density
over them is the effective weight at every coarsest field; Haar measure with a weight for the turns
of every site gives such measures (`gives_cellLaw`, from root 3092). `Inputs` lists what is asked in
one ball at a time for two coarsest fields: clean sets that are measurable and read the own cell and
the steps before it, rough places that are rare at every outside, and the far field forgotten.

## What it proves

1. A LONG CHANGE AS A CHAIN OF SHORT ONES (`chain_of_short_steps`), for any function of a field: if
   the change of the function along a short step next to `A` differs by at most `D` for two fields
   that differ next to `B`, the mixed difference of the function is at most `K D` for `K` steps.
2. THE CHANGE OF THE EFFECTIVE WEIGHT IS A MEAN UNDER THE LAW OF THE CELLS
   (`effWeight_change_sites`): the quotient of the effective weights of two coarsest fields is the
   mean of the exponential of the gain, for all measures that give the effective weight. The gain
   reads the cells next to the changed links (`gain_congr_sites`).
3. THE EXCHANGE (`effWeight_exchange_sites`). Four coarsest fields agree off `A` and `B`, and are
   one field `V₀₀` there. For every pair of coarsest fields that are `V₀₀` off `A` and `B` and
   differ from each other only next to `B`, there are measures that give the effective weight and
   clean sets with the inputs, with numbers of at most `θ i ^ 3` at the step `i` and
   `16 K M θ (i + 1) ^ 2 ≤ θ i`. Then
   `|log Z₁₁ - log Z₁₀ - log Z₀₁ + log Z₀₀| ≤ 16 a₀ c |A| siteBound R S₀ θ |A| n`, as soon as `A`
   and `B` are more than `n + 1` strides and one margin apart.

## The use

The effective weight does not depend on the gauge, so the measures and the clean sets may be chosen
anew for every pair of fields: the gauge may follow the field that is held next to `A`. The
conclusion is the approximate independence of the coarsest field across a clean layer, with a rate
that reads the first step alone, for ladders of any depth and any couplings of the finer steps.

## The proof

The density over a changed coarsest field is the density times the exponential of the gain, at every
value of the cells; integrated over measures that give the effective weight this is a quotient of
effective weights. A short step makes the gain small, its exponential is brought to the interval
from zero to one, the exchange of root 3087 is used for it, and the logarithm of a mean is compared
with that of another one. The short steps are summed along paths of the group (`ShortPaths`, root
3086, which holds them for SU(2)).

## The row

Root 3086 holds the same bound with one cell for every frame value and Haar measure on the cells.
Root 3087 holds the exchange of the means for any probability measures on the cells, root 3092 the
measures with a weight for the turns of every site.

## The constants at the values the hypotheses force

`16 a₀ c |A|`: `a₀` is the sharpness of the first step and `c` the length of the paths, `2 π` for
SU(2). With `θ 0 = 1 / a₀` the bound falls below one after a number of strides that is bounded by a
multiple of `log a₀` and `log |A|` over `log (a₀ / (8 M))`.

## The controls

`V₁₀ = V₀₀`: the left side is zero. Haar measure on all seats gives the effective weight. The forged
claim leaves out that the measures give the effective weight: then the mean belongs to another
weight, and the kernel refuses the claim.

## The field it works towards

The class of every level of a ladder of block steps: the influence of a far change of the coarsest
field on its effective weight, with inputs that are read in the gauge in which the energy of a step
is strictly convex.

## The names it supplies

`chain_of_short_steps`; `Gives`; `gives_cellLaw`; `siteMean_affine`; `abs_log_siteMean_sub_le`;
`effWeight_change_sites`; `gain_congr_sites`; `effWeight_step_sites`; `Inputs`;
`effWeight_exchange_sites`.

## The domain of the statements

Every compact group with a countable base and short paths for the continuous function `s`; every
real `β` and all real numbers `m j`, `a j` with `a 0 > 0`; every four sides `N μ ≥ 1`; every number
`T ≥ 1` of steps; all sides `L j` and radii `R j` that satisfy `SiteFits`; every two numbers
`1 ≤ s₀ ≤ S₀`; every sequence `θ i ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.EffectiveWeightOfATowerInAnyGauge4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (Weight ReadOff)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D

noncomputable section

/-! ## 1. A long change next to `A` as a chain of short ones, for any function of a field -/

section Chain

variable {G : Type*} [Group G] {M : Fin 4 → ℕ}

/-- THE CHAIN OF SHORT STEPS. Four fields agree off `A` and `B`; the first index is the choice next
to `A`, the second one the choice next to `B`. If the change of `Φ` along a step next to `A` between
`c / K`-close elements differs by at most `D` for two fields that differ next to `B`, the mixed
difference of `Φ` is at most `K D`. -/
theorem chain_of_short_steps {s : G → ℝ} {c : ℝ} (hpath : ShortPaths s c)
    {Φ : (Link4D M → G) → ℝ} {A B : Finset (Site4D M)} (hAB : ∀ y ∈ A, y ∉ B)
    {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D M → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {K : ℕ}
    (hK : 0 < K) {D : ℝ}
    (hstep : ∀ V₀ V₁ V₀' V₁' : Link4D M → G, (∀ ℓ, ℓ.1 ∉ A → V₁ ℓ = V₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ A → V₁' ℓ = V₀' ℓ) → (∀ ℓ, ℓ.1 ∉ B → V₀' ℓ = V₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → V₁' ℓ = V₁ ℓ) → (∀ ℓ, ℓ.1 ∈ A → Close s (c / K) (V₀ ℓ) (V₁ ℓ)) →
      (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → V₀ ℓ = V₀₀ ℓ) →
        |(Φ V₁ - Φ V₀) - (Φ V₁' - Φ V₀')| ≤ D) :
    |Φ V₁₁ - Φ V₁₀ - Φ V₀₁ + Φ V₀₀| ≤ K * D := by
  classical
  choose w w0 wK wc using fun ℓ : Link4D M ↦ hpath (V₀₀ ℓ) (V₁₀ ℓ) K hK
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Link4D M → G, ∀ i ℓ, W i ℓ = if ℓ.1 ∈ A then w ℓ i else V₀₀ ℓ :=
    ⟨fun i ℓ ↦ if ℓ.1 ∈ A then w ℓ i else V₀₀ ℓ, fun _ _ ↦ rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ℕ → Link4D M → G, ∀ i ℓ, W' i ℓ = if ℓ.1 ∈ A then w ℓ i else V₀₁ ℓ :=
    ⟨fun i ℓ ↦ if ℓ.1 ∈ A then w ℓ i else V₀₁ ℓ, fun _ _ ↦ rfl⟩
  have wA : ∀ i ℓ, ℓ.1 ∈ A → W i ℓ = w ℓ i := fun i ℓ h ↦ (hW i ℓ).trans (ite_eq_left h)
  have wO : ∀ i ℓ, ℓ.1 ∉ A → W i ℓ = V₀₀ ℓ := fun i ℓ h ↦ (hW i ℓ).trans (ite_eq_right h)
  have wA' : ∀ i ℓ, ℓ.1 ∈ A → W' i ℓ = w ℓ i := fun i ℓ h ↦ (hW' i ℓ).trans (ite_eq_left h)
  have wO' : ∀ i ℓ, ℓ.1 ∉ A → W' i ℓ = V₀₁ ℓ := fun i ℓ h ↦ (hW' i ℓ).trans (ite_eq_right h)
  have b0 : W 0 = V₀₀ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA 0 ℓ h, w0]
    · exact wO 0 ℓ h
  have bK : W K = V₁₀ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA K ℓ h, wK]
    · rw [wO K ℓ h, h1 ℓ h]
  have b0' : W' 0 = V₀₁ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA' 0 ℓ h, w0, h2 ℓ (hAB _ h)]
    · exact wO' 0 ℓ h
  have bK' : W' K = V₁₁ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA' K ℓ h, wK, h2' ℓ (hAB _ h)]
    · rw [wO' K ℓ h, h1' ℓ h]
  have sB : ∀ i ℓ, ℓ.1 ∉ B → W' i ℓ = W i ℓ := by
    intro i ℓ hB
    by_cases h : ℓ.1 ∈ A
    · rw [wA' i ℓ h, wA i ℓ h]
    · rw [wO' i ℓ h, wO i ℓ h, h2 ℓ hB]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ i, F i = Φ (W i) - Φ (W' i) :=
    ⟨fun i ↦ Φ (W i) - Φ (W' i), fun _ ↦ rfl⟩
  have step : ∀ i ∈ Finset.range K, |F (i + 1) - F i| ≤ D := by
    intro i hi
    have k1 := hstep (W i) (W (i + 1)) (W' i) (W' (i + 1)) (fun ℓ h ↦ by rw [wO _ ℓ h, wO _ ℓ h])
      (fun ℓ h ↦ by rw [wO' _ ℓ h, wO' _ ℓ h]) (fun ℓ h ↦ sB i ℓ h) (fun ℓ h ↦ sB (i + 1) ℓ h)
      (fun ℓ h ↦ by
        rw [wA _ ℓ h, wA _ ℓ h]
        exact wc ℓ i (Finset.mem_range.1 hi)) fun ℓ h _ ↦ wO i ℓ h
    have e2 : F (i + 1) - F i = (Φ (W (i + 1)) - Φ (W i)) - (Φ (W' (i + 1)) - Φ (W' i)) := by
      rw [hF, hF]
      ring
    rw [e2]
    exact k1
  have tot : |F K - F 0| ≤ K * D := by
    rw [← Finset.sum_range_sub F K]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hF, hF, b0, bK, b0', bK'] at tot
  have e6 : Φ V₁₁ - Φ V₁₀ - Φ V₀₁ + Φ V₀₀ = -((Φ V₁₀ - Φ V₁₁) - (Φ V₀₀ - Φ V₀₁)) := by ring
  rw [e6, abs_neg]
  exact tot

end Chain

/-! ## 2. One short step, read under the law of the cells -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {σ : SiteCell N L T → Measure (Seat → G)} [∀ c, IsProbabilityMeasure (σ c)]

/-- THE MEASURES ON THE CELLS GIVE THE EFFECTIVE WEIGHT: the integral of the density of the tower
over the cells with the measures `σ` is the effective weight at every coarsest field. -/
def Gives (σ : SiteCell N L T → Measure (Seat → G)) (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) : Prop :=
  ∀ V : Link4D (side N L 0) → G,
    ∫ w, siteDensity s β m a V w ∂Measure.pi σ = effWeight s β m a T V

omit [∀ c, IsProbabilityMeasure (σ c)] in
/-- The measures of the cells with a weight for the turns of every site give the effective
weight. -/
theorem gives_cellLaw {s : G → ℝ} (hs : Continuous s) (hs' : ∀ g u, s (g * u * g⁻¹) = s u)
    (β : ℝ) (m a : ℕ → ℝ) {ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → G) → ℝ≥0∞}
    (hψ : ∀ j z, TurnWeight (ψ j z)) :
    Gives (cellLaw ψ : SiteCell N L T → Measure (Seat → G)) s β m a :=
  integral_siteDensity_cellLaw hs hs' β m a hψ

/-- The mean under the law of the cells is linear. -/
theorem siteMean_affine {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (SiteCell N L T → Seat → G) → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (c d : ℝ) :
    siteMean σ s β m a V (fun x ↦ c + d * f x) = c + d * siteMean σ s β m a V f := by
  have hD := continuous_siteDensity (T := T) hs β m a V
  have hp := siteDensity_pos (T := T) hs β m a V
  have hDi : Integrable (fun x : SiteCell N L T → Seat → G ↦ siteDensity s β m a V x)
      (Measure.pi σ) := integrable_cont hD
  have hfi : Integrable (fun x : SiteCell N L T → Seat → G ↦ f x * siteDensity s β m a V x)
      (Measure.pi σ) := by
    refine hDi.mono' (hf.mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (hp x).le)]
    exact mul_le_of_le_one_left (hp x).le (h1 x)
  have h2 : ∀ x : SiteCell N L T → Seat → G, (c + d * f x) * siteDensity s β m a V x =
      c * siteDensity s β m a V x + d * (f x * siteDensity s β m a V x) := fun x ↦ by ring
  have h3 : ∫ x, (c + d * f x) * siteDensity s β m a V x ∂Measure.pi σ =
      c * ∫ x, siteDensity s β m a V x ∂Measure.pi σ +
        d * ∫ x, f x * siteDensity s β m a V x ∂Measure.pi σ := by
    refine (integral_congr_ae (ae_of_all _ h2)).trans ?_
    rw [integral_add (hDi.const_mul c) (hfi.const_mul d), integral_const_mul, integral_const_mul]
  have h4 := (integral_siteDensity_pos (σ := σ) hs β m a V).ne'
  change (∫ x, (c + d * f x) * siteDensity s β m a V x ∂Measure.pi σ) / _ = c + d * (_ / _)
  rw [h3, add_div, mul_div_assoc, mul_div_assoc, div_self h4, mul_one]

/-- Two means of the exponential of a small function, by the means of a function between zero and
one. -/
theorem abs_log_siteMean_sub_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V V' : Link4D (side N L 0) → G) {h : (SiteCell N L T → Seat → G) → ℝ} (hm : Measurable h)
    {η E : ℝ} (hη : 0 < η) (hb : ∀ x, |h x| ≤ η)
    (hE : |siteMean σ s β m a V (fun x ↦ squash η (h x)) -
      siteMean σ s β m a V' (fun x ↦ squash η (h x))| ≤ E) :
    Real.exp (-η) ≤ siteMean σ s β m a V (fun x ↦ Real.exp (h x)) ∧
      |Real.log (siteMean σ s β m a V fun x ↦ Real.exp (h x)) -
        Real.log (siteMean σ s β m a V' fun x ↦ Real.exp (h x))| ≤
          (Real.exp (2 * η) - 1) * E := by
  have hD := squash_width_pos hη
  have hq : Measurable fun x ↦ squash η (h x) :=
    ((Real.measurable_exp.comp hm).sub_const _).div_const _
  have e : ∀ W : Link4D (side N L 0) → G, siteMean σ s β m a W (fun x ↦ Real.exp (h x)) =
      Real.exp (-η) + (Real.exp η - Real.exp (-η)) *
        siteMean σ s β m a W (fun x ↦ squash η (h x)) := by
    intro W
    rw [← siteMean_affine hs β m a W hq (fun x ↦ (squash_mem hη (hb x)).1)
      fun x ↦ (squash_mem hη (hb x)).2]
    exact congrArg (siteMean σ s β m a W) (funext fun x ↦ exp_eq_squash hη (h x))
  have hlow : ∀ W : Link4D (side N L 0) → G,
      Real.exp (-η) ≤ siteMean σ s β m a W (fun x ↦ Real.exp (h x)) := by
    intro W
    rw [e W]
    exact le_add_of_nonneg_right (mul_nonneg hD.le
      (siteMean_nonneg hs β m a W fun x ↦ (squash_mem hη (hb x)).1))
  refine ⟨hlow V, ?_⟩
  have h1 : |siteMean σ s β m a V (fun x ↦ Real.exp (h x)) -
      siteMean σ s β m a V' (fun x ↦ Real.exp (h x))| ≤ (Real.exp η - Real.exp (-η)) * E := by
    have h2 : siteMean σ s β m a V (fun x ↦ Real.exp (h x)) -
        siteMean σ s β m a V' (fun x ↦ Real.exp (h x)) = (Real.exp η - Real.exp (-η)) *
          (siteMean σ s β m a V (fun x ↦ squash η (h x)) -
            siteMean σ s β m a V' (fun x ↦ squash η (h x))) := by
      rw [e V, e V']
      ring
    rw [h2, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left hE hD.le
  refine (abs_log_sub_log_le (Real.exp_pos _) (hlow V) (hlow V') h1).trans (le_of_eq ?_)
  have h3 : Real.exp (2 * η) = Real.exp η * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_iff (Real.exp_pos _).ne', h3]
  linear_combination (-(Real.exp η * E)) * h4

/-- The effective weights of two coarsest fields: their quotient is the mean of the exponential of
the gain under the law of the cells, for all measures on the cells that give the effective weight.
The gain need not stay when the tower is turned. -/
theorem effWeight_change_sites {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    (hσ : Gives σ s β m a) (V V' : Link4D (side N L 0) → G) :
    effWeight s β m a T V' = siteMean σ s β m a V
      (fun w : SiteCell N L T → Seat → G ↦ Real.exp (gain s (a 0) V V' (spread w))) *
        effWeight s β m a T V := by
  rw [← hσ V', ← hσ V]
  unfold siteMean
  rw [div_mul_cancel₀ _ (integral_siteDensity_pos (σ := σ) hs β m a V).ne']
  exact integral_congr_ae (ae_of_all _ fun w ↦ towerDensity_change s β m a hT V V' (spread w))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
/-- If the two coarsest fields differ only at links that start in `A`, the gain reads the cells of
sites and links next to `A`. -/
theorem gain_congr_sites {R : ℕ → ℕ} (hLR : SiteFits L R) (s : G → ℝ) (a₀ : ℝ)
    {A B : Finset (Site4D (side N L 0))} {V V' : Link4D (side N L 0) → G} {s₀ S₀ : ℕ}
    (hV : ∀ ℓ, ℓ.1 ∉ A → V' ℓ = V ℓ) {x x' : SiteCell N L T → Seat → G}
    (h : ∀ c, (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).tow c ≤
      (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).wide 0 → x c = x' c) :
    gain s a₀ V V' (spread x) = gain s a₀ V V' (spread x') := by
  unfold gain stepGain
  refine congrArg (fun r : ℝ ↦ a₀ * r) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  by_cases hℓ : ℓ.1 ∈ A
  · have h2 : place N L 0 ℓ.1 ∈ place N L 0 '' (A : Set (Site4D (side N L 0))) :=
      ⟨ℓ.1, Finset.mem_coe.2 hℓ, rfl⟩
    have h0 : ∀ c ∈ seenBy 0 ℓ.1, spread x c = spread x' c := fun c hc ↦
      congrFun (h (holder c) ((Metric.infDist_le_dist_of_mem h2).trans
        (site_dist_first_le hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
          (Nat.cast_nonneg S₀) (holder_seen hc).2))) (seat c)
    rw [linePull_window h0, linePull_window h0]
  · rw [hV ℓ hℓ, sub_self, sub_self]

/-- What the exchange gives for one short step next to `A`. -/
theorem effWeight_step_sites {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    (ha : 0 < a 0) (hσ : Gives σ s β m a) {R : ℕ → ℕ} (hLR : SiteFits L R)
    {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty) (hAB : ∀ y ∈ A, y ∉ B) {s₀ S₀ : ℕ}
    {ε E : ℝ} (hε : 0 < ε) {V₀ V₁ V₀' V₁' : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁ ℓ = V₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁' ℓ = V₀' ℓ)
    (h0 : ∀ ℓ, ℓ.1 ∉ B → V₀' ℓ = V₀ ℓ) (h2 : ∀ ℓ, ℓ.1 ∉ B → V₁' ℓ = V₁ ℓ)
    (hc : ∀ ℓ, ℓ.1 ∈ A → Close s ε (V₀ ℓ) (V₁ ℓ))
    (hE : ∀ f : (SiteCell N L T → Seat → G) → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ 1) → (∀ x x' : SiteCell N L T → Seat → G,
        (∀ c, (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).tow c ≤
          (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).wide 0 → x c = x' c) → f x = f x') →
      |siteMean σ s β m a V₀ f - siteMean σ s β m a V₀' f| ≤ E) :
    |(Real.log (effWeight s β m a T V₁) - Real.log (effWeight s β m a T V₀)) -
      (Real.log (effWeight s β m a T V₁') - Real.log (effWeight s β m a T V₀'))| ≤
        (Real.exp (2 * (a 0 * (4 * A.card * ε))) - 1) * E := by
  obtain ⟨η, hη⟩ : ∃ η, η = a 0 * (4 * A.card * ε) := ⟨_, rfl⟩
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hA)
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hb : ∀ x : SiteCell N L T → Seat → G, |gain s (a 0) V₀ V₁ (spread x)| ≤ η := fun x ↦ by
    rw [hη]
    exact abs_gain_le ha.le hε.le h1 hc (spread x)
  have hm : Measurable fun x : SiteCell N L T → Seat → G ↦ gain s (a 0) V₀ V₁ (spread x) :=
    (measurable_gain (T := T) hs (a 0) V₀ V₁).comp measurable_spread
  have hq : Measurable fun x : SiteCell N L T → Seat → G ↦
      squash η (gain s (a 0) V₀ V₁ (spread x)) :=
    ((Real.measurable_exp.comp hm).sub_const _).div_const _
  have h3 := hE (fun x ↦ squash η (gain s (a 0) V₀ V₁ (spread x))) hq
    (fun x ↦ (squash_mem hη0 (hb x)).1) (fun x ↦ (squash_mem hη0 (hb x)).2)
    fun x x' h ↦ congrArg (squash η) (gain_congr_sites hLR s (a 0) h1 h)
  have k1 := abs_log_siteMean_sub_le hs β m a V₀ V₀' hm hη0 hb h3
  have k2 := (abs_log_siteMean_sub_le (E := E) hs β m a V₀' V₀ hm hη0 hb
    (by rw [abs_sub_comm]; exact h3)).1
  have hsame : ∀ x : SiteCell N L T → Seat → G,
      gain s (a 0) V₀' V₁' (spread x) = gain s (a 0) V₀ V₁ (spread x) := fun x ↦
    gain_same s (a 0) (fun ℓ hℓ ↦ ⟨h0 ℓ (hAB _ hℓ), h2 ℓ (hAB _ hℓ)⟩)
      (fun ℓ hℓ ↦ ⟨h1 ℓ hℓ, h1' ℓ hℓ⟩) (spread x)
  have e1 : Real.log (effWeight s β m a T V₁) - Real.log (effWeight s β m a T V₀) =
      Real.log (siteMean σ s β m a V₀ fun x : SiteCell N L T → Seat → G ↦
        Real.exp (gain s (a 0) V₀ V₁ (spread x))) := by
    rw [effWeight_change_sites hs β m a hT hσ V₀ V₁,
      Real.log_mul ((Real.exp_pos _).trans_le k1.1).ne' (effWeight_pos hs β m a V₀).ne',
      add_sub_cancel_right]
  have e2 : Real.log (effWeight s β m a T V₁') - Real.log (effWeight s β m a T V₀') =
      Real.log (siteMean σ s β m a V₀' fun x : SiteCell N L T → Seat → G ↦
        Real.exp (gain s (a 0) V₀ V₁ (spread x))) := by
    rw [effWeight_change_sites hs β m a hT hσ V₀' V₁']
    simp only [hsame]
    rw [Real.log_mul ((Real.exp_pos _).trans_le k2).ne' (effWeight_pos hs β m a V₀').ne',
      add_sub_cancel_right]
  rw [e1, e2, ← hη]
  exact k1.2

end Step

/-! ## 3. The effective weight splits across a clean layer, in any gauge -/

section Exchange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- THE FOUR INPUTS OF THE EXCHANGE for two coarsest fields `W` and `W'`, the measures `σ` on the
cells and the clean sets `cl`: the sets are measurable and read the own cell and the steps before
it; at both fields rough places are rare at every outside; and one ball forgets the far field, from
the one to the other and back. -/
structure Inputs (C : Cells (SiteCell N L T)) (σ : SiteCell N L T → Measure (Seat → G))
    (cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)) (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ)
    (W W' : Link4D (side N L 0) → G) (p q : ℕ → ℝ≥0∞) : Prop where
  meas : ∀ c, MeasurableSet (cl c)
  read : ∀ c, ReadOff (X := fun _ : SiteCell N L T ↦ Seat → G) (C.reads c) (cl c)
  rare : RareAt (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (siteWeight s β m a W) q
  rare' : RareAt (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (siteWeight s β m a W') q
  forgets : ForgetsAt (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (siteWeight s β m a W)
    (siteWeight s β m a W') p
  forgets' : ForgetsAt (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (siteWeight s β m a W')
    (siteWeight s β m a W) p

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, WITH THE INPUTS READ
IN ANY GAUGE.** `T` block steps with random frames over Wilson's weight; `effWeight` is the integral
over all finer links and all frames. Four coarsest fields agree off `A` and `B`; off `A` and `B`
they are one field `V₀₀`. For every pair of coarsest fields `W`, `W'` that are `V₀₀` there and
differ from each other only next to `B`, there are probability measures on the cells, one cell for
all frames of a site and one for each link, that give the effective weight, and clean sets with the
four inputs, with numbers of at most `θ i ^ 3` at the step `i`. The measures and the clean sets may
depend on the pair. Then the mixed difference of the logarithm of the effective weight falls
exponentially with the distance of `A` and `B`. -/
theorem effWeight_exchange_sites {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    {R : ℕ → ℕ} (hLR : SiteFits L R) (hT : 0 < T) (ha : 0 < a 0) {c : ℝ} (hc : 0 < c)
    (hpath : ShortPaths s c) {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty)
    {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {s₀ S₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {p q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0}
    (hin : ∀ W W' : Link4D (side N L 0) → G, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (σ : SiteCell N L T → Measure (Seat → G))
        (cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)),
          (∀ c, IsProbabilityMeasure (σ c)) ∧ Gives σ s β m a ∧
            Inputs (siteTower R A B s₀ S₀) σ cl s β m a W W' p q)
    (hp : ∀ i, p i ≤ (θ i : ℝ≥0∞) ^ 3) (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3) (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    {n : ℕ} (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n + 1) * siteStride L R S₀ + siteMargin L R S₀ <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c * A.card) * siteBound R S₀ θ A.card n := by
  have hdis : ∀ y ∈ A, y ∉ B := by
    intro y hy hy'
    have h := hAB y hy' y hy
    rw [dist_self] at h
    have h3 : 0 ≤ (n + 1) * siteStride L R S₀ + siteMargin L R S₀ := by
      unfold siteStride siteMargin
      positivity
    exact absurd h (not_lt.2 h3)
  obtain ⟨E, hE⟩ : ∃ E, E = siteBound R S₀ θ A.card n := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    unfold siteBound
    positivity
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hA)
  obtain ⟨D, hD⟩ : ∃ D, D = a 0 * (4 * A.card * c) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * D⌉₊ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hKD : 2 * D ≤ K := by
    rw [hK]
    push_cast
    linarith [Nat.le_ceil (2 * D)]
  have key := chain_of_short_steps (Φ := fun V ↦ Real.log (effWeight s β m a T V)) hpath hdis h1 h1'
    h2 h2' hK0 (D := 4 * (D / K) * E) fun V₀ V₁ V₀' V₁' k1 k1' k0 k2 kc k3 ↦ by
      obtain ⟨σ, cl, hprob, hσ, hI⟩ := hin V₀ V₀' k3 k0
      have g1 := effWeight_step_sites hs β m a hT ha hσ hLR hA hdis (s₀ := s₀) (S₀ := S₀)
        (div_pos hc hKr) (E := E) k1 k1' k0 k2 kc fun f hfm hf0 hf1 hfr ↦ by
          rw [hE]
          exact site_exchange hs β m a hLR hT hA (fun ℓ hℓ ↦ (k0 ℓ hℓ).symm) hs₀ hS₀ hI.meas hI.read
            hI.rare hI.rare' hI.forgets hI.forgets' hp hq hθ1 hθ hAB hfm hf0 hf1 hfr
      have e1 : a 0 * (4 * A.card * (c / K)) = D / K := by
        rw [hD]
        ring
      rw [e1] at g1
      refine g1.trans (mul_le_mul_of_nonneg_right ?_ hE0)
      have e3 : 0 ≤ D / K := (div_pos hD0 hKr).le
      have e4 : 2 * (D / K) ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_one hKr).2 hKD
      have e5 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * (D / K))
        (abs_le.2 ⟨by linarith, e4⟩))).2
      rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (D / K))] at e5
      linarith
  refine key.trans (le_of_eq ?_)
  have e7 : (K : ℝ) * (D / K) = D := mul_div_cancel₀ D hKr.ne'
  rw [← hE]
  have e8 : (K : ℝ) * (4 * (D / K) * E) = 4 * E * (K * (D / K)) := by ring
  rw [e8, e7, hD]
  ring

end Exchange

end

end Aperanton.EffectiveWeightOfATowerInAnyGauge4D
