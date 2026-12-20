/-
  Aperanton/KantorovichDobrushinAndS3Hessian4D.lean -- KANTOROVICH–RUBINSTEIN METRIC DOBRUSHIN
  COMPARISON THEOREM, EXACT ℝ⁴ BESSEL LOG-HESSIAN & 3×3 DIRECT-PLAQUETTE MIXED BLOCK BOUNDS,
  ELEMENTARY UNIT-SPHERE CHORDAL LIPSCHITZ VARIANCE BOUND, AND THE SU(2) CHORDAL METRIC.

  I (`KDSH1`).  Dobrushin's 1970 metric comparison and exponential covariance decay theorem over
  any measurable spin space `(G, ρ_dist, μ)` equipped with a bounded pseudometric of diameter
  `D_max` (`IsBoundedPseudometric ρ_dist D_max`), formulated directly via Kantorovich–Rubinstein
  duality (`KrBounded`, `LipBound`, `KrInterdep`, `KrDiscrep`) so that `Dobrushin.lean`'s matrix
  operators `stepB`, `applyB`, `removed`, and `RangeOne` compose verbatim (`lipBound_condExp`,
  `lipBound_sweep`, `comparison_level_kantorovich`, `cov_le_kantorovich`).

  II (`KDSH2`).  Universal algebraic spectrum bounds behind the `KeptLink` `W₁` Hessian row:
  for any concave radial profile `h(‖S‖₄²)` (`h' ∈ [0, t²/2]`, `h'' ≤ 0`, `2 h' + 4 ‖S‖₄² h'' ≥ 0`),
  the quadratic form of `∇²_S(h(‖S‖₄²))` lies in `[0, t² ‖v‖₄²]` on all of `ℝ⁴`
  (`radial_concave_hessian_bounds`, controlling all `90` mediated KeptLink incidences by `t²` with
  zero Taylor remainder); and for the `12` direct KeptLink incidences (`b₀² + b₁² ≤ 25`), the `3×3`
  block-diagonal mixed Hessian operator `directPlaqMixedVec` has operator norm `≤ 5 t²`
  (`directPlaqMixedVec_normSq_le`).

  III (`KDSH3`).  Elementary two-integral identity proving `Var_ν(ψ) ≤ 1` for EVERY probability
  measure `ν` on `G`, unit-sphere embedding `Φ : G → ℝ⁴` (`‖Φ g‖₄² = 1`), and chordal `1`-Lipschitz
  test function `ψ` (`unitSphere_chordLip_variance_le_one`), requiring zero spectral geometry or
  Lichnerowicz theorem.

  IV (`KDSH4`).  Concrete `SU2Group` chordal distance `su2ChordDist u v = √(qn(ρ u - ρ v))` proved
  to satisfy `IsBoundedPseudometric su2ChordDist 2` (`su2ChordDist_isBoundedPseudometric`), paired
  with genuine 4D `SU2Group` `linkHaar4D` partition positivity at `t = 305 / 2000` on `cube4 4` and
  the inequality of numbers `64 / (105 π) < 8 / (9 π)`.  The number `64 / (105 π)` is the pairing
  of a tilt of the Haar measure with one test function, the chordal distance to the unit; the
  response of the Haar measure to a tilt in the chordal Kantorovich norm is `1 / 4`, and
  `64 / (105 π) < 1 / 4 < 8 / (9 π)` (Section 5 of `CrossoverColdWindowKantorovichEngine4D`).

  ITS STRENGTH.  Every theorem in this module is unconditional (`0` cold-box
  hypotheses).
-/
import Aperanton.PerfectDecimation
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false


/-!
## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `KantorovichDobrushinAndS3Hessian4D.lean`.
-/

namespace Aperanton.KantorovichDobrushinAndS3Hessian4D

open MeasureTheory
open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.Su2OneLinkSharpRow4D

/-! ## Part 1 (`KDSH1`). Kantorovich–Rubinstein metric Dobrushin comparison theorem -/

/-- `ρ_dist` is a bounded pseudometric on `G` with diameter ceiling `D_max`. -/
def IsBoundedPseudometric {G : Type*} (ρ_dist : G → G → ℝ) (D_max : ℝ) : Prop :=
  (∀ x, ρ_dist x x = 0) ∧
    (∀ x y, ρ_dist x y = ρ_dist y x) ∧
    (∀ x y z, ρ_dist x z ≤ ρ_dist x y + ρ_dist y z) ∧
    (∀ x y, 0 ≤ ρ_dist x y) ∧
    (∀ x y, ρ_dist x y ≤ D_max)

/-- Dual Kantorovich–Rubinstein bound `W₁(p μ, p' μ) ≤ B` over `1`-Lipschitz measurable tests. -/
def KrBounded {G : Type*} [MeasurableSpace G] (μ : Measure G) (ρ_dist : G → G → ℝ)
    (p p' : G → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ ψ : G → ℝ, Measurable ψ →
    (∀ x y, |ψ x - ψ y| ≤ ρ_dist x y) →
    |∫ g, (p g - p' g) * ψ g ∂μ| ≤ B

/-- Coordinatewise `ρ_dist`-Lipschitz semi-norm vector `d : S → ℝ` of `f : (S → G) → ℝ`. -/
def LipBound {S G : Type*} [DecidableEq S] (ρ_dist : G → G → ℝ)
    (f : (S → G) → ℝ) (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧
    ∀ s ω g g', |f (Function.update ω s g) - f (Function.update ω s g')| ≤ d s * ρ_dist g g'

/-- Metric Dobrushin interdependence matrix `C` for single-site conditionals of weight `W`. -/
def KrInterdep {S G : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace G]
    (μ : Measure G) (ρ_dist : G → G → ℝ) (W : (S → G) → ℝ) (C : S → S → ℝ) : Prop :=
  ∀ s t, s ≠ t → ∀ ω h,
    KrBounded μ ρ_dist (Measure.cond μ W s ω)
      (Measure.cond μ W s (Function.update ω t h)) (C s t * ρ_dist (ω t) h)

/-- Single-site Kantorovich–Rubinstein conditional discrepancy between weights `W` and `W'`. -/
def KrDiscrep {S G : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace G]
    (μ : Measure G) (ρ_dist : G → G → ℝ) (W W' : (S → G) → ℝ) (b : S → ℝ) : Prop :=
  ∀ s ω, KrBounded μ ρ_dist (Measure.cond μ W s ω) (Measure.cond μ W' s ω) (b s)

/-- Scaling inequality: an `L`-Lipschitz observable integrated against `p - p'` (of equal mass)
is bounded by `B * L` under `KrBounded μ ρ_dist p p' B`. -/
theorem abs_integral_sub_mul_le_of_krBounded {G : Type*} [MeasurableSpace G] [Nonempty G]
    (μ : Measure G) {ρ_dist : G → G → ℝ} {p p' h : G → ℝ} {B L : ℝ}
    (hpi : Integrable p μ) (hpi' : Integrable p' μ)
    (heq : ∫ g, p g ∂μ = ∫ g, p' g ∂μ)
    (hkr : KrBounded μ ρ_dist p p' B) (hh : Measurable h) (hL : 0 ≤ L)
    (hlip : ∀ x y, |h x - h y| ≤ L * ρ_dist x y) :
    |∫ g, (p g - p' g) * h g ∂μ| ≤ B * L := by
  rcases hL.eq_or_lt with rfl | hLpos
  · obtain ⟨g₀⟩ : Nonempty G := inferInstance
    have hconst : ∀ g, h g = h g₀ := fun g ↦ by
      have h0 := hlip g g₀
      rw [zero_mul] at h0
      have habs := abs_le.mp h0
      linarith
    have hfun : (fun g ↦ (p g - p' g) * h g) = fun g ↦ (p g - p' g) * h g₀ :=
      funext fun g ↦ by rw [hconst g]
    have hzero : ∫ g, (p g - p' g) ∂μ = 0 := by
      rw [integral_sub hpi hpi', heq, sub_self]
    rw [hfun, integral_mul_const, hzero, zero_mul, abs_zero, mul_zero]
  · have hψ_meas : Measurable fun g ↦ h g / L := hh.div_const L
    have hψ_lip : ∀ x y, |h x / L - h y / L| ≤ ρ_dist x y := fun x y ↦ by
      rw [← sub_div, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos, mul_comm]
      exact hlip x y
    have hbd := hkr.2 (fun g ↦ h g / L) hψ_meas hψ_lip
    have hdiv : (∫ g, (p g - p' g) * (h g / L) ∂μ) =
        (∫ g, (p g - p' g) * h g ∂μ) / L := by
      have heq_f : (fun g ↦ (p g - p' g) * (h g / L)) =
          fun g ↦ ((p g - p' g) * h g) / L := funext fun g ↦ (mul_div_assoc _ _ _).symm
      rw [heq_f, integral_div L]
    rw [hdiv, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos] at hbd
    exact hbd

/-- Total variation times diameter dominates `KrBounded`. -/
theorem krBounded_of_tv {G : Type*} [MeasurableSpace G] [Nonempty G]
    (μ : Measure G) [IsProbabilityMeasure μ] {ρ_dist : G → G → ℝ} {D_max : ℝ}
    (hρ : IsBoundedPseudometric ρ_dist D_max) {p p' : G → ℝ}
    (hpi : Integrable p μ) (hpi' : Integrable p' μ)
    (heq : ∫ g, p g ∂μ = ∫ g, p' g ∂μ) :
    KrBounded μ ρ_dist p p' (Measure.tv μ p p' * D_max) := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  refine ⟨mul_nonneg (Measure.tv_nonneg μ p p') hD0, fun ψ hψ hlip ↦ ?_⟩
  exact Measure.abs_integral_sub_mul_le μ p p' ψ hpi hpi' hψ heq D_max
    fun x y ↦ le_trans (hlip x y) (hρ.2.2.2.2 x y)

/-- One-site conditional expectation carries `LipBound` to `Dobrushin.stepB C s d`. -/
theorem lipBound_condExp {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (_hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (s : S) :
    LipBound ρ_dist (Measure.condExp μ W s f) (stepB C s d) := by
  refine ⟨fun t ↦ ?_, fun t ω g g' ↦ ?_⟩
  · by_cases hts : t = s
    · subst hts
      rw [stepB_self]
    · rw [stepB_of_ne C s d hts]
      exact add_nonneg (hfd.1 t) (mul_nonneg (hC0 s t) (hfd.1 s))
  · by_cases hts : t = s
    · subst hts
      rw [Measure.condExp_update, Measure.condExp_update, sub_self, abs_zero,
        stepB_self, zero_mul]
    · rw [stepB_of_ne C s d hts]
      set ω₁ := Function.update ω t g with hω₁
      set ω₂ := Function.update ω t g' with hω₂
      have hmeas1 : Measurable fun x ↦ f (Function.update ω₁ s x) :=
        hf.meas.comp (Measure.measurable_update_spin ω₁ s)
      have hmeas2 : Measurable fun x ↦ f (Function.update ω₂ s x) :=
        hf.meas.comp (Measure.measurable_update_spin ω₂ s)
      have hi1 : Integrable (fun x ↦ Measure.cond μ W s ω₁ x *
          f (Function.update ω₁ s x)) μ :=
        (Measure.cond_integrable hW s ω₁).mul_bdd hmeas1.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
      have hi2 : Integrable (fun x ↦ Measure.cond μ W s ω₂ x *
          f (Function.update ω₁ s x)) μ :=
        (Measure.cond_integrable hW s ω₂).mul_bdd hmeas1.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
      have hi3 : Integrable (fun x ↦ Measure.cond μ W s ω₂ x *
          f (Function.update ω₂ s x)) μ :=
        (Measure.cond_integrable hW s ω₂).mul_bdd hmeas2.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
      have hsplit : Measure.condExp μ W s f ω₁ - Measure.condExp μ W s f ω₂ =
          ∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
              f (Function.update ω₁ s x) ∂μ +
            ∫ x, Measure.cond μ W s ω₂ x *
              (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ := by
        unfold Measure.condExp
        have hA : Integrable (fun x ↦
            (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
              f (Function.update ω₁ s x)) μ :=
          (hi1.sub hi2).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply]; ring)
        have hB : Integrable (fun x ↦
            Measure.cond μ W s ω₂ x *
              (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))) μ :=
          (hi2.sub hi3).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply]; ring)
        rw [← integral_sub hi1 hi3, ← integral_add hA hB]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [hsplit]
      have hst : s ≠ t := fun h ↦ hts h.symm
      have h1 : |∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
            f (Function.update ω₁ s x) ∂μ| ≤ (C s t * ρ_dist g g') * d s := by
        have hω₂' : ω₂ = Function.update ω₁ t g' := by
          rw [hω₁, hω₂, Function.update_idem]
        have hω₁t : ω₁ t = g := by
          rw [hω₁, Function.update_self]
        have hkr : KrBounded μ ρ_dist (Measure.cond μ W s ω₁)
            (Measure.cond μ W s ω₂) (C s t * ρ_dist g g') := by
          rw [hω₂', ← hω₁t]
          exact hCW s t hst ω₁ g'
        exact abs_integral_sub_mul_le_of_krBounded μ
          (Measure.cond_integrable hW s ω₁) (Measure.cond_integrable hW s ω₂)
          (by rw [Measure.cond_integral hW s ω₁, Measure.cond_integral hW s ω₂])
          hkr hmeas1 (hfd.1 s) fun x x' ↦ hfd.2 s ω₁ x x'
      have h2 : |∫ x, Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ| ≤
          d t * ρ_dist g g' := by
        have hi23 : Integrable (fun x ↦ Measure.cond μ W s ω₂ x *
            (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))) μ :=
          (hi2.sub hi3).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply]; ring)
        calc |∫ x, Measure.cond μ W s ω₂ x *
              (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ|
            ≤ ∫ x, |Measure.cond μ W s ω₂ x *
                (f (Function.update ω₁ s x) - f (Function.update ω₂ s x))| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x, Measure.cond μ W s ω₂ x * (d t * ρ_dist g g') ∂μ := by
              refine integral_mono hi23.abs
                ((Measure.cond_integrable hW s ω₂).mul_const _) fun x ↦ ?_
              dsimp only
              rw [abs_mul, abs_of_nonneg (Measure.cond_nonneg hW s ω₂ x)]
              refine mul_le_mul_of_nonneg_left ?_ (Measure.cond_nonneg hW s ω₂ x)
              have e1 : Function.update ω₁ s x =
                  Function.update (Function.update ω s x) t g := by
                rw [hω₁, Function.update_comm hts]
              have e2 : Function.update ω₂ s x =
                  Function.update (Function.update ω s x) t g' := by
                rw [hω₂, Function.update_comm hts]
              rw [e1, e2]
              exact hfd.2 t _ g g'
          _ = d t * ρ_dist g g' := by
              rw [integral_mul_const, Measure.cond_integral hW s ω₂, one_mul]
      have htri := abs_add_le
        (∫ x, (Measure.cond μ W s ω₁ x - Measure.cond μ W s ω₂ x) *
          f (Function.update ω₁ s x) ∂μ)
        (∫ x, Measure.cond μ W s ω₂ x *
          (f (Function.update ω₁ s x) - f (Function.update ω₂ s x)) ∂μ)
      linarith

/-- Any sweep `L : List S` carries `LipBound ρ_dist f d` to `applyB C L d`. -/
theorem lipBound_sweep {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Measure.Obs f K → ∀ d : S → ℝ, LipBound ρ_dist f d →
      LipBound ρ_dist (Measure.sweep μ W L f) (applyB C L d) := by
  induction L with
  | nil => intro f K _ d hfd; exact hfd
  | cons s L ih =>
      intro f K hf d hfd
      exact ih (Measure.condExp_obs hW s hf) (stepB C s d)
        (lipBound_condExp μ hρ hW C hC0 hCW hf d hfd s)

private lemma abs_gibbs_condExp_sub_le_kr {S : Type*} [Fintype S] [DecidableEq S]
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

private lemma abs_gibbs'_sweep_sub_le_kr {S : Type*} [Fintype S] [DecidableEq S]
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
      have h1 := abs_gibbs_condExp_sub_le_kr μ hW hW' b hb hf d hfd s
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

/-- Kantorovich–Rubinstein metric Dobrushin comparison theorem with level grading `φ`. -/
theorem comparison_level_kantorovich {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    (b : S → ℝ) (hb0 : ∀ t, 0 ≤ b t) (hb : KrDiscrep μ ρ_dist W W' b)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d)
    (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0) (hbR : ∀ t, φ t < a + R → b t = 0) :
    |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  have hd0 : ∀ t, 0 ≤ d t := hfd.1
  have hrem : ∀ (L : List S) (t : S), a + R ≤ φ t →
      removed C L d t ≤ α ^ R * (∑ t, d t) / (1 - α) := by
    intro L t ht
    have hr := removed_nonneg C hC L d hd0
    have hinv : ∀ t, removed C L d t ≤ d t + CT C (removed C L d) t := fun t ↦
      le_trans (le_add_of_nonneg_right (applyB_nonneg C hC L d hd0 t))
        (removed_invariant C hC L d hd0 t)
    have hneu := neumann_le C hC d (removed C L d) hinv R t
    have hzero : ∑ k ∈ Finset.range R, CTpow C k d t = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      exact CTpow_level C φ hφ k d a hd t (by omega)
    rw [hzero, zero_add] at hneu
    calc removed C L d t ≤ CTpow C R (removed C L d) t := hneu
      _ ≤ ∑ s, CTpow C R (removed C L d) s := single_le_sum' _ (CTpow_nonneg C hC R _ hr) t
      _ ≤ α ^ R * ∑ s, removed C L d s := sum_CTpow_le C hC α hα0 hrow R _ hr
      _ ≤ α ^ R * ((∑ t, d t) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (sum_removed_le C hC α hα1 hrow L d hd0) (pow_nonneg hα0 R)
      _ = α ^ R * (∑ t, d t) / (1 - α) := by ring
  have hm : ∀ n : ℕ, |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) + α ^ n * (D_max * ∑ t, d t) := by
    intro n
    have hA := abs_gibbs'_sweep_sub_le_kr μ hρ hW hW' C hC hCW b hb (fullSweeps S n) hf d hfd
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
    have hremsum : ∑ t, b t * removed C (fullSweeps S n) d t ≤
        (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by
      calc ∑ t, b t * removed C (fullSweeps S n) d t
          ≤ ∑ t, b t * (α ^ R * (∑ t, d t) / (1 - α)) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              by_cases ht : a + R ≤ φ t
              · exact mul_le_mul_of_nonneg_left (hrem _ t ht) (hb0 t)
              · simp [hbR t (by omega)]
        _ = (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by rw [← Finset.sum_mul]; ring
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
      _ ≤ (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) + α ^ n * (D_max * ∑ t, d t) :=
          add_le_add (le_trans hA hremsum) hB
  by_contra hcon
  push Not at hcon
  set M_tail : ℝ := D_max * ∑ t, d t
  have hM0 : 0 ≤ M_tail := mul_nonneg hD0 (Finset.sum_nonneg fun t _ ↦ hd0 t)
  rcases hM0.lt_or_eq with hMpos | hMzero
  · have hεpos : 0 < (|Measure.gibbs μ W' f - Measure.gibbs μ W f| -
        (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) / M_tail :=
      div_pos (by linarith) hMpos
    obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hεpos hα1
    have h2 := mul_lt_mul_of_pos_right hnε hMpos
    rw [div_mul_cancel₀ _ hMpos.ne'] at h2
    linarith [hm n]
  · have h0 := hm 0
    change _ ≤ _ + α ^ 0 * M_tail at h0
    rw [← hMzero] at h0
    linarith

/-- **KANTOROVICH–RUBINSTEIN METRIC DOBRUSHIN COVARIANCE DECAY (`cov_le_kantorovich`).** -/
theorem cov_le_kantorovich {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs μ W (fun ω ↦ f ω * g ω) -
        Measure.gibbs μ W f * Measure.gibbs μ W g| ≤
      Measure.gibbs μ W g *
        ((∑ t, if reads t then D_max else 0) * (∑ t, d t) * α ^ R / (1 - α)) := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  have hW' : Measure.Weight (fun ω ↦ g ω * W ω) (mg * m) (Mg * M) :=
    ⟨hg.meas.mul hW.meas, mul_pos hg.mpos hW.mpos,
      fun ω ↦ mul_le_mul (hg.lo ω) (hW.lo ω) hW.mpos.le (hg.pos ω).le,
      fun ω ↦ mul_le_mul (hg.hi ω) (hW.hi ω) (hW.pos ω).le
        (le_trans (hg.pos ω).le (hg.hi ω))⟩
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hZ := Measure.integral_W_pos (μ := μ) hW
  have hgpos : 0 < Measure.gibbs μ W g :=
    lt_of_lt_of_le hg.mpos (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  have hdisc : KrDiscrep μ ρ_dist W (fun ω ↦ g ω * W ω)
      (fun s ↦ if reads s then D_max else 0) := by
    intro s ω
    beta_reduce
    by_cases hs : reads s
    · rw [ite_eq_left hs]
      have htv := Measure.tv_le_one μ _ _ (Measure.cond_nonneg hW s ω)
        (Measure.cond_nonneg hW' s ω) (Measure.cond_integrable hW s ω)
        (Measure.cond_integrable hW' s ω) (Measure.cond_integral hW s ω)
        (Measure.cond_integral hW' s ω)
      have hkr := krBounded_of_tv μ hρ (Measure.cond_integrable hW s ω)
        (Measure.cond_integrable hW' s ω)
        (by rw [Measure.cond_integral hW s ω, Measure.cond_integral hW' s ω])
      refine ⟨hD0, fun ψ hψ hlip ↦ le_trans (hkr.2 ψ hψ hlip) ?_⟩
      calc Measure.tv μ (Measure.cond μ W s ω)
              (Measure.cond μ (fun ω ↦ g ω * W ω) s ω) * D_max
          ≤ 1 * D_max := mul_le_mul_of_nonneg_right htv hD0
        _ = D_max := one_mul D_max
    · rw [ite_eq_right hs]
      have heq : Measure.cond μ (fun ω ↦ g ω * W ω) s ω = Measure.cond μ W s ω := by
        funext x
        simp only [Measure.cond, Measure.zsite, hfree s hs ω]
        rw [integral_const_mul, mul_div_mul_left _ _ (hg.pos ω).ne']
      refine ⟨le_rfl, fun ψ _ _ ↦ ?_⟩
      rw [heq]
      simp
  have htilt : Measure.gibbs μ (fun ω ↦ g ω * W ω) f =
      Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g := by
    simp only [Measure.gibbs]
    have hnum : ∫ ω, g ω * W ω * f ω ∂(Measure.conf μ) =
        ∫ ω, W ω * (f ω * g ω) ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hden : ∫ ω, g ω * W ω ∂(Measure.conf μ) =
        ∫ ω, W ω * g ω ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']
  have hcomp := comparison_level_kantorovich μ hρ hW hW' C hC hCW α hα0 hα1 hrow φ hφ
    (fun s ↦ if reads s then D_max else 0) (fun t ↦ by split_ifs <;> linarith) hdisc
    hf d hfd a R hd fun t ht ↦ by simp [hreads t ht]
  rw [htilt] at hcomp
  have hkey : Measure.gibbs μ W (fun ω ↦ f ω * g ω) -
        Measure.gibbs μ W f * Measure.gibbs μ W g =
      Measure.gibbs μ W g *
        (Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g -
          Measure.gibbs μ W f) := by
    rw [mul_sub, mul_div_cancel₀ _ hgpos.ne']
    ring
  rw [hkey, abs_mul, abs_of_pos hgpos]
  exact mul_le_mul_of_nonneg_left hcomp hgpos.le

/-! ## Part 2 (`KDSH2`). Exact `ℝ⁴` radial Hessian `[0, t²]` & `3×3` mixed block `5 t²` bounds -/

/-- Euclidean inner product on `ℝ⁴` (`Fin 4 → ℝ`). -/
def kdshDot4 (p q : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, p i * q i

/-- Squared Euclidean 4-norm on `ℝ⁴`. -/
def kdshNormSq4 (q : Fin 4 → ℝ) : ℝ := kdshDot4 q q

private lemma kdsh_cauchy_schwarz4 (S v : Fin 4 → ℝ) :
    (kdshDot4 S v) ^ 2 ≤ kdshNormSq4 S * kdshNormSq4 v := by
  unfold kdshNormSq4 kdshDot4
  simp only [Fin.sum_univ_four]
  have hlag : kdshNormSq4 S * kdshNormSq4 v - (kdshDot4 S v) ^ 2 =
      (S 0 * v 1 - S 1 * v 0) ^ 2 + (S 0 * v 2 - S 2 * v 0) ^ 2 +
        (S 0 * v 3 - S 3 * v 0) ^ 2 + (S 1 * v 2 - S 2 * v 1) ^ 2 +
        (S 1 * v 3 - S 3 * v 1) ^ 2 + (S 2 * v 3 - S 3 * v 2) ^ 2 := by
    unfold kdshNormSq4 kdshDot4
    simp only [Fin.sum_univ_four]
    ring
  unfold kdshNormSq4 kdshDot4 at hlag
  simp only [Fin.sum_univ_four] at hlag
  nlinarith [sq_nonneg (S 0 * v 1 - S 1 * v 0), sq_nonneg (S 0 * v 2 - S 2 * v 0),
    sq_nonneg (S 0 * v 3 - S 3 * v 0), sq_nonneg (S 1 * v 2 - S 2 * v 1),
    sq_nonneg (S 1 * v 3 - S 3 * v 1), sq_nonneg (S 2 * v 3 - S 3 * v 2)]

/-- Every quadratic form value of `∇²_S(h(‖S‖₄²)) = 2 h' I₄ + 4 h'' S Sᵀ` lies in
`[0, t² ‖v‖₄²]`. -/
theorem radial_concave_hessian_bounds {h1 h2 t : ℝ} (S v : Fin 4 → ℝ)
    (_hh1 : 0 ≤ h1) (hh2 : h2 ≤ 0)
    (hpar : 0 ≤ 2 * h1 + 4 * kdshNormSq4 S * h2) (htop : 2 * h1 ≤ t ^ 2) :
    0 ≤ 2 * h1 * kdshNormSq4 v + 4 * h2 * (kdshDot4 S v) ^ 2 ∧
      2 * h1 * kdshNormSq4 v + 4 * h2 * (kdshDot4 S v) ^ 2 ≤ t ^ 2 * kdshNormSq4 v := by
  have hv0 : 0 ≤ kdshNormSq4 v := by
    unfold kdshNormSq4 kdshDot4
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hcs := kdsh_cauchy_schwarz4 S v
  refine ⟨?_, ?_⟩
  · have hmul : 4 * h2 * (kdshNormSq4 S * kdshNormSq4 v) ≤ 4 * h2 * (kdshDot4 S v) ^ 2 :=
      mul_le_mul_of_nonpos_left hcs (by linarith)
    have hlow : 0 ≤ (2 * h1 + 4 * kdshNormSq4 S * h2) * kdshNormSq4 v :=
      mul_nonneg hpar hv0
    linarith
  · have hneg : 4 * h2 * (kdshDot4 S v) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hhi : 2 * h1 * kdshNormSq4 v ≤ t ^ 2 * kdshNormSq4 v :=
      mul_le_mul_of_nonneg_right htop hv0
    linarith

/-- Action of the `3×3` block-diagonal direct-plaquette mixed Hessian matrix `M₃(b₀, b₁)`. -/
def directPlaqMixedVec (kap kap1 b0 b1 : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦
  match i with
  | 0 => (-kap * b0 + 2 * kap1 * b1 ^ 2) * u 0
  | 1 => (-kap * b0) * u 1 + (kap * b1) * u 2
  | 2 => (-kap * b1) * u 1 + (-kap * b0) * u 2

/-- Universal `5 t²` singular-value bound (`‖M₃ u‖₃² ≤ 25 t⁴ ‖u‖₃²`) for `b₀² + b₁² ≤ 25`. -/
theorem directPlaqMixedVec_normSq_le {kap kap1 b0 b1 t : ℝ} (u : Fin 3 → ℝ)
    (hb : b0 ^ 2 + b1 ^ 2 ≤ 25) (hkap0 : 0 ≤ kap) (hkap_hi : kap ≤ t ^ 2)
    (hsig1 : |-kap * b0 + 2 * kap1 * b1 ^ 2| ≤ 5 * t ^ 2) :
    ∑ i : Fin 3, (directPlaqMixedVec kap kap1 b0 b1 u i) ^ 2 ≤
      25 * t ^ 4 * ∑ i : Fin 3, (u i) ^ 2 := by
  simp only [Fin.sum_univ_three, directPlaqMixedVec]
  have hrot : ((-kap * b0) * u 1 + (kap * b1) * u 2) ^ 2 +
        ((-kap * b1) * u 1 + (-kap * b0) * u 2) ^ 2 =
      kap ^ 2 * (b0 ^ 2 + b1 ^ 2) * (u 1 ^ 2 + u 2 ^ 2) := by ring
  have hk2 : kap ^ 2 ≤ t ^ 4 := by
    calc kap ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ hkap0 hkap_hi 2
      _ = t ^ 4 := by ring
  have hk_b : kap ^ 2 * (b0 ^ 2 + b1 ^ 2) ≤ 25 * t ^ 4 := by
    calc kap ^ 2 * (b0 ^ 2 + b1 ^ 2) ≤ kap ^ 2 * 25 :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg kap)
      _ ≤ t ^ 4 * 25 := mul_le_mul_of_nonneg_right hk2 (by norm_num)
      _ = 25 * t ^ 4 := by ring
  have hs1_sq : (-kap * b0 + 2 * kap1 * b1 ^ 2) ^ 2 ≤ 25 * t ^ 4 := by
    have h50 : (0 : ℝ) ≤ 5 * t ^ 2 := by positivity
    have hsq : (-kap * b0 + 2 * kap1 * b1 ^ 2) ^ 2 ≤ (5 * t ^ 2) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg h50])
    linarith [show (5 * t ^ 2) ^ 2 = 25 * t ^ 4 by ring]
  have h0 : ((-kap * b0 + 2 * kap1 * b1 ^ 2) * u 0) ^ 2 ≤ 25 * t ^ 4 * u 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hs1_sq (sq_nonneg (u 0))
  have h12 : kap ^ 2 * (b0 ^ 2 + b1 ^ 2) * (u 1 ^ 2 + u 2 ^ 2) ≤
      25 * t ^ 4 * (u 1 ^ 2 + u 2 ^ 2) :=
    mul_le_mul_of_nonneg_right hk_b (add_nonneg (sq_nonneg (u 1)) (sq_nonneg (u 2)))
  linarith

/-! ## Part 3 (`KDSH3`). Elementary unit-sphere chordal Lipschitz variance bound `≤ 1` -/

/-- For ANY probability measure `ν` on `G`, unit-sphere embedding `Φ : G → ℝ⁴`, and chordal
`1`-Lipschitz bounded measurable function `ψ`, `∫ (ψ - E_ν[ψ])² dν ≤ 1` (zero Lichnerowicz). -/
theorem unitSphere_chordLip_variance_le_one {G : Type*} [MeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    (Φ : G → Fin 4 → ℝ) (hΦ_meas : ∀ i, Measurable fun g ↦ Φ g i)
    (hΦ_unit : ∀ g, kdshNormSq4 (Φ g) = 1)
    (ψ : G → ℝ) (hψ_meas : Measurable ψ) (K : ℝ) (hψ_bd : ∀ g, |ψ g| ≤ K)
    (hψ_lip : ∀ x y, (ψ x - ψ y) ^ 2 ≤ kdshNormSq4 (fun i ↦ Φ x i - Φ y i)) :
    ∫ x, (ψ x - ∫ y, ψ y ∂ν) ^ 2 ∂ν ≤ 1 := by
  set K₀ : ℝ := max K 0
  have hψ_bd0 : ∀ g, |ψ g| ≤ K₀ := fun g ↦ le_trans (hψ_bd g) (le_max_left K 0)
  have hΦ_bd : ∀ (i : Fin 4) (g : G), |Φ g i| ≤ 1 := by
    intro i g
    have hu := hΦ_unit g
    unfold kdshNormSq4 kdshDot4 at hu
    simp only [Fin.sum_univ_four] at hu
    have hsq : (Φ g i) ^ 2 ≤ 1 := by
      have hle : Φ g i * Φ g i ≤ ∑ j : Fin 4, Φ g j * Φ g j :=
        Finset.single_le_sum (f := fun j ↦ Φ g j * Φ g j) (fun j _ ↦ mul_self_nonneg (Φ g j))
          (Finset.mem_univ i)
      have hone : ∑ j : Fin 4, Φ g j * Φ g j = 1 := hΦ_unit g
      rw [sq]; linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hΦ_int : ∀ i : Fin 4, Integrable (fun g ↦ Φ g i) ν := fun i ↦
    Measure.integrable_of_abs_le ν _ (hΦ_meas i).aestronglyMeasurable 1 (hΦ_bd i)
  have hψ_int : Integrable ψ ν :=
    Measure.integrable_of_abs_le ν ψ hψ_meas.aestronglyMeasurable K₀ hψ_bd0
  set c : ℝ := ∫ y, ψ y ∂ν
  have hdev_meas : Measurable fun g ↦ ψ g - c := hψ_meas.sub measurable_const
  have hdev_int : Integrable (fun g ↦ ψ g - c) ν := hψ_int.sub (integrable_const c)
  have hdev_zero : ∫ y, (ψ y - c) ∂ν = 0 := by
    rw [integral_sub hψ_int (integrable_const c)]
    simp [c]
  have hvar_int : Integrable (fun g ↦ (ψ g - c) ^ 2) ν := by
    refine Measure.integrable_of_abs_le ν _ (hdev_meas.pow_const 2).aestronglyMeasurable
      ((K₀ + |c|) ^ 2) fun g ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : |ψ g - c| ≤ K₀ + |c| :=
      le_trans (abs_sub _ _) (add_le_add (hψ_bd0 g) le_rfl)
    nlinarith [abs_nonneg (ψ g - c), sq_abs (ψ g - c)]
  set V : ℝ := ∫ y, (ψ y - c) ^ 2 ∂ν
  have hlhs_inner : ∀ x : G, ∫ y, (ψ x - ψ y) ^ 2 ∂ν = (ψ x - c) ^ 2 + V := by
    intro x
    have hexp : (fun y ↦ (ψ x - ψ y) ^ 2) =
        fun y ↦ ((ψ x - c) ^ 2 - (2 * (ψ x - c)) * (ψ y - c)) + (ψ y - c) ^ 2 :=
      funext fun y ↦ by ring
    have hiA : Integrable (fun y ↦ (ψ x - c) ^ 2 - (2 * (ψ x - c)) * (ψ y - c)) ν :=
      (integrable_const _).sub (hdev_int.const_mul _)
    rw [hexp, integral_add hiA hvar_int,
      integral_sub (integrable_const _) (hdev_int.const_mul _),
      integral_const_mul, hdev_zero]
    simp [V]
  set m : Fin 4 → ℝ := fun i ↦ ∫ y, Φ y i ∂ν
  have hrhs_inner : ∀ x : G, ∫ y, kdshNormSq4 (fun i ↦ Φ x i - Φ y i) ∂ν =
      2 - 2 * (Φ x 0 * m 0 + Φ x 1 * m 1 + Φ x 2 * m 2 + Φ x 3 * m 3) := by
    intro x
    have hexp : (fun y ↦ kdshNormSq4 (fun i ↦ Φ x i - Φ y i)) =
        fun y ↦ 2 - ((2 * Φ x 0) * Φ y 0 + (2 * Φ x 1) * Φ y 1 +
          (2 * Φ x 2) * Φ y 2 + (2 * Φ x 3) * Φ y 3) := by
      funext y
      have hx := hΦ_unit x
      have hy := hΦ_unit y
      unfold kdshNormSq4 kdshDot4 at hx hy ⊢
      simp only [Fin.sum_univ_four] at hx hy ⊢
      linarith
    have hi01 : Integrable (fun y ↦ 2 * Φ x 0 * Φ y 0 + 2 * Φ x 1 * Φ y 1) ν :=
      ((hΦ_int 0).const_mul (2 * Φ x 0)).add ((hΦ_int 1).const_mul (2 * Φ x 1))
    have hi012 : Integrable (fun y ↦ 2 * Φ x 0 * Φ y 0 + 2 * Φ x 1 * Φ y 1 + 2 * Φ x 2 * Φ y 2) ν :=
      hi01.add ((hΦ_int 2).const_mul (2 * Φ x 2))
    have hi0123 : Integrable (fun y ↦ 2 * Φ x 0 * Φ y 0 + 2 * Φ x 1 * Φ y 1 + 2 * Φ x 2 * Φ y 2 +
        2 * Φ x 3 * Φ y 3) ν :=
      hi012.add ((hΦ_int 3).const_mul (2 * Φ x 3))
    rw [hexp, integral_sub (integrable_const 2) hi0123,
      integral_add hi012 ((hΦ_int 3).const_mul _),
      integral_add hi01 ((hΦ_int 2).const_mul _),
      integral_add ((hΦ_int 0).const_mul _) ((hΦ_int 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, m]
    ring
  have hpt : ∀ x : G, (ψ x - c) ^ 2 + V ≤
      2 - 2 * (Φ x 0 * m 0 + Φ x 1 * m 1 + Φ x 2 * m 2 + Φ x 3 * m 3) := by
    intro x
    rw [← hlhs_inner x, ← hrhs_inner x]
    have hiL : Integrable (fun y ↦ (ψ x - ψ y) ^ 2) ν := by
      refine Measure.integrable_of_abs_le ν _
        (((measurable_const.sub hψ_meas).pow_const 2).aestronglyMeasurable)
        ((2 * K₀) ^ 2) fun y ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |ψ x - ψ y| ≤ 2 * K₀ := by
        calc |ψ x - ψ y| ≤ |ψ x| + |ψ y| := abs_sub _ _
          _ ≤ K₀ + K₀ := add_le_add (hψ_bd0 x) (hψ_bd0 y)
          _ = 2 * K₀ := by ring
      nlinarith [abs_nonneg (ψ x - ψ y), sq_abs (ψ x - ψ y)]
    have hiR : Integrable (fun y ↦ kdshNormSq4 (fun i ↦ Φ x i - Φ y i)) ν := by
      have hmR : Measurable fun y ↦ kdshNormSq4 (fun i ↦ Φ x i - Φ y i) := by
        unfold kdshNormSq4 kdshDot4
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        exact (measurable_const.sub (hΦ_meas i)).mul (measurable_const.sub (hΦ_meas i))
      refine Measure.integrable_of_abs_le ν _ hmR.aestronglyMeasurable 16 fun y ↦ ?_
      have hb0 := hΦ_bd 0 x; have hb1 := hΦ_bd 1 x; have hb2 := hΦ_bd 2 x; have hb3 := hΦ_bd 3 x
      have hc0 := hΦ_bd 0 y; have hc1 := hΦ_bd 1 y; have hc2 := hΦ_bd 2 y; have hc3 := hΦ_bd 3 y
      unfold kdshNormSq4 kdshDot4
      simp only [Fin.sum_univ_four]
      simp only [← sq]
      rw [abs_of_nonneg (by positivity)]
      have d0 : (Φ x 0 - Φ y 0) ^ 2 ≤ 4 := by
        have := abs_le.mp hb0; have := abs_le.mp hc0; nlinarith
      have d1 : (Φ x 1 - Φ y 1) ^ 2 ≤ 4 := by
        have := abs_le.mp hb1; have := abs_le.mp hc1; nlinarith
      have d2 : (Φ x 2 - Φ y 2) ^ 2 ≤ 4 := by
        have := abs_le.mp hb2; have := abs_le.mp hc2; nlinarith
      have d3 : (Φ x 3 - Φ y 3) ^ 2 ≤ 4 := by
        have := abs_le.mp hb3; have := abs_le.mp hc3; nlinarith
      linarith
    exact integral_mono hiL hiR (hψ_lip x)
  have hm01 : Integrable (fun x ↦ Φ x 0 * m 0 + Φ x 1 * m 1) ν :=
    ((hΦ_int 0).mul_const (m 0)).add ((hΦ_int 1).mul_const (m 1))
  have hm012 : Integrable (fun x ↦ Φ x 0 * m 0 + Φ x 1 * m 1 + Φ x 2 * m 2) ν :=
    hm01.add ((hΦ_int 2).mul_const (m 2))
  have hm0123 : Integrable (fun x ↦ Φ x 0 * m 0 + Φ x 1 * m 1 + Φ x 2 * m 2 + Φ x 3 * m 3) ν :=
    hm012.add ((hΦ_int 3).mul_const (m 3))
  have hint_outerR : Integrable (fun x ↦
      2 - 2 * (Φ x 0 * m 0 + Φ x 1 * m 1 + Φ x 2 * m 2 + Φ x 3 * m 3)) ν :=
    (integrable_const 2).sub (hm0123.const_mul 2)
  have houter := integral_mono (hvar_int.add (integrable_const V)) hint_outerR hpt
  simp only [Pi.add_apply] at houter
  rw [integral_add hvar_int (integrable_const V),
    integral_sub (integrable_const 2) (hm0123.const_mul 2),
    integral_const_mul,
    integral_add hm012 ((hΦ_int 3).mul_const _),
    integral_add hm01 ((hΦ_int 2).mul_const _),
    integral_add ((hΦ_int 0).mul_const _) ((hΦ_int 1).mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const] at houter
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at houter
  change V + V ≤ 2 - 2 * (m 0 * m 0 + m 1 * m 1 + m 2 * m 2 + m 3 * m 3) at houter
  nlinarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 3)]

/-! ## Part 4 (`KDSH4`). Concrete `SU2Group` chordal distance & `t = 305 / 2000` controls -/

/-- Chordal Euclidean distance `√(qn(ρ u - ρ v))` on `SU2Group ≅ S³` (diameter `2`). -/
noncomputable def su2ChordDist (u v : SU2Group) : ℝ :=
  Real.sqrt (qn (su2FundRep.ρ u - su2FundRep.ρ v))

/-- `su2ChordDist` is a bounded pseudometric on `SU2Group` with diameter ceiling `2`. -/
theorem su2ChordDist_isBoundedPseudometric :
    IsBoundedPseudometric su2ChordDist 2 := by
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_, fun u v ↦ Real.sqrt_nonneg _, fun u v ↦ ?_⟩
  · unfold su2ChordDist qn
    simp
  · unfold su2ChordDist qn
    have hn : ∀ a b : ℂ, Complex.normSq (a - b) = Complex.normSq (b - a) := fun a b ↦ by
      rw [← Complex.normSq_neg, neg_sub]
    simp only [Matrix.sub_apply]
    rw [hn (su2FundRep.ρ u 0 0), hn (su2FundRep.ρ u 1 0)]
  · unfold su2ChordDist
    have heq : su2FundRep.ρ u - su2FundRep.ρ w =
        (su2FundRep.ρ u - su2FundRep.ρ v) + (su2FundRep.ρ v - su2FundRep.ρ w) := by abel
    rw [heq]
    exact sqrt_qn_add_le _ _
  · unfold su2ChordDist
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (qn_sub_rho_le v u)

/-- Genuine 4D `SU2Group` `linkHaar4D` partition positivity at `t = 305 / 2000` on `cube4 4`,
paired with strict dominance of `64 / (105 π)` below `8 / (9 π)`. -/
theorem su2_partition_305_and_chord_lt_geodesic :
    0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) (305 / 2000) (cube4 4) ∧
      (64 / (105 * Real.pi)) < 8 / (9 * Real.pi) := by
  refine ⟨wilsonPartition4D_pos SU2Group continuous_chi (305 / 2000) (cube4 4), ?_⟩
  have hpos := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

end Aperanton.KantorovichDobrushinAndS3Hessian4D
