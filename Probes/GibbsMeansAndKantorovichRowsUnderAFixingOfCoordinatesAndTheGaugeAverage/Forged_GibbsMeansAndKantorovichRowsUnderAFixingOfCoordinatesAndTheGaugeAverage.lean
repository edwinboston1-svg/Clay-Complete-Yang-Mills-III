/-
  A forged claim against root 1578,
  GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that the covariance bound in the fixed gauge holds with
  the rows over the free coordinates at most one. The module holds the hypothesis that those
  rows are at most `α`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at
  the argument `hrow`.
-/
import Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_cov_le_kantorovich_fixOn {T : Type*} (src tgt : S → T)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e' ∧ own e ≠ tgt e')
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (hWinv : ∀ (γ : T → G) (u : S → G), W (act src tgt γ u) = W u)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep (probHaar G) ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ s, s ∉ A → ∑ t, (if t ∈ A then 0 else C s t) ≤ 1)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (hfinv : ∀ (γ : T → G) (u : S → G), f (act src tgt γ u) = f u)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hginv : ∀ (γ : T → G) (u : S → G), g (act src tgt γ u) = g u)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs (probHaar G) W (fun ω ↦ f ω * g ω) -
        Measure.gibbs (probHaar G) W f * Measure.gibbs (probHaar G) W g| ≤
      Measure.gibbs (probHaar G) W g *
        ((∑ t, if reads t then D_max else 0) * (∑ t, d t) * α ^ R / (1 - α)) :=
  cov_le_kantorovich_fixOn src tgt own rank A hown hord hρ hW hWinv C hC hCW α hα0 hα1 hrow φ hφ hf
      hfinv d hfd a R hd hg hginv reads hfree hreads
