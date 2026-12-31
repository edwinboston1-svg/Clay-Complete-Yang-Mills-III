/-
  A forged claim against root 1522, CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the two means of the canonical
  star differ by at most the sum over the leaves divided by `1 - ∑ a, (2 k τ a) ^ 3`. The module
  holds the denominator `1 - ∑ a, (2 k τ a) ^ 2`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.KantorovichComparisonOfTwoGibbsWeightsOnAStar4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem forged_canonical_star_kr {k R : ℝ} (hk : 0 ≤ k) (hK : TiltKR k R) {τ : ι → ℝ}
    (hτ0 : ∀ a, 0 ≤ τ a) (hτR : ∑ a, τ a ≤ R) (hγ1 : ∑ a, 2 * k * τ a < 1)
    {N N' : ι → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ a, QShape (N a)) (hN' : ∀ a, QShape (N' a))
    (hleaf : ∀ a, τ a + Real.sqrt (qn (N a)) ≤ R)
    (hleaf' : ∀ a, τ a + Real.sqrt (qn (N' a)) ≤ R)
    {ψ : SU2Group → ℝ} (hψ : Measurable ψ) (hψl : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    |(∫ g, ψ g * starP τ N' g ∂(probHaar SU2Group)) / (∫ g, starP τ N' g ∂(probHaar SU2Group)) -
        (∫ g, ψ g * starP τ N g ∂(probHaar SU2Group)) /
          (∫ g, starP τ N g ∂(probHaar SU2Group))| ≤
      (∑ a, 2 * k * Real.sqrt (qn (N' a - N a)) * (2 * k * τ a)) /
        (1 - ∑ a, (2 * k * τ a) ^ 3) :=
  canonical_star_kr hk hK hτ0 hτR hγ1 hN hN' hleaf hleaf' hψ hψl
