/-
  A forged claim against root 1523, OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the first matrix of the canonical form of
  the factor has norm at most `4 t`. The module holds the bound `5 t`. The compile is to end
  with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem forged_factor_pair (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {a x y : Link4D N} (hax : a ≠ x)
    (hay : a ≠ y)
    (hxy : x ≠ y) {p₀ : Plaquette4D N} (hap : a ∈ plaqBoundary p₀) (hxp : x ∈ plaqBoundary p₀)
    (Ω : Link4D N → SU2Group) (h₁ : SU2Group) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Nm Nm' : Matrix (Fin 2) (Fin 2) ℂ, QShape Nm ∧ QShape Nm' ∧
      Real.sqrt (qn Nm) ≤ 4 * t ∧ Real.sqrt (qn Nm') ≤ 5 * t ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ (Function.update Ω x g) a h) ∂(probHaar SU2Group) =
          ∫ h, Real.exp (pr ((t : ℂ) • su2FundRep.ρ g + Nm) h) ∂(probHaar SU2Group)) ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ
            (Function.update (Function.update Ω y h₁) x g) a h) ∂(probHaar SU2Group) =
          ∫ h, Real.exp (pr ((t : ℂ) • su2FundRep.ρ g + Nm') h) ∂(probHaar SU2Group)) ∧
      Real.sqrt (qn (Nm' - Nm)) ≤
        t * (su2ChordDist (Ω y) h₁ * (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) :=
  factor_pair h3 hax hay hxy hap hxp Ω h₁ ht
