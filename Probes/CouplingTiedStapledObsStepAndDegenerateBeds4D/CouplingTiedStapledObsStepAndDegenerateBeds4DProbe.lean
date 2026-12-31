/-
  CouplingTiedStapledObsProbe.lean -- POSITIVE KNOWN ANSWERS (`K1`–`K3`) AND AXIOM PRINT FOR
  `CouplingTiedStapledObsStepAndDegenerateBeds4D` (Step 2.2.a).
-/
import Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.GradedBridgeReduction4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D

namespace CouplingTiedStapledObsProbe

noncomputable section

/-- **K1:** On `SU2Group`, at `κ = 0` (`0 * β = 0`), the `TV6` tilt covariance vanishes while
    `condFluctExpect - F_c` carries 100% of `ymExpect4D_β(F) - ymExpect4D_b(F_c)`. -/
theorem k1_su2_sharpness_zero_concentration (β b : ℝ)
    (F : (Link4D (fun _ ↦ 4) → SU2Group) → ℝ)
    {F_c : (Link4D (fun _ ↦ 2) → SU2Group) → ℝ} (hFc : Continuous F_c) :
    let s₀ := charPlaq SU2Group su2FundRep
    (∫ t in (0 : ℝ)..1,
      expCov SU2Group (fun V : Link4D (fun _ ↦ 2) → SU2Group ↦ wilsonAction4D s₀ b V + t *
          polymerRem SU2Group (stapledBlockKer SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2) s₀ 0)
            s₀ β b V)
        (condFluctExpect SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2) s₀ 0 β F)
        (polymerRem SU2Group (stapledBlockKer SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2) s₀ 0)
          s₀ β b) = 0) ∧
    ymExpect4D SU2Group s₀ b (fun _ ↦ 2)
        (fun V ↦ condFluctExpect SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2) s₀ 0 β F V - F_c V) =
      ymExpect4D SU2Group s₀ β (fun _ ↦ 4) F - ymExpect4D SU2Group s₀ b (fun _ ↦ 2) F_c :=
  ymExpect4D_sub_coarse_at_zero_sharpness SU2Group (continuous_charPlaq SU2Group su2FundRep)
    β b F hFc

/-- **K2:** For a constant observable `F = const c` and `F_c = const c`, `CTOB2b` holds at every
    `κ, β, b` with `ε_dress = 0` and `ε_cov = 0` (`|ymExpect4D_β(c) - ymExpect4D_b(c)| ≤ 0`). -/
theorem k2_const_observable_zero_remainder (_κ β b c : ℝ) :
    let s₀ := charPlaq SU2Group su2FundRep
    |ymExpect4D SU2Group s₀ β (fun _ ↦ 4) (fun _ ↦ c) -
      ymExpect4D SU2Group s₀ b (fun _ ↦ 2) (fun _ ↦ c)| ≤ 0 + 0 := by
  intro s₀
  have hs := continuous_charPlaq SU2Group su2FundRep
  rw [ymExpect4D_const SU2Group hs β (fun _ ↦ 4) c,
    ymExpect4D_const SU2Group hs b (fun _ ↦ 2) c, sub_self, abs_zero, add_zero]

/-- **K3:** Instantiating `CTOB3c` at `κ = aBlockUV = 8` and `Δ₁ = 0` on `L_c = 1` recovers the
    `256 * β` staggered gap and proves the `1 / (1536 * β)` `Θ(1 / β)` 1-mode mean lower bound
    for every `β > 0`. -/
theorem k3_kappa_eight_staggered_and_oneMode_floor {β : ℝ} (hβ : 0 < β) :
    let B := staggeredTransverseMode 1
    256 * β ≤
      β * (∑ p : Plaquette4D (boxFull4D 1), (linPlaqCurl B p) ^ 2) -
        β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * 1)) aBlockUV B ∧
    1 / (1536 * β) ≤ oneModeQuadMean (256 * β) - oneModeQuadMean (512 * β) := by
  intro B
  have ha8 : aBlockUV = 8 := rfl
  have h := couplingTied_staggered_gap_and_oneMode_bed 1 (κ := aBlockUV) (β := β) (Δ₁ := 0)
    (by rw [ha8]; norm_num) (by rw [ha8]; norm_num) hβ
    (by rw [ha8, abs_zero, mul_zero]; positivity)
  rcases h with ⟨_, hgap, hmode⟩
  rw [ha8] at hgap hmode ⊢
  refine ⟨?_, ?_⟩
  · dsimp only [B]
    norm_num at hgap
    exact hgap
  · have h1 : (512 - 32 * (8 : ℝ)) / (49152 * 8 * β) = 1 / (1536 * β) := by
      field_simp [hβ.ne']
      ring
    have h2 : (32 : ℝ) * 8 * β = 256 * β := by ring
    have h3 : (512 : ℝ) * (β - 0) = 512 * β := by ring
    rw [h1, h2, h3] at hmode
    exact hmode


end

end CouplingTiedStapledObsProbe
