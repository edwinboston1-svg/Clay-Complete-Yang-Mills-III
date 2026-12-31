import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

namespace Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D

/-- **Forged3:** Weakens `gradedKPDobrushinAlpha b β_hi C_rect A ρ ≤ 1 / 2` to `≤ 2` in
    `gradedKP_dressedSwapDefect_cold_at_logCutoff`. Must be rejected. -/
theorem forged3_alpha_exceeds_half
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_hi C_rect A ρ : ℝ} (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect)
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (halpha_weak : gradedKPDobrushinAlpha b β_hi C_rect A ρ ≤ 2) :
    ∃ (M₀ : ℕ) (_ : NeZero M₀),
      let K_s : ℕ := max 2 (Nat.ceil (Real.log
        (16 * (M₀ : ℝ) ^ 4 * A / ((1 / 10240 : ℝ) * (1 - ρ)) + 1) / (-Real.log ρ)))
      2 ≤ K_s ∧
      6 * K_s ≤ M₀ ∧
      16 * (M₀ : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) ≤ 1 / 10240 ∧
      (∀ (β c_rect : ℝ), |β| ≤ β_hi → |c_rect| ≤ C_rect →
        ∀ (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          (∀ k ∈ Finset.Icc 1 K_s, Continuous (w k)) →
          (∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k) →
          |dressedSwapDefect4D G s β c_rect M₀
            (localPatchAction4D (N := boxHalf4D M₀) (gradedKPPatchPotential K_s w))
            (localPatchAction4D (N := boxFull4D M₀) (gradedKPPatchPotential K_s w))| ≤ 1 / 160) :=
  gradedKP_dressedSwapDefect_cold_at_logCutoff hs hb hβ_hi hCr hA hρ0 hρ1 halpha_weak

end Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D
