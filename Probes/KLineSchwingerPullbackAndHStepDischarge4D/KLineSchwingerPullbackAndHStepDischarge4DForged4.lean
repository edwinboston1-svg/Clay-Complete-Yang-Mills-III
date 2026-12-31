import Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

set_option autoImplicit false

namespace Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton
open Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KLineSchwingerPullbackAndHStepDischarge4D
open MeasureTheory

/-- **Forged4 (the smearing error doubled).** `KHSW2a`
(`norm_latticeSchwinger_step_sub_le_of_siteCorr_split`) on `SUNGroup 3` with the bound on the
observable-smearing error bent from `ε_obs` to `2 * ε_obs`, the conclusion left as it is.

The bent statement is false (argued, not compiled).  Take `n = 1`, the fine field `φ_f ≡ 1`, the
coarse field `φ_c ≡ 0`, `mid ≡ 0`, `ε_obs = 1 / 2`, `ε_rg = 0`, and `F` a real positive Schwartz
function.  Then `siteCorr` of the fine side is the expectation of `1`, which is `1`, and
`siteCorr` of the coarse side is `0`; the bent hypothesis reads `|1 - 0| ≤ 2 * (1 / 2)` and
`hrg` reads `|0 - 0| ≤ 0`.  By `latticeSchwinger_apply_siteCorr` the conclusion would read
`∫ F ≤ (1 / 2) * ∫ F`.

Must be rejected, with one type mismatch at the bent hypothesis.

Rewritten 2026-11-28.  The control found beside the module left the hypothesis out and put
`rfl : ε_obs = ε_obs` in its place; that text is in git at `b27fb9bab7`. -/
theorem forged4_smearing_error_doubled_su3
    (β_f β_c : ℝ) (N_f N_c : Fin 4 → ℕ) [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (a_f a_c : ℝ)
    (φ_f : Site4D N_f → (Link4D N_f → SUNGroup 3) → ℝ)
    (φ_c : Site4D N_c → (Link4D N_c → SUNGroup 3) → ℝ)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ)
    (mid : SpacetimeN n → ℝ) {ε_obs ε_rg : ℝ}
    (hobs2 : ∀ x : SpacetimeN n, F x ≠ 0 →
      |siteCorr su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β_f N_f a_f φ_f n x - mid x| ≤ 2 * ε_obs)
    (hrg : ∀ x : SpacetimeN n, F x ≠ 0 →
      |mid x - siteCorr su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β_c N_c a_c φ_c n x| ≤ ε_rg) :
    ‖latticeSchwinger su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f N_f a_f φ_f n F -
      latticeSchwinger su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N_c a_c φ_c n F‖ ≤
      (ε_obs + ε_rg) * ∫ x : SpacetimeN n, ‖F x‖ :=
  norm_latticeSchwinger_step_sub_le_of_siteCorr_split (SUNGroup 3)
    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f β_c N_f N_c a_f a_c φ_f φ_c n F
    mid (ε_obs := ε_obs) (ε_rg := ε_rg) hobs2 hrg

end Aperanton.Probes.KLineSchwingerPullbackAndHStepDischarge4D
