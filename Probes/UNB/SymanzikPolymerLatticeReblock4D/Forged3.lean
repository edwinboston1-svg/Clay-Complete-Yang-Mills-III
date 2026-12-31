/-
  Forged3.lean -- Bent threshold check: drops `minSpan` from `3` to `1` in
  `polymerBanachNorm_reblock_le_half` (must fail with `LEAN_RC=1`).
-/
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SymanzikPolymerLatticeReblock4D

theorem forged3_threshold_one
    {L_c : ℕ} [NeZero L_c] [NeZero (2 * L_c)]
    (K_old : Finset (Site4D (cube4 (2 * L_c))) → ℝ) :
    polymerBanachNorm kappaBanachUV (torusSpan4D (cube4 L_c))
      (reblockPolymerActivity (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
        (fun _ ↦ rfl) 1 K_old) ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV (torusSpan4D (cube4 (2 * L_c))) K_old :=
  (polymerBanachNorm_reblock_le_half (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
    (fun _ ↦ rfl) K_old).2
