/-
  Forged4.lean -- Bent hypothesis check: replaces `|δ_rect| ≤ C_rect / β` with unscaled
  `|δ_rect| ≤ C_rect` in `dressedUVTube_lattice_reblock_step` (must fail with `LEAN_RC=1`).
-/
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D

theorem forged4_unscaled_rect_gen
    {β c_rect β' δ_rect C_rect : ℝ} (hC : 0 ≤ C_rect)
    {K_old : Finset (Site4D (cube4 16)) → ℝ}
    (P : PolymerSystem (Finset (Site4D (cube4 8))))
    (Φ_new : Finset (Site4D (cube4 8)) → ℂ) (k : ℕ)
    (htube : DressedUVTube (torusSpan4D (cube4 16)) 10 C_rect 1 1 β c_rect K_old)
    (hβ'_floor : 10 ≤ β') (hβ'_le : β' ≤ 2 * β)
    (hδ_bad : |δ_rect| ≤ C_rect)
    (hKP : ∀ γ₀ : Finset (Site4D (cube4 8)),
      (∑ γ ∈ P.incompat γ₀, ‖Φ_new γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀)
    (hnew_peierls : (∑ γ : Finset (Site4D (cube4 8)), ‖Φ_new γ‖ * Real.exp (P.a γ) *
        Real.exp (kappaBanachUV * (torusSpan4D (cube4 8) γ : ℝ))) ≤
      1 * Real.exp (-(1 * β))) :
    DressedUVTube (torusSpan4D (cube4 8)) 10 C_rect 1 1 β' ((1 / 4 : ℝ) * c_rect + δ_rect)
      (fun γ ↦ reblockPolymerActivity (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) 3 K_old γ +
        kpMajorant P Φ_new k γ) :=
  dressedUVTube_lattice_reblock_step (fun _ ↦ rfl)
    (by norm_num) hC (by norm_num) (by norm_num)
    P Φ_new k htube hβ'_floor hβ'_le hδ_bad hKP hnew_peierls
