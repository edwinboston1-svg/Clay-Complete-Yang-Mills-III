/-
  Probes/UNB/SymanzikPolymerLatticeReblock4D/Probe.lean
  Positive verification probe (`K1`–`K6`) for `Aperanton.SymanzikPolymerLatticeReblock4D`
  (`DOCS/III-LATTICE-SYMANZIK-POLYMER-REBLOCK-CONTRACTION-4D-PREREGISTRATION.md` §3.1 & §4).
-/
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.Probes.UNB.SymanzikPolymerLatticeReblock4D

noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D

/-- Concrete `su(2)` generators `i σ_3` and `i σ_2` with `[A_0, A_1] ≠ 0`. -/
def k1Gen : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![(Complex.I : ℂ), 0; 0, -Complex.I]
  | 1 => !![0, (1 : ℂ); -1, 0]
  | _ => 0

private lemma k1Gen_comm_ne_zero : lieBrack (k1Gen 0) (k1Gen 1) ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [lieBrack, k1Gen, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.zero_apply] at h01
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I

/-- **K1:** Concrete non-abelian constant potential `X(y, ρ) = k1Gen ρ` on `cube4 4` has strictly
    positive non-abelian curvature `0 < curvPlaqQuad4D (latCurv4D 1 X)` AND satisfies
    `curvRectQuad4D = 8 * curvPlaqQuad4D > 0` while `curvOrthogQuad4D = 0`. -/
theorem k1_const_curv_eight_mul_and_orthog_zero :
    let X : Link4D (cube4 4) → Matrix (Fin 2) (Fin 2) ℂ := fun e ↦ k1Gen e.2
    0 < curvPlaqQuad4D (latCurv4D 1 X) ∧
      curvRectQuad4D (latCurv4D 1 X) = 8 * curvPlaqQuad4D (latCurv4D 1 X) ∧
      curvOrthogQuad4D (latCurv4D 1 X) = 0 :=
  latCurv4D_const_eight_mul_and_pos (N := cube4 4) one_ne_zero k1Gen k1Gen_comm_ne_zero

/-- **K2:** Genuine 4D lattice `1` (plaquette) and `1 / 4` (gradient) subdivision identities on
    `cube4 8` vs `cube4 4`. -/
theorem k2_lattice_cube8_cube4_subdivision {d : ℕ}
    (F_c : Site4D (cube4 4) → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    let hNf : ∀ μ : Fin 4, cube4 8 μ = 2 * cube4 4 μ := fun _ ↦ rfl
    (∑ p : Plaquette4D (cube4 8),
        frobNorm (subdivCellCurv4D hNf F_c p.1 p.2.1.1 p.2.1.2) ^ 2) =
      (∑ q : Plaquette4D (cube4 4), frobNorm (F_c q.1 q.2.1.1 q.2.1.2) ^ 2) ∧
    (∑ y : Site4D (cube4 8), ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (subdivCellGrad4D hNf F_c y μν.1.1 μν.1.2) ^ 2) =
      (1 / 4 : ℝ) * ∑ x : Site4D (cube4 4), ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2) ^ 2 :=
  ⟨dyadic_subdiv_plaq_marginal_eq_one (fun _ ↦ rfl) F_c,
   dyadic_subdiv_grad_contraction_eq_quarter (fun _ ↦ rfl) F_c⟩

/-- **K3:** Sharp equality witness `2 * d_c = d_f + 1` at `n = 4, a = 1, b = 2` (`d_c = 1, d_f = 1`)
    together with the sharp `ZMod 6` `{0, 2, 4}` cube-containment counterexample (`SPLR4b`). -/
theorem k3_sharp_span_one_and_zmod6_witness :
    (torusTimeDist 4 (1 / 2) (2 / 2) = 1 ∧ torusTimeDist 8 1 2 = 1) ∧
      (let S₆ : Finset (ZMod 6) := {0, 2, 4}
       (∀ u ∈ S₆, ∀ v ∈ S₆, torusTimeDist 6 u.val v.val ≤ 2) ∧
         ¬ ∃ a₀ : ZMod 6, ∀ u ∈ S₆, ∃ t : Fin 3, u = a₀ + (t.val : ZMod 6)) :=
  ⟨two_mul_torusTimeDist_div2_sharp_witness, shortCoord_not_contained_zmod6⟩

/-- **K4:** Non-assumed `≤ 1 / 2` Banach contraction (`minSpan = 3`) AND volume-normalized
    `sitePolymerNorm_reblock_le_half` (`minSpan = 7`) on `cube4 16 → cube4 8`. -/
theorem k4_unconditional_reblock_norm_cube16_to_cube8
    (K_old : Finset (Site4D (cube4 16)) → ℝ) :
    polymerBanachNorm kappaBanachUV (torusSpan4D (cube4 8))
        (reblockPolymerActivity (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) 3 K_old) ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV (torusSpan4D (cube4 16)) K_old ∧
    sitePolymerNorm kappaBanachUV (cube4 8)
        (reblockPolymerActivity (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) 7 K_old) ≤
      (1 / 2 : ℝ) * sitePolymerNorm kappaBanachUV (cube4 16) K_old :=
  ⟨(polymerBanachNorm_reblock_le_half (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) K_old).2,
   (sitePolymerNorm_reblock_le_half (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) K_old).2⟩

/-- **K5:** Unconditional `DressedUVTube` reblocking step from `cube4 16` to `cube4 8` with zero
    `hreblock` binder! -/
theorem k5_dressedUVTube_cube16_to_cube8
    {β c_rect β' δ_rect : ℝ}
    {K_old : Finset (Site4D (cube4 16)) → ℝ}
    (P : PolymerSystem (Finset (Site4D (cube4 8))))
    (Φ_new : Finset (Site4D (cube4 8)) → ℂ) (k : ℕ)
    (htube : DressedUVTube (torusSpan4D (cube4 16)) 10 1 1 1 β c_rect K_old)
    (hβ'_floor : 10 ≤ β') (hβ'_le : β' ≤ 2 * β) (hδ_rect : |δ_rect| ≤ 1 / β)
    (hKP : ∀ γ₀ : Finset (Site4D (cube4 8)),
      (∑ γ ∈ P.incompat γ₀, ‖Φ_new γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀)
    (hnew_peierls : (∑ γ : Finset (Site4D (cube4 8)), ‖Φ_new γ‖ * Real.exp (P.a γ) *
        Real.exp (kappaBanachUV * (torusSpan4D (cube4 8) γ : ℝ))) ≤
      1 * Real.exp (-(1 * β))) :
    DressedUVTube (torusSpan4D (cube4 8)) 10 1 1 1 β' ((1 / 4 : ℝ) * c_rect + δ_rect)
      (fun γ ↦ reblockPolymerActivity (Nc := cube4 8) (Nf := cube4 16) (fun _ ↦ rfl) 3 K_old γ +
        kpMajorant P Φ_new k γ) :=
  dressedUVTube_lattice_reblock_step (fun _ ↦ rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    P Φ_new k htube hβ'_floor hβ'_le hδ_rect hKP hnew_peierls

/-- **K6 (`SPLR4`):** Exact short-polymer conservation & routing into `localPatchAction4D`
    (`r₀ = 2`) on `cube4 (2 * L_c) → cube4 L_c` (`7 ≤ L_c`, e.g. `L_c = 8`), with zero dropped
    polymers! -/
theorem k6_short_polymer_patch_routing_cube2L_to_cubeL
    {L_c : ℕ} [NeZero L_c] (hL : 7 ≤ L_c)
    {G : Type*} [One G] :
    let _ : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    ∀ (W : Finset (Site4D (cube4 (2 * L_c))) → (Link4D (cube4 L_c) → G) → ℝ),
      (∀ (γ : Finset (Site4D (cube4 (2 * L_c)))) (V₁ V₂ : Link4D (cube4 L_c) → G),
        (coarsePolymerProj (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
          (fun _ ↦ rfl) γ).Nonempty →
        torusSpan4D (cube4 L_c)
          (coarsePolymerProj (Nc := cube4 L_c) (Nf := cube4 (2 * L_c)) (fun _ ↦ rfl) γ) ≤ 2 →
        patchAt4D 2 V₁
            (anchorSite4D 2 (coarsePolymerProj (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
              (fun _ ↦ rfl) γ)) =
          patchAt4D 2 V₂
            (anchorSite4D 2 (coarsePolymerProj (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
              (fun _ ↦ rfl) γ)) →
        W γ V₁ = W γ V₂) →
      (∀ (v : Site4D (cube4 L_c)) (γ : Finset (Site4D (cube4 (2 * L_c))))
          (V : Link4D (cube4 L_c) → G),
        W (equivShiftFinePolymer (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
          (fun _ ↦ rfl) v γ) V =
          W γ (fun e ↦ V (e.1 + v, e.2))) →
      ∀ (V : Link4D (cube4 L_c) → G),
        (∑ γ : Finset (Site4D (cube4 (2 * L_c))), W γ V) =
          W ∅ V +
            localPatchAction4D
              (shortPolymerToPatch4D 2 (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
                (fun _ ↦ rfl) W) V +
            ∑ Γ_c : Finset (Site4D (cube4 L_c)),
              reblockPolymerActivity (Nc := cube4 L_c) (Nf := cube4 (2 * L_c))
                (fun _ ↦ rfl) (2 + 1) (fun γ ↦ W γ V) Γ_c := by
  let _ : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  intro _ W hloc hshift V
  exact shortPolymerToPatch4D_sum_eq (Nc := cube4 L_c) (Nf := cube4 (2 * L_c)) (r₀ := 2)
    (fun _ ↦ hL) (fun _ ↦ rfl) W hloc hshift V

end

end Aperanton.Probes.UNB.SymanzikPolymerLatticeReblock4D
