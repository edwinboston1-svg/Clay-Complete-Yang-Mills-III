/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.LatticeSchwingerO4

/-!
# Positive Verification Probe for `Aperanton.CovariantStapledHessianWeld4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` (§3.1).
-/

set_option autoImplicit false

namespace Aperanton.Probes.CovariantStapledHessianWeld4D

open Finset Matrix MeasureTheory
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledHessianWeld4D

/-- **K1:** `SU2Group` (`Nf = cube4 (2 * L_c)`, `Nc = cube4 L_c`) torus Bloch–Walsh Plancherel
    equality and sharp `λ_min = 2` floor on `InCovariantWalshFiber`. -/
theorem k1_su2_plancherel_and_walsh_floor
    {L_c : ℕ} [NeZero L_c] [NeZero (2 * L_c)]
    {X : Link4D (cube4 (2 * L_c)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
    (hfiber : InCovariantWalshFiber su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X) :
    2 * totalLieWalshNormSq su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X =
      2 * (∑ e : Link4D (cube4 (2 * L_c)), frobNorm (X e) ^ 2) ∧
    2 * totalLieWalshNormSq su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X ≤
      ∑ p : Plaquette4D (cube4 (2 * L_c)), frobNorm (linPlaqCurl X p) ^ 2 :=
  covariant_walsh_fiber_curl_ge_two_normSq su2IsCompactConnectedSimpleLieGroup
    (fun _ ↦ rfl) hX hfiber

/-- **K2:** `SU2Group` (`Nf = cube4 (2 * L_c)`, `Nc = cube4 L_c`) curved-background Hessian weld
    binding `stapledBlockKer`, `wilsonBoltzmann4D`, `wilsonAction4D`, and `linkHaar4D`. -/
theorem k2_su2_stapledBlockKer_hessian_weld
    {L_c : ℕ} [NeZero L_c] [NeZero (2 * L_c)]
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (U_bg : Link4D (cube4 (2 * L_c)) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    {X : Link4D (cube4 (2 * L_c)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
    (hfiber : InCovariantWalshFiber su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X)
    {Y : Link4D (cube4 L_c) → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ ℓ, Y ℓ ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
    {F_bg A_bg M₀ : ℝ} (hF : 0 ≤ F_bg) (hA : 0 ≤ A_bg) (hM₀ : 0 ≤ M₀)
    (hA_le1 : A_bg ≤ 1) (hM₀_le : M₀ ≤ 1 / 8)
    (hF_bdd : ∀ q : Plaquette4D (cube4 (2 * L_c)),
      frobNorm ((plaquetteHolonomy4D U_bg q).1.1 - 1) ≤ F_bg)
    (hA_bdd : ∀ e : Link4D (cube4 (2 * L_c)), frobNorm ((U_bg e).1.1 - 1) ≤ A_bg)
    (hX_bdd : ∀ e : Link4D (cube4 (2 * L_c)), frobNorm (X e) ≤ M₀)
    (hY_bdd : ∀ ℓ : Link4D (cube4 L_c), frobNorm (Y ℓ) ≤ M₀) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let U := bgMulExpCarrierRange L U_bg X hX
    (∫ V' : Link4D (cube4 L_c) → carrierRange L,
        stapledBlockKer (carrierRange L) (matrixPlaq L) a U V'
          ∂(linkHaar4D (carrierRange L) (cube4 L_c)) = 1) ∧
    (wilsonBoltzmann4D (matrixPlaq L) β U = Real.exp (wilsonAction4D (matrixPlaq L) β U)) ∧
    (β * totalLieWalshNormSq L (Nc := cube4 L_c) X -
        720 * β * (F_bg + A_bg + M₀) *
          (∑ e : Link4D (cube4 (2 * L_c)), frobNorm (X e) ^ 2) ≤
      (wilsonAction4D (matrixPlaq L) β U_bg - wilsonAction4D (matrixPlaq L) β U) -
        β * wilsonBgLinearDrift L U_bg X) := by
  have h := stapledBlockKer_hessian_walsh_coercive su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 L_c) (Nf := cube4 (2 * L_c)) (fun _ ↦ rfl) hβ ha U_bg hX hfiber hY
    hF hA hM₀ hA_le1 hM₀_le hF_bdd hA_bdd hX_bdd hY_bdd
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **K3:** `192`-path Frobenius variance decomposition and `16`-wire cell identity. -/
theorem k3_192_path_variance_and_cell_decomp
    {L_c : ℕ} (X : Link4D (cube4 (2 * L_c)) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Site4D (cube4 L_c)) (μ : Fin 4) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    linStapledAvg X (x, μ) =
      cellLongWireAvg X (x, μ) +
        (cellFwdTransAvg X x μ - cellFwdTransAvg X (shiftSite4D x μ) μ) ∧
    (1 / 192 : ℝ) *
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          frobNorm (Y - linStapledPath X (x, μ) η σ) ^ 2) =
      frobNorm (Y - linStapledAvg X (x, μ)) ^ 2 +
        (1 / 192 : ℝ) *
          (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (linStapledPath X (x, μ) η σ - linStapledAvg X (x, μ)) ^ 2) :=
  ⟨linStapledAvg_cell_long_trans_decomp X x μ,
   stapled_path_frob_variance_identity X (x, μ) Y⟩

/-- **K4:** Staked Foil Contrast (`a = 0` toron zero-mode outside `InCovariantWalshFiber`):
    for any spatially uniform directional mode `X (y, μ) = M μ`, `linPlaqCurl X p = 0` identically,
    witnessing why `InCovariantWalshFiber` is required for `λ_min = 2` coercivity. -/
theorem k4_toron_zero_mode_foil_contrast
    {L_f : ℕ} (M : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (p : Plaquette4D (cube4 L_f)) :
    linPlaqCurl (fun e : Link4D (cube4 L_f) ↦ M e.2) p = 0 := by
  unfold linPlaqCurl
  abel

end Aperanton.Probes.CovariantStapledHessianWeld4D
