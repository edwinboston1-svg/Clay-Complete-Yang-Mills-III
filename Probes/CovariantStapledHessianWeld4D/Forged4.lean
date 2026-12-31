/-
  Forged4.lean -- Bent claim check: omits background curvature subtraction
  `- 720 * β * (F_bg + A_bg + M₀) * ...` in `stapledBlockKer_hessian_walsh_coercive`
  (must fail with `LEAN_RC=1`).
-/
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false

open BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledHessianWeld4D

theorem forged4_omit_bg_curvature_subtraction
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
    β * totalLieWalshNormSq L (Nc := cube4 L_c) X ≤
      (wilsonAction4D (matrixPlaq L) β U_bg - wilsonAction4D (matrixPlaq L) β U) -
        β * wilsonBgLinearDrift L U_bg X :=
  (stapledBlockKer_hessian_walsh_coercive su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 L_c) (Nf := cube4 (2 * L_c)) (fun _ ↦ rfl) hβ ha U_bg hX hfiber hY
    hF hA hM₀ hA_le1 hM₀_le hF_bdd hA_bdd hX_bdd hY_bdd).2.2.1
