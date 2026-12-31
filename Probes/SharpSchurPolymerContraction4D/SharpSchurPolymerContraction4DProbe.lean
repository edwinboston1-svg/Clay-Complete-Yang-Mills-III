/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Positive Probe for `Aperanton.SharpSchurPolymerContraction4D`

Exercises `K1`–`K4` (`SSPC1`–`SSPC4`) symbolically across `L_c` (`[NeZero L_c]`) and concretely on
`SU(3)` (`SUNGroup 3`) vs `SO(3)` (`SONGroup 3`).
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.SharpSchurPolymerContraction4D

local instance instNeZeroBoxFullSSPCProbe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-- `K1`: Exact Schur matrix `rfl` unification, sharp `ℓ^∞` saddle bound, and `> 10⁴⁰ ×` reduction
    at `aBlockUV` (`SSPC1`). -/
theorem k1_matrix_unification_and_sharp_saddle
    {L_c : ℕ} [NeZero L_c] {r_c : ℝ} (hrc : 0 ≤ r_c)
    {B : Link4D (boxFull4D L_c) → ℝ} (hB : ∀ ℓ, |B ℓ| ≤ r_c)
    (i : Site4D (boxFull4D L_c) × CellNonTreeIdx) :
    let N := boxFull4D L_c
    stapledAvgMat N = cellStapledMat N ∧
    schurCoarseMat N aBlockUV = sharpSchurCoarseMat N aBlockUV ∧
    |schurSaddle N aBlockUV B i| ≤ sharpSchurSaddleSupConst aBlockUV * r_c ∧
    sharpSchurSaddleSupConst aBlockUV < 10 ^ 21 ∧
    10 ^ 40 * sharpSchurSaddleSupConst aBlockUV < schurSaddleSupConst aBlockUV := by
  intro N
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  obtain ⟨hlt, h40⟩ := sharpSchurSaddleSupConst_aBlockUV_lt
  exact ⟨stapledAvgMat_eq_cellStapledMat N,
    schurCoarseMat_eq_sharpSchurCoarseMat N aBlockUV,
    schurSaddle_sharp_sup_le ha hrc hB i, hlt, h40⟩

/-- `K2`: Unconditional one-step `≤ 1 / 2` Banach contraction at `sharpReblockPatchRadius = 417`
    vs legacy `< Real.log 2` failure (`SSPC2`). -/
theorem k2_reblock_half_contract_at_417
    (L_c : ℕ) [NeZero L_c]
    (K_old : Finset (Site4D (boxFull4D (2 * L_c))) → ℝ) :
    let N := boxFull4D L_c
    Real.log 2 ≤ (416 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2) ∧
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D N)
        (reblockPolymerActivity (boxFull4D_double_eq L_c) sharpReblockPatchRadius K_old) ≤
      (1 / 2 : ℝ) * polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (boxFull4D (2 * L_c))) K_old ∧
    (416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < Real.log 2 := by
  obtain ⟨hth, hcon, _, hleg⟩ :=
    sharpNonTree_reblock_banach_half_contract (boxFull4D_double_eq L_c) K_old
  exact ⟨hth, hcon, hleg⟩

/-- `K3`: Sharp Gaussian Schur Möbius Banach & wrapping bounds and `> 10⁴⁰ ×` reduction
    (`SSPC3`). -/
theorem k3_sharp_gaussian_schur_banach_and_wrap
    {L_c : ℕ} [NeZero L_c] {β r_c : ℝ} (hβ : 0 < β) (hrc : 0 ≤ r_c)
    {L_wrap : ℕ} (hLw : 1 ≤ L_wrap)
    {V : Link4D (boxFull4D L_c) → Multiplicative ℝ}
    (hV : ∀ ℓ, |(V ℓ).toAdd| ≤ r_c) :
    let N := boxFull4D L_c
    let W_g := gaussianSchurGroupWeight N aBlockUV β
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D N)
        (fun γ ↦ pinnedMobiusActivity W_g L_wrap γ V) ≤
      sharpGaussianSchurBanachConst aBlockUV * β * r_c ^ 2 ∧
    |extractedWrapRemainder W_g L_wrap V| ≤
      2 * sharpGaussianSchurBanachConst aBlockUV * (Fintype.card (Site4D N) : ℝ) * β * r_c ^ 2 *
        Real.exp (-(sharpNonTreeCTRate aBlockUV / 2) * (L_wrap : ℝ)) ∧
    10 ^ 40 * sharpGaussianSchurBanachConst aBlockUV < gaussianSchurBanachConst aBlockUV := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  obtain ⟨_, hban, hwrap, h40⟩ :=
    gaussianSchur_sharp_pinned_banach_and_wrap_bounds (Nc := boxFull4D L_c) ha hβ hrc hV
  exact ⟨hban L_wrap, hwrap hLw, h40⟩

/-- `K4`: Concrete `SU(3)` (`SUNGroup 3`) `SimplyConnectedSpace` cubic/swap equivalence &
    `SchurUVTargetBall` guard vs `¬ SimplyConnectedSpace (SONGroup 3)` (`SSPC4`). -/
theorem k4_su3_simplyConnected_weld_vs_so3
    {β_target : ℝ}
    (hβt : betaUVFloor (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    let F_su3 := sunFaithfulGaugeCarrier 3 (by decide)
    SimplyConnectedSpace (SUNGroup 3) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (UnboundedCold (cubicDefect (SUNGroup 3) F_su3.rep) ↔
      UnboundedCold (swapDefect4D (SUNGroup 3) F_su3.wilsonPlaq)) := by
  obtain ⟨hsc, hnso3, _, hiff, _, _⟩ :=
    sun_simplyConnected_cubic_and_schurBall_vs_so3 3 (by decide) hβt M₀
  exact ⟨hsc, hnso3, hiff⟩

end Aperanton.SharpSchurPolymerContraction4DProbe
