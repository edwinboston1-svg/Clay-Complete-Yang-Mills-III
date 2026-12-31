/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Negative Forgery 1 for `Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D`

Refuses weakened `linkHaar4D` `L¹` increment hypothesis (`2 * C_lf` where `C_lf` is required).
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged1

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

local instance instNeZeroBoxFullFCBMForged1 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroDyadicGridFCBMForged1 (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid N₀ k μ) := instNeZeroDyadicGridFCBMForged1 N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid N₀ k μ))⟩

local instance instNeZeroDyadicSeqFCBMForged1 (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicTorusSeq N₀ k μ) :=
  instNeZeroDyadicGridFCBMForged1 N₀

theorem forged1_weakened_linkHaar_l1_step
    {L_c : ℕ} [NeZero L_c]
    (m : ℕ) {δ_max C_lf γ_lf β_floor : ℝ}
    (hδ : 0 ≤ δ_max) (hClf : 0 ≤ C_lf) (hγ : 0 < γ_lf)
    (K_step ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq (boxFull4D L_c) s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ,
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq (boxFull4D L_c) s)) (ΔK s) ≤ δ_max)
    (R_step E_step : ∀ s : ℕ, (Link4D (dyadicTorusSeq (boxFull4D L_c) s) → SUNGroup 3) → ℝ)
    (hR_top : ∫ U, |R_step m U| ∂(linkHaar4D (SUNGroup 3)
      (dyadicTorusSeq (boxFull4D L_c) m)) = 0)
    (hR_step : ∀ s : ℕ, s < m →
      ∫ V, |R_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)) ≤
        ∫ U, |R_step (s + 1) U| ∂(linkHaar4D (SUNGroup 3)
          (dyadicTorusSeq (boxFull4D L_c) (s + 1))) +
          ∫ V, |E_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)))
    (hE_l1_bad : ∀ s : ℕ, s < m →
      ∫ V, |E_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)) ≤
        2 * C_lf * Real.exp (-γ_lf * ((s : ℝ) + β_floor))) :
    ∫ V, |R_step 0 V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D L_c)) ≤
      C_lf * Real.exp (-γ_lf * β_floor) / (1 - Real.exp (-γ_lf)) :=
  (faithful_multiscale_polymer_and_l1_flow_bound (SUNGroup 3) (N₀ := boxFull4D L_c)
    m (β_floor := β_floor) hδ hClf hγ K_step ΔK hK_top hstep_pt hΔ_bd
    R_step E_step hR_top hR_step hE_l1_bad).2

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged1
