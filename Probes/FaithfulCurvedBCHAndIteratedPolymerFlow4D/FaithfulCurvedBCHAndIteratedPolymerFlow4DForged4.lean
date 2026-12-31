/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Negative Forgery 4 for `Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D`

Refuses claiming `≤ δ_max` (omitting factor `2`) from `iterated_reblock_banach_le_two_sup`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged4

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

local instance instNeZeroBoxFullFCBMForged4 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroDyadicGridFCBMForged4 (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid N₀ k μ) := instNeZeroDyadicGridFCBMForged4 N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid N₀ k μ))⟩

local instance instNeZeroDyadicSeqFCBMForged4 (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicTorusSeq N₀ k μ) :=
  instNeZeroDyadicGridFCBMForged4 N₀

theorem forged4_missing_factor_two_banach
    {L_c : ℕ} [NeZero L_c] (m : ℕ) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (K_step ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq (boxFull4D L_c) s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ,
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq (boxFull4D L_c) s)) (ΔK s) ≤ δ_max) :
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
      (torusSpan4D (boxFull4D L_c)) (K_step 0) ≤ δ_max :=
  iterated_reblock_banach_le_two_sup (N₀ := boxFull4D L_c) m hδ K_step ΔK hK_top hstep_pt hΔ_bd

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged4
