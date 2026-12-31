/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Negative Forgery 4 for `Aperanton.SharpSchurPolymerContraction4D`

Refuses `0 ≤ a` (`a = 0` toron zero modes) in `gaussianSchur_sharp_pinned_banach_and_wrap_bounds`.
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D

local instance instNeZeroBoxFullSSPCForged4 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged4_zero_sharpness_banach
    {L_c : ℕ} [NeZero L_c] {a β r_c : ℝ}
    (ha_bad : 0 ≤ a) (hβ : 0 < β) (hrc : 0 ≤ r_c)
    {V : Link4D (boxFull4D L_c) → Multiplicative ℝ}
    (hV : ∀ ℓ, |(V ℓ).toAdd| ≤ r_c) (L_wrap : ℕ) :
    polymerBanachNorm (sharpNonTreeCTRate a / 2) (torusSpan4D (boxFull4D L_c))
        (fun γ ↦ pinnedMobiusActivity
          (gaussianSchurGroupWeight (boxFull4D L_c) a β) L_wrap γ V) ≤
      sharpGaussianSchurBanachConst a * β * r_c ^ 2 :=
  (gaussianSchur_sharp_pinned_banach_and_wrap_bounds
    (Nc := boxFull4D L_c) ha_bad hβ hrc hV).2.1 L_wrap

end Aperanton.SharpSchurPolymerContraction4DForged4
