/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiMapSecondMomentTwist4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiMapSecondMomentTwist4D

/-! Positive probe exercising `MMTW1`–`MMTW4` on `2^4`, `2^3 x 4`, and elongated slabs. -/

section PositiveProbe

example {ρ W_diag : ℝ} (hρ : 0 < ρ) (hWd : W_diag ≤ 21)
    (hquad : 1 ≤ (1 - 1 / (200 : ℝ)) * ρ ^ 2 + (W_diag / (200 : ℝ)) * ρ) :
    (9 / 10 : ℝ) ≤ ρ :=
  multiMap_beats_singleMap_jensen_benchmark hρ hWd hquad

example (β : ℝ) :
    let N : Fin 4 → ℕ := fun _ ↦ 2
    let s := charPlaq (SUNGroup 2) (sunFundRep 2)
    let ρ : ℝ := stack01TwistRatio4D (SUNGroup 2) s β N
    let W_diag : ℝ := stack01DiagWeight4D (SUNGroup 2) s β N
    1 ≤ (1 - 1 / ((2 * 2 : ℕ) : ℝ)) * ρ ^ 2 + (W_diag / ((2 * 2 : ℕ) : ℝ)) * ρ :=
  ((su2_4d_disjointStack_twistRatio_quadratic β).1 (fun _ ↦ 2)).2.2.1

example (β : ℝ) :
    let N : Fin 4 → ℕ := ![2, 2, 2, 4]
    let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> exact ⟨by decide⟩
    let s := charPlaq (SUNGroup 2) (sunFundRep 2)
    let ρ : ℝ := stack01TwistRatio4D (SUNGroup 2) s β N
    let W_diag : ℝ := stack01DiagWeight4D (SUNGroup 2) s β N
    2 / (W_diag / ((2 * 2 : ℕ) : ℝ) +
      Real.sqrt ((W_diag / ((2 * 2 : ℕ) : ℝ)) ^ 2 + 4 * (1 - 1 / ((2 * 2 : ℕ) : ℝ)))) ≤ ρ := by
  let N : Fin 4 → ℕ := ![2, 2, 2, 4]
  let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> exact ⟨by decide⟩
  exact ((su2_4d_disjointStack_twistRatio_quadratic β).1 N).2.2.2

example (β : ℝ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (N₀ N₁ : ℕ) [NeZero N₀] [NeZero N₁], M₀ ≤ N₀ * N₁ →
      let N : Fin 4 → ℕ := ![N₀, N₁, 2, 2]
      let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> dsimp [N] <;> infer_instance
      1 - (1 / 100 : ℝ) ≤
        stack01TwistRatio4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N :=
  (su2_4d_disjointStack_twistRatio_quadratic β).2 2 2 (by norm_num)

example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S₀ S_tw S_w : (Link4D N → SUNGroup 2) → ℝ}
    (hS₀ : Continuous S₀) (hStw : Continuous S_tw) (hSw : Continuous S_w) (δ : ℝ) :
    let Z : ℝ → ℝ := fun t ↦ ∫ U, Real.exp (S₀ U + t * S_w U) ∂(linkHaar4D (SUNGroup 2) N)
    let Z_tw : ℝ → ℝ := fun t ↦ ∫ U, Real.exp (S_tw U + t * S_w U) ∂(linkHaar4D (SUNGroup 2) N)
    let E_w : ℝ := (∫ U, Real.exp (S₀ U + δ * S_w U) * S_w U ∂(linkHaar4D (SUNGroup 2) N)) / Z δ
    let E_tw : ℝ :=
      (∫ U, Real.exp (S_tw U + δ * S_w U) * S_w U ∂(linkHaar4D (SUNGroup 2) N)) / Z_tw δ
    HasDerivAt (fun t ↦ Real.log (Z_tw t / Z t)) (E_tw - E_w) δ :=
  wallStiffenedTwistRatio_hasDerivAt (SUNGroup 2) hS₀ hStw hSw δ

end PositiveProbe
