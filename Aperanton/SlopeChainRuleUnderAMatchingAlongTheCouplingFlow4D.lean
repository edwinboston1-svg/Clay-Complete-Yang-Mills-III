/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectSlope4D

/-!
# The chain rule of the slope under a matching along the flow of the coupling
(`Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D`, `SCR1` to `SCR6`)

If the swap defect on the side `N` at the coupling `b` is the swap defect on the side `L` at the
coupling `S^[k] b` plus an error, near a coupling `β`, then its slope at `β` is the slope on the
side `L` at `S^[k] β` times the derivative of the `k`-fold step map plus the derivative of the
error. The derivative of the `k`-fold step map is the product of the one-step derivatives along
the orbit, and a product of factors within `ε_j` of `1` is between `1 - Σ ε_j` and
`exp (Σ ε_j)`.

## What it binds

`swapDefect4D`, `defectSlope`, `hasDerivAt_swapDefect4D`.

## What it proves

1. **`SCR1` (`hasDerivAt_iterate_prod`).** If the step map `S` has the derivative `S'` at the
   points `S^[j] β`, `j < k`, of the orbit, then `S^[k]` has at `β` the derivative
   `∏_{j<k} S' (S^[j] β)`.
2. **`SCR2` (`abs_prod_le_exp_sum`, `one_sub_sum_le_prod`).** If `|d_j - 1| ≤ ε_j`:
   `|∏ d_j| ≤ exp (Σ ε_j)`, and with `0 ≤ ε_j ≤ 1`, `1 - Σ ε_j ≤ ∏ d_j`.
3. **`SCR3` (`hasDerivAt_of_matching`).** THE CHAIN RULE: if `A_N = A_L ∘ T + err` near `β`,
   then `A_N' (β) = A_L' (T β) · T' (β) + err' (β)`.
4. **`SCR4` (`abs_deriv_le_of_matching`).** With `|A_L' (T β)| ≤ C`, `|T' (β)| ≤ Λ`,
   `|err' (β)| ≤ ε`: the derivative of `A_N` at `β` is at most `C Λ + ε` in absolute value.
5. **`SCR5` (`abs_deriv_le_of_matching_along_flow`).** With `T = S^[k]` and
   `|S' (S^[j] β) - 1| ≤ ε_j`, `Σ_{j<k} ε_j ≤ E`: at most `C exp E + ε`.
6. **`SCR6` (`abs_defectSlope_le_of_matching_along_flow`).** THE SLOPE OF THE SWAP DEFECT UNDER A
   MATCHING: if near `β > 0` the swap defect on the side `N` is the swap defect on the side `L`
   at `S^[k] b` plus `err b`, with `S^[k] β > 0`, then
   `|slope_N (β)| ≤ C exp E + ε` where `C` bounds the slope on the side `L` at `S^[k] β`.

## Its strength

`SCR1` to `SCR5` are statements on functions of one real variable with no hypothesis beyond the
ones named. In `SCR6` the matching with its error, the derivative of the error, the one-step
derivatives and the bound of the base slope are hypotheses; none is derived here. The count read
from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys

noncomputable section

/-- **`SCR1` (`hasDerivAt_iterate_prod`).** The derivative of the `k`-fold step map is the
    product of the one-step derivatives along the orbit. -/
theorem hasDerivAt_iterate_prod {S S' : ℝ → ℝ} (β : ℝ) :
    ∀ k : ℕ, (∀ j < k, HasDerivAt S (S' (S^[j] β)) (S^[j] β)) →
      HasDerivAt (S^[k]) (∏ j ∈ Finset.range k, S' (S^[j] β)) β
  | 0, _ => by
    rw [Function.iterate_zero, Finset.range_zero, Finset.prod_empty]
    exact hasDerivAt_id β
  | k + 1, h => by
    have ih := hasDerivAt_iterate_prod (S := S) (S' := S') β k
      (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    have hc := hk.comp β ih
    have e1 : S^[k + 1] = S ∘ S^[k] := Function.iterate_succ' S k
    have e2 : ∏ j ∈ Finset.range (k + 1), S' (S^[j] β) =
        S' (S^[k] β) * ∏ j ∈ Finset.range k, S' (S^[j] β) := by
      rw [Finset.prod_range_succ, mul_comm]
    rw [e1, e2]
    exact hc

/-- **`SCR2` (`abs_prod_le_exp_sum`).** A product of factors within `ε_j` of `1` is at most
    `exp (Σ ε_j)` in absolute value. -/
theorem abs_prod_le_exp_sum {ι : Type*} (s : Finset ι) (d ε : ι → ℝ)
    (h : ∀ j ∈ s, |d j - 1| ≤ ε j) : |∏ j ∈ s, d j| ≤ Real.exp (∑ j ∈ s, ε j) := by
  rw [Finset.abs_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j hj ↦ ?_)
  have h0 := abs_sub_abs_le_abs_sub (d j) 1
  rw [abs_one] at h0
  have h1 : |d j| ≤ 1 + ε j := by linarith [h j hj]
  exact h1.trans (by linarith [Real.add_one_le_exp (ε j)])

/-- **`SCR2` (`one_sub_sum_le_prod`).** A product of factors within `ε_j` of `1`, with
    `0 ≤ ε_j ≤ 1`, is at least `1 - Σ ε_j`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (d ε : ι → ℝ)
    (hε0 : ∀ j ∈ s, 0 ≤ ε j) (hε1 : ∀ j ∈ s, ε j ≤ 1) (h : ∀ j ∈ s, |d j - 1| ≤ ε j) :
    1 - ∑ j ∈ s, ε j ≤ ∏ j ∈ s, d j := by
  classical
  have key : ∀ t : Finset ι, t ⊆ s → 1 - ∑ j ∈ t, ε j ≤ ∏ j ∈ t, (1 - ε j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hts
      have hat : a ∈ s := hts (Finset.mem_insert_self a t)
      have htt : t ⊆ s := fun x hx ↦ hts (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 := ih htt
      have hsum0 : 0 ≤ ∑ j ∈ t, ε j := Finset.sum_nonneg (fun j hj ↦ hε0 j (htt hj))
      have h2 : (1 - ε a) * (1 - ∑ j ∈ t, ε j) ≤ (1 - ε a) * ∏ j ∈ t, (1 - ε j) :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hε1 a hat))
      nlinarith [h2, mul_nonneg (hε0 a hat) hsum0]
  refine (key s (Finset.Subset.refl s)).trans
    (Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hε1 j hj)) (fun j hj ↦ ?_))
  linarith [(abs_le.mp (h j hj)).1]

/-- **`SCR3` (`hasDerivAt_of_matching`).** THE CHAIN RULE of a matched function. -/
theorem hasDerivAt_of_matching {A_N A_L T err : ℝ → ℝ} {β T' σ e' : ℝ}
    (hmatch : A_N =ᶠ[𝓝 β] fun b ↦ A_L (T b) + err b)
    (hT : HasDerivAt T T' β) (hA : HasDerivAt A_L σ (T β)) (herr : HasDerivAt err e' β) :
    HasDerivAt A_N (σ * T' + e') β := by
  have h : HasDerivAt (fun b ↦ A_L (T b) + err b) (σ * T' + e') β := (hA.comp β hT).add herr
  exact h.congr_of_eventuallyEq hmatch

/-- **`SCR4` (`abs_deriv_le_of_matching`).** The bound of the derivative of a matched
    function. -/
theorem abs_deriv_le_of_matching {A_N A_L T err : ℝ → ℝ} {β T' σ e' s_N Λ C ε : ℝ}
    (hmatch : A_N =ᶠ[𝓝 β] fun b ↦ A_L (T b) + err b)
    (hT : HasDerivAt T T' β) (hA : HasDerivAt A_L σ (T β)) (herr : HasDerivAt err e' β)
    (hN : HasDerivAt A_N s_N β) (hΛ : |T'| ≤ Λ) (hC : |σ| ≤ C) (hε : |e'| ≤ ε) :
    |s_N| ≤ C * Λ + ε := by
  have heq : s_N = σ * T' + e' := hN.unique (hasDerivAt_of_matching hmatch hT hA herr)
  have h1 : |σ * T'| ≤ C * Λ := by
    rw [abs_mul]
    exact mul_le_mul hC hΛ (abs_nonneg _) (le_trans (abs_nonneg _) hC)
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp hε
  rw [heq, abs_le]
  constructor <;> linarith

/-- **`SCR5` (`abs_deriv_le_of_matching_along_flow`).** The bound of the derivative of a
    function matched along the `k`-fold step map. -/
theorem abs_deriv_le_of_matching_along_flow {A_N A_L S S' err : ℝ → ℝ} {β : ℝ} (k : ℕ)
    (ε : ℕ → ℝ) {σ e' s_N E C ε_err : ℝ}
    (hS : ∀ j < k, HasDerivAt S (S' (S^[j] β)) (S^[j] β))
    (hmatch : A_N =ᶠ[𝓝 β] fun b ↦ A_L (S^[k] b) + err b)
    (hA : HasDerivAt A_L σ (S^[k] β)) (herr : HasDerivAt err e' β)
    (hN : HasDerivAt A_N s_N β)
    (hstep : ∀ j ∈ Finset.range k, |S' (S^[j] β) - 1| ≤ ε j)
    (hE : ∑ j ∈ Finset.range k, ε j ≤ E) (hC : |σ| ≤ C) (hε : |e'| ≤ ε_err) :
    |s_N| ≤ C * Real.exp E + ε_err := by
  have hT := hasDerivAt_iterate_prod (S := S) (S' := S') β k hS
  have hΛ : |∏ j ∈ Finset.range k, S' (S^[j] β)| ≤ Real.exp E :=
    (abs_prod_le_exp_sum (Finset.range k) (fun j ↦ S' (S^[j] β)) ε hstep).trans
      (Real.exp_le_exp.mpr hE)
  exact abs_deriv_le_of_matching hmatch hT hA herr hN hΛ hC hε

/-- **`SCR6` (`abs_defectSlope_le_of_matching_along_flow`).** THE SLOPE OF THE SWAP DEFECT UNDER
    A MATCHING ALONG THE FLOW OF THE COUPLING. -/
theorem abs_defectSlope_le_of_matching_along_flow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {N L : ℕ} (hN : 0 < N) (hL : 0 < L) {S S' err : ℝ → ℝ} (k : ℕ) (ε : ℕ → ℝ)
    {e' E C ε_err : ℝ}
    (hS : ∀ j < k, HasDerivAt S (S' (S^[j] β)) (S^[j] β)) (hpos : 0 < S^[k] β)
    (hmatch : (fun b : ℝ ↦ swapDefect4D G s b N) =ᶠ[𝓝 β]
      fun b ↦ swapDefect4D G s (S^[k] b) L + err b)
    (herr : HasDerivAt err e' β)
    (hstep : ∀ j ∈ Finset.range k, |S' (S^[j] β) - 1| ≤ ε j)
    (hE : ∑ j ∈ Finset.range k, ε j ≤ E)
    (hC : |defectSlope s (S^[k] β) L| ≤ C) (hε : |e'| ≤ ε_err) :
    |defectSlope s β N| ≤ C * Real.exp E + ε_err :=
  abs_deriv_le_of_matching_along_flow (A_N := fun b : ℝ ↦ swapDefect4D G s b N)
    (A_L := fun b : ℝ ↦ swapDefect4D G s b L) k ε hS hmatch
    (hasDerivAt_swapDefect4D hs hpos hL) herr (hasDerivAt_swapDefect4D hs hβ hN) hstep hE hC hε

end

end Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D
