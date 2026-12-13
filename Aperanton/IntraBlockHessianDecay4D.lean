/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.GradedBridgeReduction4D

/-!
# The intra-block Hessian's off-diagonal bound, Gaussian moments and variance inequalities
(`Aperanton.IntraBlockHessianDecay4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, rows `HD1`
to `HD9` of its section 14.4, with the two restatements of its section 21. It holds the 35
declarations of the two draft files of that section that were in no library file.

## What this file holds

This file holds a cyclic coordinate distance `cyclicCoordDist` and the cell distance
`cellInfDist`; the range-one locality of `nonTreeHessMat`, its off-diagonal row and column bound
`nonTreeOffDiagCap`, the rate `nonTreeCTRate` and the exponential decay of the entries of
`(β • nonTreeHessMat Nc a)⁻¹` in `cellInfDist`; the zero mode of `nonTreeHessMat Nc 0`; the
constants at `a = 1` with the doubled-cover log-determinant bound for `SU2Group` and
`E8CompactGroup`; two theorems that bound `swapDefect4D` and give `StapledStepBound` from
decompositions taken as hypotheses; the cube `SmallCube I r`, the Gaussian mass outside it, the
generating function and the two-point function of a Gaussian on `I → ℝ`, and that two-point
function for `β • nonTreeHessMat Nc a`; and variance inequalities on an interval and under two
comparable weights.

## What this file does not prove

* Rows `HD1` to `HD7` are statements about a matrix, about Lebesgue integrals on `I → ℝ` and on
  an interval, and about numbers. None of them is a statement about the lattice measure, and
  nothing in this file applies the Gaussian statements or the variance inequalities to it.
* `concrete_nonTree_smallField_and_peierls_swapDefect_le` (`HD8`) TAKES two identities as
  hypotheses: for the half box and for the full box, the logarithm of the integral of the
  small-field block weight against the lattice measure equals `-(dim / 2)` times the logarithm of
  a determinant, plus a part that doubles exactly between the boxes, plus a remainder with
  `|long_h| ≤ 8 L_c⁴ C_rem exp (-κ L_c)` and `|long_f| ≤ 16 L_c⁴ C_rem exp (-κ L_c)`. It does not
  prove them. Numbers that satisfy them exist for any values of the two logarithms (doubling
  parts zero, `κ = 0`, `C_rem` large), and the bound then carries the term `32 L_c⁴ C_rem`. So
  the theorem bounds no defect by itself: it says how small the defect is once the remainder of
  the block integral is shown small, and that remainder is open.
* `stapledStepBound_of_concrete_nonTreeHess_decomp` (`HD9`) TAKES a decomposition as hypothesis:
  the remainder of the stapled block kernel as a volume term, the Gaussian log-determinant, a sum
  of shift-covariant local terms and a term bounded by `ε_wind`, with the tilted expectations of
  the local term in the two boxes within `ε_loc`. It proves none of this. The hypotheses hold
  with the local term zero and a large `ε_wind`, so the theorem bounds no step by itself.
* `(UNB)` and the four-dimensional continuum gap are not proved, and nothing here shortens them.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PerturbativeUVDriftCone4D (lieDimOf)

noncomputable section

/-! ## Private copies of private lemmas of `IntraBlockFibreWeld4D` -/

private lemma shiftSite4D_blockSite4D_cell_hd {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) (shiftCellSite x ξ ν) (shiftCellParity ξ ν) := by
  funext ρ
  by_cases hρ : ρ = ν
  · subst hρ
    cases hξ : ξ ρ
    · simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, blockSite4D, dblSite4D,
        fineOffset, boolStep]
    · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
          blockSite4D (Nf := Nf) y η ρ =
            ((2 * (y ρ).val + boolStep (η ρ) : ℕ) : ZMod (Nf ρ)) := by
        intro y η
        simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
      simp only [shiftCellSite, shiftCellParity, hξ, Bool.cond_true, Bool.not_true,
        shiftSite4D, Function.update_self]
      rw [hL, hL]
      simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
      let s : ℕ := (x ρ).val + 1
      have hval_add : (x ρ + 1).val = s % Nc ρ := by
        rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
        · have hx10 : (x ρ + 1).val = 0 := by
            have := ZMod.val_lt (x ρ + 1); omega
          rw [hx10, h1, Nat.mod_one]
        · have hgt1 : 1 < Nc ρ := by
            have := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ)); omega
          have : Fact (1 < Nc ρ) := ⟨hgt1⟩
          rw [ZMod.val_add, ZMod.val_one]
      rw [hval_add]
      have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
      have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (x ρ).val + 2 := by
        rw [hNf ρ]
        have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
            2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
        rw [h2, hdiv]
        dsimp [s]; ring
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hcast ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
  · cases hξ : ξ ν <;>
      simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, hρ, blockSite4D, dblSite4D,
        fineOffset]

private lemma cellVal_linear_hd {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal φ x ξ ρ = ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellVal (Pi.single i 1) x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (x, ⟨(ξ, ρ), h⟩)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [h]

private lemma cellPlaqCurl_eq_sum_coeff_hd {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    cellPlaqCurl φ x ξ pq.1.1 pq.1.2 =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellPlaqCoeff Nc x ξ pq i := by
  unfold cellPlaqCoeff cellPlaqCurl
  rw [cellVal_linear_hd φ x ξ pq.1.1,
    cellVal_linear_hd φ (shiftCellSite x ξ pq.1.1) (shiftCellParity ξ pq.1.1) pq.1.2,
    cellVal_linear_hd φ (shiftCellSite x ξ pq.1.2) (shiftCellParity ξ pq.1.2) pq.1.1,
    cellVal_linear_hd φ x ξ pq.1.2]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma cellVal_single_eq_zero_of_site_ne_hd {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    {i : Site4D Nc × CellNonTreeIdx} {y : Site4D Nc} (hne : y ≠ i.1)
    (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (Pi.single i 1) y ξ ρ = 0 := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · rw [dite_eq_left h, Pi.single_eq_of_ne (fun heq ↦ hne (congrArg Prod.fst heq))]
  · rw [dite_eq_right h]

private lemma shiftCellSite_mem_pair_hd {Nc : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftCellSite x ξ ν = x ∨ shiftCellSite x ξ ν = shiftSite4D x ν := by
  cases h : ξ ν <;> simp [shiftCellSite, h]

private lemma cellPlaqCoeff_eq_zero_unless_hd {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (i : Site4D Nc × CellNonTreeIdx)
    (hx : i.1 ≠ x) (hμ : i.1 ≠ shiftSite4D x pq.1.1) (hν : i.1 ≠ shiftSite4D x pq.1.2) :
    cellPlaqCoeff Nc x ξ pq i = 0 := by
  have hm1 : shiftCellSite x ξ pq.1.1 ≠ i.1 := by
    rcases shiftCellSite_mem_pair_hd x ξ pq.1.1 with h | h <;> (rw [h]; symm; assumption)
  have hm2 : shiftCellSite x ξ pq.1.2 ≠ i.1 := by
    rcases shiftCellSite_mem_pair_hd x ξ pq.1.2 with h | h <;> (rw [h]; symm; assumption)
  unfold cellPlaqCoeff cellPlaqCurl
  rw [cellVal_single_eq_zero_of_site_ne_hd hx.symm,
    cellVal_single_eq_zero_of_site_ne_hd hm1,
    cellVal_single_eq_zero_of_site_ne_hd hm2,
    cellVal_single_eq_zero_of_site_ne_hd hx.symm]
  ring

private lemma cellFwdTrans_single_eq_zero_of_ne_hd {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    {i : Site4D Nc × CellNonTreeIdx} {y : Site4D Nc} (hne : y ≠ i.1)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans (Pi.single i 1) y η σ = 0 := by
  have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
      (bif b then cellVal (Pi.single i 1) y ζ ν else 0) = 0 := by
    intro b ζ ν
    cases b
    · rfl
    · exact cellVal_single_eq_zero_of_site_ne_hd hne ζ ν
  unfold cellFwdTrans
  rw [hc, hc, hc, hc]
  ring

private lemma cellStapledCoeff_eq_zero_unless_hd {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (μ : Fin 4) (i : Site4D Nc × CellNonTreeIdx)
    (hx : i.1 ≠ x) (hμ : i.1 ≠ shiftSite4D x μ) :
    cellStapledCoeff Nc x μ i = 0 := by
  unfold cellStapledCoeff cellStapledAvg
  suffices hs : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      cellStapledPath (Pi.single i 1) (x, μ) η σ) = 0 by
    rw [hs, mul_zero]
  refine Finset.sum_eq_zero fun η _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  unfold cellStapledPath
  rw [cellFwdTrans_single_eq_zero_of_ne_hd hx.symm,
    cellFwdTrans_single_eq_zero_of_ne_hd hμ.symm,
    cellVal_single_eq_zero_of_site_ne_hd hx.symm,
    cellVal_single_eq_zero_of_site_ne_hd hx.symm]
  ring

private lemma site_offset_zero_one_of_three_hd {Nc : Fin 4 → ℕ}
    {z x : Site4D Nc} {μ₁ μ₂ : Fin 4}
    (hz : z = x ∨ z = shiftSite4D x μ₁ ∨ z = shiftSite4D x μ₂) :
    ∃ u : Fin 4 → ℤ, (∀ ρ, u ρ = 0 ∨ u ρ = 1) ∧ z = fun ρ ↦ x ρ + (u ρ : ZMod (Nc ρ)) := by
  have hshift_eq : ∀ (y : Site4D Nc) (μ : Fin 4),
      shiftSite4D y μ = fun ρ ↦ y ρ + if ρ = μ then 1 else 0 := by
    intro y μ; funext ρ
    by_cases h : ρ = μ
    · subst h
      simp [shiftSite4D]
    · simp [shiftSite4D, h]
  rcases hz with rfl | rfl | rfl
  · exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by funext ρ; simp⟩
  · refine ⟨fun ρ ↦ if ρ = μ₁ then 1 else 0, fun ρ ↦ by by_cases h : ρ = μ₁ <;> simp [h], ?_⟩
    rw [hshift_eq]; funext ρ
    by_cases h : ρ = μ₁ <;> simp [h]
  · refine ⟨fun ρ ↦ if ρ = μ₂ then 1 else 0, fun ρ ↦ by by_cases h : ρ = μ₂ <;> simp [h], ?_⟩
    rw [hshift_eq]; funext ρ
    by_cases h : ρ = μ₂ <;> simp [h]

private lemma exists_nnOffset_of_nonTreeCellTerm_ne_zero_hd
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} {x : Site4D Nc}
    {i j : Site4D Nc × CellNonTreeIdx}
    (hne : nonTreeCellTerm Nc a x i j ≠ 0) :
    ∃ δ ∈ nnBoxOffsets4D, j.1 = fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ)) := by
  by_contra hnone
  apply hne
  unfold nonTreeCellTerm
  have hp0 : (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      cellPlaqCoeff Nc x ξ pq i * cellPlaqCoeff Nc x ξ pq j) = 0 := by
    refine Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun pq _ ↦ ?_
    by_cases hi : i.1 = x ∨ i.1 = shiftSite4D x pq.1.1 ∨ i.1 = shiftSite4D x pq.1.2
    · by_cases hj : j.1 = x ∨ j.1 = shiftSite4D x pq.1.1 ∨ j.1 = shiftSite4D x pq.1.2
      · exfalso
        obtain ⟨ui, hui01, hi_eq⟩ := site_offset_zero_one_of_three_hd hi
        obtain ⟨uj, huj01, hj_eq⟩ := site_offset_zero_one_of_three_hd hj
        refine hnone ⟨fun ρ ↦ uj ρ - ui ρ, ?_, ?_⟩
        · rw [nnBoxOffsets4D, Fintype.mem_piFinset]
          intro ρ
          simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hui01 ρ with h1 | h1 <;> rcases huj01 ρ with h2 | h2 <;> omega
        · funext ρ; rw [hi_eq, hj_eq]; push_cast; ring
      · rcases not_or.mp hj with ⟨hj1, hj23⟩
        rcases not_or.mp hj23 with ⟨hj2, hj3⟩
        rw [cellPlaqCoeff_eq_zero_unless_hd x ξ pq j hj1 hj2 hj3, mul_zero]
    · rcases not_or.mp hi with ⟨hi1, hi23⟩
      rcases not_or.mp hi23 with ⟨hi2, hi3⟩
      rw [cellPlaqCoeff_eq_zero_unless_hd x ξ pq i hi1 hi2 hi3, zero_mul]
  have hs0 : (∑ μ : Fin 4, cellStapledCoeff Nc x μ i * cellStapledCoeff Nc x μ j) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hi : i.1 = x ∨ i.1 = shiftSite4D x μ
    · by_cases hj : j.1 = x ∨ j.1 = shiftSite4D x μ
      · exfalso
        have hi3 : i.1 = x ∨ i.1 = shiftSite4D x μ ∨ i.1 = shiftSite4D x μ :=
          hi.imp_right Or.inl
        have hj3 : j.1 = x ∨ j.1 = shiftSite4D x μ ∨ j.1 = shiftSite4D x μ :=
          hj.imp_right Or.inl
        obtain ⟨ui, hui01, hi_eq⟩ := site_offset_zero_one_of_three_hd hi3
        obtain ⟨uj, huj01, hj_eq⟩ := site_offset_zero_one_of_three_hd hj3
        refine hnone ⟨fun ρ ↦ uj ρ - ui ρ, ?_, ?_⟩
        · rw [nnBoxOffsets4D, Fintype.mem_piFinset]
          intro ρ
          simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hui01 ρ with h1 | h1 <;> rcases huj01 ρ with h2 | h2 <;> omega
        · funext ρ; rw [hi_eq, hj_eq]; push_cast; ring
      · rcases not_or.mp hj with ⟨hj1, hj2⟩
        rw [cellStapledCoeff_eq_zero_unless_hd x μ j hj1 hj2, mul_zero]
    · rcases not_or.mp hi with ⟨hi1, hi2⟩
      rw [cellStapledCoeff_eq_zero_unless_hd x μ i hi1 hi2, zero_mul]
  rw [hp0, hs0, mul_zero, add_zero]

private lemma nonTreeHessMat_eq_zero_unless_nnOffset_hd
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    {i j : Site4D Nc × CellNonTreeIdx}
    (hne : nonTreeHessMat Nc a i j ≠ 0) :
    ∃ δ ∈ nnBoxOffsets4D, j.1 = fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ)) := by
  unfold nonTreeHessMat at hne
  simp only [Matrix.of_apply] at hne
  obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact exists_nnOffset_of_nonTreeCellTerm_ne_zero_hd hx_ne

/-! ## The condition-step lemma and the cyclic distance -/

private lemma condStepSite_blockSite4D_false {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν b) := by
  cases b
  · simp only [condStepSite, Bool.cond_false]
    have hu : Function.update ζ ν false = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
    rw [hu]
  · simp only [condStepSite, Bool.cond_true]
    rw [shiftSite4D_blockSite4D_cell_hd hNf x ζ ν]
    simp [shiftCellSite, shiftCellParity, hζ]

/-- One-dimensional cyclic coordinate distance on `ZMod n` (`min |a - b| (n - |a - b|)`). -/
def cyclicCoordDist (n a b : ℕ) : ℕ :=
  min (Nat.dist a b) (n - Nat.dist a b)

/-- Cyclic `l^infty` coarse-cell pseudometric on `Site4D Nc × CellNonTreeIdx`. -/
def cellInfDist (Nc : Fin 4 → ℕ) (i j : Site4D Nc × CellNonTreeIdx) : ℝ :=
  ((Finset.univ.sup fun μ : Fin 4 ↦ cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val : ℕ) : ℝ)

private lemma cyclicCoordDist_self (n a : ℕ) : cyclicCoordDist n a a = 0 := by
  unfold cyclicCoordDist
  rw [Nat.dist_self]
  exact min_eq_left (Nat.zero_le _)

private lemma cyclicCoordDist_symm (n a b : ℕ) :
    cyclicCoordDist n a b = cyclicCoordDist n b a := by
  unfold cyclicCoordDist; rw [Nat.dist_comm]

private lemma cyclicCoordDist_triangle {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    cyclicCoordDist n a c ≤ cyclicCoordDist n a b + cyclicCoordDist n b c := by
  simp only [cyclicCoordDist, Nat.dist, min_def]
  split_ifs <;> omega

theorem cellInfDist_pseudometric {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    (∀ i : Site4D Nc × CellNonTreeIdx, cellInfDist Nc i i = 0) ∧
    (∀ i j : Site4D Nc × CellNonTreeIdx, cellInfDist Nc i j = cellInfDist Nc j i) ∧
    (∀ i j k : Site4D Nc × CellNonTreeIdx,
      cellInfDist Nc i k ≤ cellInfDist Nc i j + cellInfDist Nc j k) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · unfold cellInfDist
    have h0 : (Finset.univ.sup fun μ : Fin 4 ↦
        cyclicCoordDist (Nc μ) (i.1 μ).val (i.1 μ).val) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ (cyclicCoordDist_self _ _).le)
    rw [h0, Nat.cast_zero]
  · unfold cellInfDist
    exact congrArg (fun n : ℕ ↦ (n : ℝ))
      (Finset.sup_congr rfl fun μ _ ↦ cyclicCoordDist_symm _ _ _)
  · unfold cellInfDist
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (Finset.sup_le fun μ _ ↦ by
      have h1 : cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val ≤
          Finset.univ.sup fun ρ : Fin 4 ↦ cyclicCoordDist (Nc ρ) (i.1 ρ).val (j.1 ρ).val :=
        Finset.le_sup (f := fun ρ : Fin 4 ↦ cyclicCoordDist (Nc ρ) (i.1 ρ).val (j.1 ρ).val)
          (Finset.mem_univ μ)
      have h2 : cyclicCoordDist (Nc μ) (j.1 μ).val (k.1 μ).val ≤
          Finset.univ.sup fun ρ : Fin 4 ↦ cyclicCoordDist (Nc ρ) (j.1 ρ).val (k.1 ρ).val :=
        Finset.le_sup (f := fun ρ : Fin 4 ↦ cyclicCoordDist (Nc ρ) (j.1 ρ).val (k.1 ρ).val)
          (Finset.mem_univ μ)
      exact (cyclicCoordDist_triangle (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)).trans
        (Nat.add_le_add h1 h2))

private lemma cyclicCoordDist_add_nnStep_le_one {n : ℕ} [NeZero n] (u : ZMod n)
    {s : ℤ} (hs : s ∈ nnStepSet) :
    cyclicCoordDist n u.val (u + (s : ZMod n)).val ≤ 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hplus1 : ∀ v : ZMod n, cyclicCoordDist n v.val (v + 1).val ≤ 1 := fun v ↦ by
    have hv_lt : v.val < n := ZMod.val_lt v
    rcases eq_or_ne n 1 with rfl | hne1
    · have hv0 : v.val = 0 := by omega
      have hv10 : (v + 1).val = 0 := by have := ZMod.val_lt (v + 1); omega
      rw [hv0, hv10, cyclicCoordDist_self]
      exact Nat.zero_le 1
    · have : Fact (1 < n) := ⟨by omega⟩
      by_cases hlast : v.val + 1 = n
      · have hval : (v + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one, hlast, Nat.mod_self]
        rw [hval]
        simp only [cyclicCoordDist, Nat.dist, min_def]
        split_ifs <;> omega
      · have hval : (v + 1).val = v.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
        rw [hval]
        simp only [cyclicCoordDist, Nat.dist, min_def]
        split_ifs <;> omega
  simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · have hsub : u + ((-1 : ℤ) : ZMod n) = u - 1 := by
      rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
    rw [hsub, cyclicCoordDist_symm]
    have h1 := hplus1 (u - 1)
    rwa [sub_add_cancel u 1] at h1
  · rw [Int.cast_zero, add_zero, cyclicCoordDist_self]
    exact Nat.zero_le 1
  · rw [Int.cast_one]
    exact hplus1 u

private lemma card_nnBoxOffsets4D : nnBoxOffsets4D.card = 81 := by
  unfold nnBoxOffsets4D
  rw [Fintype.card_piFinset]
  have h3 : nnStepSet.card = 3 := by decide
  rw [Finset.prod_const, h3]
  norm_num

/-! ## The entry bound, the off-diagonal cap and the decay of the inverse -/

private lemma quadFormMat_eq_dotProduct_mulVec {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold quadFormMat
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma bilin_single_hd {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (i j : I) (s t : ℝ) :
    ∑ p : I, ∑ r : I, (Pi.single i s : I → ℝ) p * H p r * (Pi.single j t : I → ℝ) r =
      s * t * H i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      ring
    · intro r _ hr
      rw [Pi.single_eq_of_ne hr, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro p _ hp
    simp only [Pi.single_eq_of_ne hp, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma quadFormMat_single_hd {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (i : I) (s : ℝ) :
    quadFormMat H (Pi.single i s) = s ^ 2 * H i i := by
  unfold quadFormMat
  rw [bilin_single_hd]
  ring

private lemma quadFormMat_single_add_hd {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (i j : I) (s t : ℝ) :
    quadFormMat H (Pi.single i s + Pi.single j t) =
      s ^ 2 * H i i + s * t * H i j + t * s * H j i + t ^ 2 * H j j := by
  unfold quadFormMat
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, bilin_single_hd]
  ring

private lemma sum_sq_single_hd {I : Type*} [Fintype I] [DecidableEq I] (i : I) (s : ℝ) :
    ∑ k : I, ((Pi.single i s : I → ℝ) k) ^ 2 = s ^ 2 := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_pow two_ne_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma sum_sq_single_add_hd {I : Type*} [Fintype I] [DecidableEq I] {i j : I}
    (hij : i ≠ j) (s t : ℝ) :
    ∑ k : I, ((Pi.single i s + Pi.single j t : I → ℝ) k) ^ 2 = s ^ 2 + t ^ 2 := by
  have h : ∀ k : I, ((Pi.single i s + Pi.single j t : I → ℝ) k) ^ 2 =
      (Pi.single i (s ^ 2) : I → ℝ) k + (Pi.single j (t ^ 2) : I → ℝ) k := by
    intro k
    by_cases hki : k = i
    · subst hki
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hij, add_zero, add_zero]
    · by_cases hkj : k = j
      · subst hkj
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hki,
          Pi.single_eq_of_ne hki, zero_add, zero_add]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj,
          Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
        norm_num
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, Fintype.sum_pi_single',
    Fintype.sum_pi_single']

private lemma abs_symm_entry_le_of_quad_bounds
    {I : Type*} [Fintype I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hlo : ∀ v : I → ℝ, 0 ≤ quadFormMat H v)
    (hhi : ∀ v : I → ℝ, quadFormMat H v ≤ M * (∑ k : I, (v k) ^ 2))
    (i j : I) :
    |H i j| ≤ M := by
  classical
  have hsym : H j i = H i j := by
    have h := hH.apply i j
    rwa [star_trivial] at h
  by_cases hij : i = j
  · rw [← hij]
    have h0 := hlo (Pi.single i 1)
    have h1 := hhi (Pi.single i 1)
    rw [quadFormMat_single_hd] at h0 h1
    rw [sum_sq_single_hd] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hp0 := hlo (Pi.single i 1 + Pi.single j 1)
    have hm0 := hlo (Pi.single i 1 + Pi.single j (-1))
    have hp2 := hhi (Pi.single i 1 + Pi.single j 1)
    have hm2 := hhi (Pi.single i 1 + Pi.single j (-1))
    rw [quadFormMat_single_add_hd] at hp0 hm0 hp2 hm2
    rw [sum_sq_single_add_hd hij] at hp2 hm2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `Nc`-independent off-diagonal `l^1` row/column ceiling `3969 * nonTreeUpperConst a`
    (`3^4 * 49 = 81 * 49 = 3969` nearest-neighbor modes). -/
def nonTreeOffDiagCap (a : ℝ) : ℝ :=
  3969 * nonTreeUpperConst a

/-- Explicit `Nc`- and `beta`-independent Combes-Thomas exponential decay rate `> 0` for `a > 0`. -/
def nonTreeCTRate (a : ℝ) : ℝ :=
  Real.log (1 + nonTreeCoercivityConst a / (2 * nonTreeOffDiagCap a))

private lemma nonTreeOffDiagCap_pos_hd {a : ℝ} (ha : 0 < a) : 0 < nonTreeOffDiagCap a :=
  mul_pos (by norm_num) (nonTreeCoercivity_lt_upperConst ha.le).2

theorem nonTreeCTRate_pos {a : ℝ} (ha : 0 < a) :
    0 < nonTreeCTRate a := by
  have hc := nonTreeCoercivityConst_pos ha
  have hcap := nonTreeOffDiagCap_pos_hd ha
  unfold nonTreeCTRate
  exact Real.log_pos (by linarith [div_pos hc (mul_pos two_pos hcap)])

/-- **IBH2d (`nonTreeHessMat_range_one`):**
    `nonTreeHessMat Nc a i j = 0` whenever `1 < cellInfDist Nc i j`. -/
theorem nonTreeHessMat_range_one
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (i j : Site4D Nc × CellNonTreeIdx) (hgt : 1 < cellInfDist Nc i j) :
    nonTreeHessMat Nc a i j = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hj_eq⟩ := nonTreeHessMat_eq_zero_unless_nnOffset_hd hne
  have hs : (Finset.univ.sup fun μ : Fin 4 ↦
      cyclicCoordDist (Nc μ) (i.1 μ).val (j.1 μ).val) ≤ 1 :=
    Finset.sup_le fun μ _ ↦ by
      rw [hj_eq]
      exact cyclicCoordDist_add_nnStep_le_one (i.1 μ) ((Fintype.mem_piFinset.mp hδ) μ)
  have hle1 : cellInfDist Nc i j ≤ 1 := by
    unfold cellInfDist
    exact_mod_cast hs
  linarith

theorem nonTreeHessMat_offDiag_row_col_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a) :
    (∀ i : Site4D Nc × CellNonTreeIdx,
      (∑ j : Site4D Nc × CellNonTreeIdx,
        if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) ≤ nonTreeOffDiagCap a) ∧
    (∀ j : Site4D Nc × CellNonTreeIdx,
      (∑ i : Site4D Nc × CellNonTreeIdx,
        if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) ≤ nonTreeOffDiagCap a) := by
  have hH := nonTreeHessMat_isHermitian Nc a
  have hc_pos := nonTreeCoercivityConst_pos ha
  have hu_pos := (nonTreeCoercivity_lt_upperConst ha.le).2
  have hentry : ∀ i j : Site4D Nc × CellNonTreeIdx,
      |nonTreeHessMat Nc a i j| ≤ nonTreeUpperConst a :=
    abs_symm_entry_le_of_quad_bounds hH hu_pos.le
      (fun v ↦ (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (nonTreeHessMat_spectral_bounds ha v).1)
      (fun v ↦ (nonTreeHessMat_spectral_bounds ha v).2)
  have hrow : ∀ i : Site4D Nc × CellNonTreeIdx,
      (∑ j : Site4D Nc × CellNonTreeIdx,
        if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) ≤ nonTreeOffDiagCap a := by
    intro i
    have hpt : ∀ j : Site4D Nc × CellNonTreeIdx,
        (if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) ≤
          ∑ δ ∈ nnBoxOffsets4D,
            (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0) := by
      intro j
      have hnn : 0 ≤ ∑ δ ∈ nnBoxOffsets4D,
          (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0) :=
        Finset.sum_nonneg fun δ _ ↦ ite_nonneg hu_pos.le le_rfl
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact hnn
      · rw [ite_eq_right hij]
        by_cases hz : nonTreeHessMat Nc a i j = 0
        · rw [hz, abs_zero]
          exact hnn
        · obtain ⟨δ, hδ, hj_eq⟩ := nonTreeHessMat_eq_zero_unless_nnOffset_hd hz
          calc |nonTreeHessMat Nc a i j|
              ≤ nonTreeUpperConst a := hentry i j
            _ = (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a
                  else 0) := (ite_eq_left hj_eq).symm
            _ ≤ ∑ δ' ∈ nnBoxOffsets4D,
                  (if j.1 = (fun ρ ↦ i.1 ρ + (δ' ρ : ZMod (Nc ρ))) then nonTreeUpperConst a
                    else 0) :=
                Finset.single_le_sum (f := fun δ' : Fin 4 → ℤ ↦
                  if j.1 = (fun ρ ↦ i.1 ρ + (δ' ρ : ZMod (Nc ρ))) then nonTreeUpperConst a
                    else 0)
                  (fun δ' _ ↦ ite_nonneg hu_pos.le le_rfl) hδ
    have hinner : ∀ δ : Fin 4 → ℤ, (∑ j : Site4D Nc × CellNonTreeIdx,
        (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0)) =
        49 * nonTreeUpperConst a := by
      intro δ
      rw [Fintype.sum_prod_type' (f := fun (s : Site4D Nc) (_ : CellNonTreeIdx) ↦
        if s = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cellNonTreeIdx.1]
      rw [← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
    calc (∑ j : Site4D Nc × CellNonTreeIdx,
          if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|)
        ≤ ∑ j : Site4D Nc × CellNonTreeIdx, ∑ δ ∈ nnBoxOffsets4D,
            (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = ∑ δ ∈ nnBoxOffsets4D, ∑ j : Site4D Nc × CellNonTreeIdx,
            (if j.1 = (fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ))) then nonTreeUpperConst a else 0) :=
          Finset.sum_comm
      _ = ∑ _δ ∈ nnBoxOffsets4D, 49 * nonTreeUpperConst a :=
          Finset.sum_congr rfl fun δ _ ↦ hinner δ
      _ = 3969 * nonTreeUpperConst a := by
          rw [Finset.sum_const, card_nnBoxOffsets4D, nsmul_eq_mul]
          push_cast
          ring
  refine ⟨hrow, fun j ↦ ?_⟩
  have hsym_col : (∑ i : Site4D Nc × CellNonTreeIdx,
      if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) =
      ∑ i : Site4D Nc × CellNonTreeIdx,
        if j = i then (0 : ℝ) else |nonTreeHessMat Nc a j i| :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij.symm]
      · have heq : nonTreeHessMat Nc a i j = nonTreeHessMat Nc a j i := by
          have h := hH.apply j i
          rwa [star_trivial] at h
        rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), heq]
  rw [hsym_col]
  exact hrow j

private lemma quadFormMat_smul_hd {I : Type*} [Fintype I] (A : Matrix I I ℝ) (c : ℝ)
    (v : I → ℝ) : quadFormMat (c • A) v = c * quadFormMat A v := by
  unfold quadFormMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **IBH2e (`nonTreeHessMat_inv_exp_decay`):**
    For `a > 0` and `beta > 0`, `beta • nonTreeHessMat Nc a` is invertible and
    `|(beta • nonTreeHessMat Nc a)⁻¹ x y| <= (2 / (beta * nonTreeCoercivityConst a)) *
    exp(-nonTreeCTRate a * cellInfDist Nc x y)`. -/
theorem nonTreeHessMat_inv_exp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    IsUnit (β • nonTreeHessMat Nc a).det ∧
    ∀ x y : Site4D Nc × CellNonTreeIdx,
      |(β • nonTreeHessMat Nc a)⁻¹ x y| ≤
        (2 / (β * nonTreeCoercivityConst a)) *
          Real.exp (-nonTreeCTRate a * cellInfDist Nc x y) := by
  have hc_pos := nonTreeCoercivityConst_pos ha
  have hcap_pos := nonTreeOffDiagCap_pos_hd ha
  have hγ_pos := nonTreeCTRate_pos ha
  obtain ⟨hd_self, hd_symm, hd_tri⟩ := cellInfDist_pseudometric (Nc := Nc)
  obtain ⟨hrow0, hcol0⟩ := nonTreeHessMat_offDiag_row_col_le (Nc := Nc) ha
  have hentry : ∀ i j : Site4D Nc × CellNonTreeIdx,
      (if i = j then (0 : ℝ) else |(β • nonTreeHessMat Nc a) i j|) =
        β * (if i = j then (0 : ℝ) else |nonTreeHessMat Nc a i j|) := fun i j ↦ by
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, mul_zero]
    · rw [ite_eq_right hij, ite_eq_right hij, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hβ]
  refine matrix_inv_exp_decay_of_coercive_banded
    (cellInfDist Nc) hd_self hd_symm hd_tri
    (β • nonTreeHessMat Nc a)
    (δ := β * nonTreeCoercivityConst a) (R := 1) (K := β * nonTreeOffDiagCap a)
    (γ := nonTreeCTRate a)
    (mul_pos hβ hc_pos) zero_le_one hγ_pos.le
    (fun v ↦ by
      rw [quadFormMat_smul_hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha v).1 hβ.le)
    (fun i j hgt ↦ by
      rw [Matrix.smul_apply, nonTreeHessMat_range_one a i j hgt, smul_zero])
    (fun i ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ hentry i j, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow0 i) hβ.le)
    (fun j ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ hentry i j, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol0 j) hβ.le)
    ?_
  have h1pos : 0 < 1 + nonTreeCoercivityConst a / (2 * nonTreeOffDiagCap a) :=
    add_pos one_pos (div_pos hc_pos (mul_pos two_pos hcap_pos))
  have hcalc : nonTreeCoercivityConst a / (2 * nonTreeOffDiagCap a) *
      (β * nonTreeOffDiagCap a) = β * nonTreeCoercivityConst a / 2 := by
    have h : nonTreeCoercivityConst a / (2 * nonTreeOffDiagCap a) *
        (β * nonTreeOffDiagCap a) =
        β * nonTreeCoercivityConst a / 2 * (nonTreeOffDiagCap a / nonTreeOffDiagCap a) := by
      ring
    rw [h, div_self hcap_pos.ne', mul_one]
  rw [mul_one]
  unfold nonTreeCTRate
  rw [Real.exp_log h1pos, add_sub_cancel_left]
  exact le_of_eq hcalc

/-- **IBH2f (`exists_toron_zero_mode_at_a_zero`):**
    At `a = 0`, `nonTreeCoercivityConst 0 = 0`, there is a vector of squared norm
    `8 * ∏ μ, Nc μ > 0` on which the quadratic form of `nonTreeHessMat Nc 0` vanishes, and
    `(nonTreeHessMat Nc 0).det = 0`. -/
theorem exists_toron_zero_mode_at_a_zero
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    nonTreeCoercivityConst 0 = 0 ∧
    (∃ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) = 8 * (∏ μ : Fin 4, (Nc μ : ℝ)) ∧
      0 < (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) ∧
      quadFormMat (nonTreeHessMat Nc 0) φ = 0) ∧
    (nonTreeHessMat Nc 0).det = 0 := by
  have hc0 : nonTreeCoercivityConst 0 = 0 := by
    unfold nonTreeCoercivityConst
    rw [zero_div]
    exact min_eq_right (by norm_num)
  let Nf : Fin 4 → ℕ := fun μ ↦ 2 * Nc μ
  have hNfnz : ∀ μ : Fin 4, NeZero (Nf μ) :=
    fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  obtain ⟨hcurl0, -, -, -⟩ :=
    toron_zero_plaqCurl_positive_nonTreeNorm hNf (v₀ := (1 : ℝ)) (by norm_num)
  let φ : Site4D Nc × CellNonTreeIdx → ℝ :=
    interBlockToronNonTree hNf (1 : ℝ) ∘ nonTreeCellEquiv hNf
  have hφ_val : ∀ q : Site4D Nc × CellNonTreeIdx,
      φ q = if q.2.1.2 = 0 ∧ q.2.1.1 0 = true then 1 else 0 := by
    intro q
    have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) q.1 q.2.1.1) =
        (q.1, q.2.1.1) := (blockSiteEquiv hNf).symm_apply_apply (q.1, q.2.1.1)
    change (if q.2.1.2 = 0 ∧
        ((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) q.1 q.2.1.1)).2 0 = true
      then (1 : ℝ) else 0) = _
    simp only [hsymm]
  have hk_nat : (Finset.univ.filter fun k : CellNonTreeIdx ↦
      k.1.2 = 0 ∧ k.1.1 0 = true).card = 8 := by
    decide
  have hk : (∑ k : CellNonTreeIdx, if k.1.2 = 0 ∧ k.1.1 0 = true then (1 : ℝ) else 0) = 8 := by
    rw [Finset.sum_boole, hk_nat, Nat.cast_ofNat]
  have hnorm8 : (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) =
      8 * (∏ μ : Fin 4, (Nc μ : ℝ)) := by
    have hsq : ∀ q : Site4D Nc × CellNonTreeIdx,
        (φ q) ^ 2 = if q.2.1.2 = 0 ∧ q.2.1.1 0 = true then (1 : ℝ) else 0 := by
      intro q
      rw [hφ_val q]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun q _ ↦ hsq q, Fintype.sum_prod_type]
    simp only [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
      ZMod.card, Nat.cast_prod]
    ring
  have hpos8 : 0 < (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) := by
    rw [hnorm8]
    exact mul_pos (by norm_num) (Finset.prod_pos fun μ _ ↦
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Nc μ))))
  have hquad0 : quadFormMat (nonTreeHessMat Nc 0) φ = 0 := by
    have h := quadFormMat_nonTreeHessMat_eq_fine hNf 0 (interBlockToronNonTree hNf (1 : ℝ))
    rw [zero_mul, add_zero] at h
    refine h.trans (Finset.sum_eq_zero fun p _ ↦ ?_)
    rw [hcurl0 p, norm_zero, zero_pow two_ne_zero]
  have hp_zero : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool)
      (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }), cellPlaqCurl φ x ξ pq.1.1 pq.1.2 = 0 := by
    intro x ξ pq
    have hq := quadFormMat_nonTreeHessMat_eq 0 φ
    rw [hquad0, zero_mul, add_zero] at hq
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun ξ _ ↦ Finset.sum_nonneg fun pq _ ↦ sq_nonneg
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2)).mp hq.symm x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ ↦
      Finset.sum_nonneg fun pq _ ↦ sq_nonneg
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2)).mp h1 ξ (Finset.mem_univ ξ)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun pq _ ↦ sq_nonneg
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2)).mp h2 pq (Finset.mem_univ pq)
    exact (pow_eq_zero_iff two_ne_zero).mp h3
  have hentry : ∀ i j : Site4D Nc × CellNonTreeIdx, nonTreeHessMat Nc 0 i j =
      ∑ k : Site4D Nc × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        cellPlaqCoeff Nc k.1 k.2.1 k.2.2 i * cellPlaqCoeff Nc k.1 k.2.1 k.2.2 j := by
    intro i j
    simp only [nonTreeHessMat, Matrix.of_apply, nonTreeCellTerm, zero_mul, add_zero,
      Fintype.sum_prod_type]
  have hcol : ∀ k : Site4D Nc × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ j : Site4D Nc × CellNonTreeIdx, cellPlaqCoeff Nc k.1 k.2.1 k.2.2 j * φ j = 0 := by
    intro k
    calc ∑ j : Site4D Nc × CellNonTreeIdx, cellPlaqCoeff Nc k.1 k.2.1 k.2.2 j * φ j
        = ∑ j : Site4D Nc × CellNonTreeIdx, φ j * cellPlaqCoeff Nc k.1 k.2.1 k.2.2 j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = cellPlaqCurl φ k.1 k.2.1 k.2.2.1.1 k.2.2.1.2 :=
          (cellPlaqCurl_eq_sum_coeff_hd φ k.1 k.2.1 k.2.2).symm
      _ = 0 := hp_zero k.1 k.2.1 k.2.2
  have hmul0 : (nonTreeHessMat Nc 0).mulVec φ = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hentry i, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, hcol k, mul_zero]
  have hφne : φ ≠ 0 := by
    intro h
    rw [h] at hpos8
    simp at hpos8
  exact ⟨hc0, ⟨φ, hnorm8, hpos8, hquad0⟩, Matrix.exists_mulVec_eq_zero_iff.mp ⟨φ, hφne, hmul0⟩⟩

/-! ## The constants at `a = 1` -/

/-- **IBH5 (`su2_and_e8_nonTreeHess_landmarks`):**
    Concrete rational constants at `a = 1` together with the doubled-cover Gaussian
    log-determinant bounds for `SU(2)` (`m = 1 / 12`) and `E_8` (`m = 5 / 2`). -/
theorem su2_and_e8_nonTreeHess_landmarks
    {L_c : ℕ} (hLc : 3 ≤ L_c) {β : ℝ} (hβ : 0 < β) :
    haveI : NeZero L_c := ⟨by omega⟩
    nonTreeCoercivityConst 1 = 1 / 46208 ∧
    nonTreeUpperConst 1 = 3472 ∧
    nonTreeOffDiagCap 1 = 13780368 ∧
    0 < nonTreeCTRate 1 ∧
    0 < nonTreeContractionFactor 1 ∧
    nonTreeContractionFactor 1 < 1 ∧
    |(lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup : ℝ) *
        (2 * (-(1 / 2 : ℝ) *
          Real.log (β • nonTreeHessMat (boxHalf4D L_c) 1 + (1 / 12 : ℝ) • 1).det) -
          (-(1 / 2 : ℝ) *
            Real.log (β • nonTreeHessMat (boxFull4D L_c) 1 + (1 / 12 : ℝ) • 1).det))| ≤
      784 * (lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup : ℝ) *
        (L_c : ℝ) ^ 3 * (nonTreeContractionFactor 1) ^ L_c / (1 - nonTreeContractionFactor 1) ∧
    |(lieDimOf E8CompactGroup e8IsCompactConnectedSimpleLieGroup : ℝ) *
        (2 * (-(1 / 2 : ℝ) *
          Real.log (β • nonTreeHessMat (boxHalf4D L_c) 1 + (5 / 2 : ℝ) • 1).det) -
          (-(1 / 2 : ℝ) *
            Real.log (β • nonTreeHessMat (boxFull4D L_c) 1 + (5 / 2 : ℝ) • 1).det))| ≤
      784 * (lieDimOf E8CompactGroup e8IsCompactConnectedSimpleLieGroup : ℝ) *
        (L_c : ℝ) ^ 3 * (nonTreeContractionFactor 1) ^ L_c / (1 - nonTreeContractionFactor 1) := by
  have : NeZero L_c := ⟨by omega⟩
  have hc1 : nonTreeCoercivityConst 1 = 1 / 46208 := by
    unfold nonTreeCoercivityConst
    exact min_eq_left (by norm_num)
  have hu1 : nonTreeUpperConst 1 = 3472 := by unfold nonTreeUpperConst; norm_num
  have hoff1 : nonTreeOffDiagCap 1 = 13780368 := by
    unfold nonTreeOffDiagCap; rw [hu1]; norm_num
  obtain ⟨hq0, hq1⟩ := nonTreeContractionFactor_bounds one_pos
  have hsu2 := (doubled_cover_nonTreeHess_log_det_diff_le hLc
    (lieDimOf SU2Group su2IsCompactConnectedSimpleLieGroup) one_pos hβ
    (by norm_num : (0 : ℝ) ≤ 1 / 12)).2.2
  have he8 := (doubled_cover_nonTreeHess_log_det_diff_le hLc
    (lieDimOf E8CompactGroup e8IsCompactConnectedSimpleLieGroup) one_pos hβ
    (by norm_num : (0 : ℝ) ≤ 5 / 2)).2.2
  exact ⟨hc1, hu1, hoff1, nonTreeCTRate_pos one_pos, hq0, hq1, hsu2, he8⟩

/-! ## The two welds -/

/-- **IBH4c (`concrete_nonTree_smallField_and_peierls_swapDefect_le`):**
    Whenever `3 <= L_c`, `a > 0`, `1 <= beta`, `m >= 0`, and the logarithms of the half- and
    full-box small-field integrals decompose as `-(lieDimOf G L / 2) * log det(beta •
    nonTreeHessMat + m • 1)` plus a doubling part (`2 * short_h = short_f`) plus a remainder
    (`|long| <= Vol * C_rem * exp(-kappa * L_c)`), `swapDefect4D G L.carrier.wilsonPlaq beta
    (2 * L_c)` is bounded by the doubled-cover term, the remainder term and the Peierls term. -/
theorem concrete_nonTree_smallField_and_peierls_swapDefect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ {L_c : ℕ} (hLc : 3 ≤ L_c)
        {a β m : ℝ}, 0 < a → 1 ≤ β → 0 ≤ m →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        ∀ {short_h short_f long_h long_f C_rem κ : ℝ},
        2 * short_h = short_f →
        |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        haveI : NeZero L_c := ⟨by omega⟩
        haveI : NeZero (2 * L_c) := ⟨by omega⟩
        Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
          coarseBoltzmannSmallField G
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxHalf4D L_c))) =
          -(lieDimOf G L : ℝ) * (1 / 2 : ℝ) *
            Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det +
            short_h + long_h →
        Real.log (∫ V : Link4D (boxFull4D L_c) → G,
          coarseBoltzmannSmallField G
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxFull4D L_c))) =
          -(lieDimOf G L : ℝ) * (1 / 2 : ℝ) *
            Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det +
            short_f + long_f →
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          784 * (lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
              (1 - nonTreeContractionFactor a) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) := by
  obtain ⟨C_p, hCp_pos, _, hpeierls⟩ :=
    coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le G L hδ
  refine ⟨C_p, hCp_pos, fun {L_c} hLc {a β m} ha hβ1 hm hhalf
      {short_h short_f long_h long_f C_rem κ} hlift hlong_h hlong_f hZ_h hZ_f ↦ ?_⟩
  have : NeZero L_c := ⟨by omega⟩
  have hβ_pos : 0 < β := by linarith
  have hsw := (hpeierls L_c (a * β) hβ1 hhalf).2.2
  have hgauss :=
    (doubled_cover_nonTreeHess_log_det_diff_le hLc (lieDimOf G L) ha hβ_pos hm).2.2
  have hrem := prop_P_swap_defect_bound (rfl : short_h + long_h = short_h + long_h)
    (rfl : short_f + long_f = short_f + long_f) hlift hlong_h hlong_f
  rw [hZ_h, hZ_f] at hsw
  linarith [(abs_le.mp hgauss).2, (abs_le.mp hrem).2]

/-- **IBH4d (`stapledStepBound_of_concrete_nonTreeHess_decomp`):**
    `GradedBridgeReduction4D.StapledStepBound` at sharpness `a_abs = a_0 * beta` (`a_0 > 0`), from
    a decomposition of `polymerRem` into a volume term, the Gaussian log-determinant
    `-(d_G / 2) * log det(beta • nonTreeHessMat + m • 1)`, shift-covariant site terms `r_h, r_f`
    and a remainder `R_wind`, with the Gaussian contribution bounded through
    `doubled_cover_nonTreeHess_log_det_diff_le`. -/
theorem stapledStepBound_of_concrete_nonTreeHess_decomp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L_c : ℕ} (hLc : 3 ≤ L_c) (d_G : ℕ)
    {s : G → ℝ} (hs : Continuous s)
    {a₀ b β m c₀ ε_loc ε_wind : ℝ} (ha₀ : 0 < a₀) (hβ : 0 < β) (hm : 0 ≤ m)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ V,
        polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            s (a₀ * β)) s β b V =
          (8 * (L_c : ℝ) ^ 4) * c₀ +
            (-(d_G : ℝ) * (1 / 2 : ℝ) *
              Real.log (β • nonTreeHessMat (boxHalf4D L_c) a₀ + m • 1).det) +
            (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ V,
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            s (a₀ * β)) s β b V =
          (16 * (L_c : ℝ) ^ 4) * c₀ +
            (-(d_G : ℝ) * (1 / 2 : ℝ) *
              Real.log (β • nonTreeHessMat (boxFull4D L_c) a₀ + m • 1).det) +
            (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_f x V)
    (hloc_diff :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
              s (a₀ * β)) s β b) t (r_h 0) -
          tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
              s (a₀ * β)) s β b) t (r_f 0) ≤
          ε_loc)
    (hwind_h : ∀ V, |R_wind_h V| ≤ ε_wind)
    (hwind_f : ∀ V, |R_wind_f V| ≤ ε_wind) :
    haveI : NeZero L_c := ⟨by omega⟩
    Aperanton.GradedBridgeReduction4D.StapledStepBound G s (a₀ * β) b β
      (16 * (L_c : ℝ) ^ 4 * ε_loc +
        3 * (ε_wind + 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a₀) ^ L_c /
          (1 - nonTreeContractionFactor a₀))) L_c := by
  have : NeZero L_c := ⟨by omega⟩
  have hL_pos : (0 : ℝ) < 16 * (L_c : ℝ) ^ 4 :=
    mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) 4)
  have hgauss := (doubled_cover_nonTreeHess_log_det_diff_le hLc d_G ha₀ hβ hm).2.2
  obtain ⟨g_h, hg_h⟩ : ∃ g : ℝ, g = -(d_G : ℝ) * (1 / 2 : ℝ) *
      Real.log (β • nonTreeHessMat (boxHalf4D L_c) a₀ + m • 1).det := ⟨_, rfl⟩
  obtain ⟨g_f, hg_f⟩ : ∃ g : ℝ, g = -(d_G : ℝ) * (1 / 2 : ℝ) *
      Real.log (β • nonTreeHessMat (boxFull4D L_c) a₀ + m • 1).det := ⟨_, rfl⟩
  have key2 : 16 * (L_c : ℝ) ^ 4 * (g_f / (16 * (L_c : ℝ) ^ 4)) = g_f := by
    rw [mul_comm (16 * (L_c : ℝ) ^ 4)]
    exact div_mul_cancel₀ g_f hL_pos.ne'
  have hg_diff_abs : |g_h - g_f / 2| ≤
      784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a₀) ^ L_c /
        (1 - nonTreeContractionFactor a₀) := by
    have heq : g_h - g_f / 2 = (1 / 2 : ℝ) * ((d_G : ℝ) *
        (2 * (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a₀ + m • 1).det) -
          (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxFull4D L_c) a₀ + m • 1).det))) := by
      rw [hg_h, hg_f]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnn := abs_nonneg ((d_G : ℝ) *
        (2 * (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a₀ + m • 1).det) -
          (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxFull4D L_c) a₀ + m • 1).det)))
    linarith
  have hε_gauss_nn : 0 ≤ 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a₀) ^ L_c /
      (1 - nonTreeContractionFactor a₀) := (abs_nonneg _).trans hg_diff_abs
  exact stapledStepBound_of_shift_covariant_decomp G hs (a₀ * β) b β
    (c₀ + g_f / (16 * (L_c : ℝ) ^ 4)) ε_loc
    (ε_wind + 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a₀) ^ L_c /
      (1 - nonTreeContractionFactor a₀))
    r_h r_f (fun V ↦ R_wind_h V + (g_h - g_f / 2)) R_wind_f hrh_cont hrf_cont
    (hwh_cont.add continuous_const) hwf_cont
    (fun V ↦ by
      rw [hRh_decomp V]
      linear_combination -hg_h - (1 / 2 : ℝ) * key2)
    (fun V ↦ by
      rw [hRf_decomp V]
      linear_combination -hg_f - key2)
    hrh_cov hrf_cov hloc_diff
    (fun V ↦ (abs_add_le _ _).trans (add_le_add (hwind_h V) hg_diff_abs))
    (fun V ↦ (hwind_f V).trans (le_add_of_nonneg_right hε_gauss_nn))

/-! ## Moments of a Gaussian on `I → ℝ` -/

private lemma dotProduct_orthogonal_mulVec_hd {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (x y : I → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
    Matrix.one_mulVec]

private lemma quadFormMat_mulVec_spectral_hd {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    quadFormMat (U * Matrix.diagonal lam * Uᵀ) (U.mulVec u) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  rw [quadFormMat_eq_dotProduct_mulVec]
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (U * Matrix.diagonal lam).mulVec u := by rw [hUtU, Matrix.mul_one]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hrhs, dotProduct_orthogonal_mulVec_hd hUtU]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The small-field coordinate hypercube `[-r, r]^I` in `(I → ℝ)`. -/
def SmallCube (I : Type*) (r : ℝ) : Set (I → ℝ) :=
  {v : I → ℝ | ∀ i : I, |v i| ≤ r}

private lemma quadFormMat_symm_complete_square {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℝ} (hQ : Q.IsHermitian) (hunit : IsUnit Q.det)
    (α v : I → ℝ) :
    dotProduct α v - (1 / 2 : ℝ) * quadFormMat Q v =
      -(1 / 2 : ℝ) * quadFormMat Q (v - Q⁻¹.mulVec α) +
        (1 / 2 : ℝ) * quadFormMat Q⁻¹ α := by
  have hQt : Qᵀ = Q := by
    have h := hQ.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQw : Q.mulVec (Q⁻¹.mulVec α) = α := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
  have hsym2 : dotProduct (Q⁻¹.mulVec α) (Q.mulVec v) = dotProduct α v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, hQw]
  have hq_diff : quadFormMat Q (v - Q⁻¹.mulVec α) =
      quadFormMat Q v - 2 * dotProduct α v + dotProduct (Q⁻¹.mulVec α) α := by
    rw [quadFormMat_eq_dotProduct_mulVec Q (v - Q⁻¹.mulVec α), Matrix.mulVec_sub,
      dotProduct_sub, sub_dotProduct, sub_dotProduct, hQw, hsym2, dotProduct_comm v α,
      quadFormMat_eq_dotProduct_mulVec Q v]
    ring
  have hq_inv : quadFormMat Q⁻¹ α = dotProduct (Q⁻¹.mulVec α) α := by
    rw [quadFormMat_eq_dotProduct_mulVec, dotProduct_comm]
  linarith

/-- **MGF2a (`gaussian_multidim_mgf_eq`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ` and source vector `α : I → ℝ`,
      `∫ v, exp(∑_i α_i v_i - (1/2) * quadFormMat Q v)`
        `= exp((1/2) * quadFormMat Q⁻¹ α) * multidimGaussZ Q`,
    and `quadFormMat Q⁻¹ α ≤ (1 / c_min) * ∑_i (α i)^2`. -/
theorem gaussian_multidim_mgf_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (α : I → ℝ) :
    (∫ v : I → ℝ, Real.exp ((∑ i : I, α i * v i) - (1 / 2 : ℝ) * quadFormMat Q v)) =
      Real.exp ((1 / 2 : ℝ) * quadFormMat Q⁻¹ α) * multidimGaussZ Q ∧
    quadFormMat Q⁻¹ α ≤ (1 / c_min) * ∑ i : I, (α i) ^ 2 := by
  obtain ⟨hdet_pos, -, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hQw : Q.mulVec (Q⁻¹.mulVec α) = α := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · have hpt : ∀ v : I → ℝ,
        Real.exp ((∑ i : I, α i * v i) - (1 / 2 : ℝ) * quadFormMat Q v) =
          Real.exp ((1 / 2 : ℝ) * quadFormMat Q⁻¹ α) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (v - Q⁻¹.mulVec α)) := by
      intro v
      have hdp : (∑ i : I, α i * v i) = dotProduct α v := rfl
      rw [hdp, quadFormMat_symm_complete_square hQ hunit α v, add_comm, Real.exp_add]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self
      (fun w : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q w)) (Q⁻¹.mulVec α)
  · have hco_w := hcoerc (Q⁻¹.mulVec α)
    rw [quadFormMat_eq_dotProduct_mulVec, hQw] at hco_w
    have hcs : (dotProduct (Q⁻¹.mulVec α) α) ^ 2 ≤
        (∑ i : I, ((Q⁻¹.mulVec α) i) ^ 2) * (∑ i : I, (α i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Q⁻¹.mulVec α) α
    have hq_eq : quadFormMat Q⁻¹ α = dotProduct (Q⁻¹.mulVec α) α := by
      rw [quadFormMat_eq_dotProduct_mulVec, dotProduct_comm]
    rw [hq_eq]
    have hdp_nn : 0 ≤ dotProduct (Q⁻¹.mulVec α) α :=
      le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hco_w
    have hSα : 0 ≤ ∑ i : I, (α i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hkey : c_min * dotProduct (Q⁻¹.mulVec α) α ≤ ∑ i : I, (α i) ^ 2 := by
      rcases hdp_nn.lt_or_eq with hpos | hzero
      · have h1 : c_min * (dotProduct (Q⁻¹.mulVec α) α) ^ 2 ≤
            dotProduct (Q⁻¹.mulVec α) α * ∑ i : I, (α i) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hcs hc.le,
            mul_le_mul_of_nonneg_right hco_w hSα]
        nlinarith
      · rw [← hzero, mul_zero]
        exact hSα
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
    linarith

private lemma measurableSet_smallCube (I : Type*) [Countable I] (r : ℝ) :
    MeasurableSet (SmallCube I r) := by
  have heq : SmallCube I r = ⋂ i : I, {v : I → ℝ | |v i| ≤ r} := by
    ext v
    simp only [SmallCube, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet

private lemma gaussian_tilt_integrable_hd {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) (α : I → ℝ) :
    Integrable (fun v : I → ℝ ↦
      Real.exp ((∑ i : I, α i * v i) - (1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  classical
  obtain ⟨hdet_pos, hint, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  refine ((hint.comp_sub_right (Q⁻¹.mulVec α)).const_mul
    (Real.exp ((1 / 2 : ℝ) * quadFormMat Q⁻¹ α))).congr (Eventually.of_forall fun v ↦ ?_)
  change Real.exp ((1 / 2 : ℝ) * quadFormMat Q⁻¹ α) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (v - Q⁻¹.mulVec α)) =
    Real.exp ((∑ i : I, α i * v i) - (1 / 2 : ℝ) * quadFormMat Q v)
  have hdp : (∑ i : I, α i * v i) = dotProduct α v := rfl
  rw [hdp, quadFormMat_symm_complete_square hQ hunit α v, add_comm, Real.exp_add]

/-- **MGF2b (`gaussian_multidim_smallCube_ratio_ge`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ` (`0 < c_min`) and box radius `0 < r`,
      `(1 - 2 * |I| * exp(-(1/2) * c_min * r^2)) * multidimGaussZ Q`
        `≤ ∫ v in SmallCube I r, exp(-(1/2) * quadFormMat Q v) ≤ multidimGaussZ Q`. -/
theorem gaussian_multidim_smallCube_ratio_ge {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min r : ℝ} (hc : 0 < c_min) (hr : 0 < r)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    (1 - 2 * (Fintype.card I : ℝ) * Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2)) *
        multidimGaussZ Q ≤
      (∫ v in SmallCube I r, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ∧
    (∫ v in SmallCube I r, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤ multidimGaussZ Q := by
  classical
  obtain ⟨-, hint_w, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hw_nn : ∀ v : I → ℝ, 0 ≤ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
    fun _ ↦ (Real.exp_pos _).le
  have hmeas := measurableSet_smallCube I r
  have hub : (∫ v in SmallCube I r, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
      multidimGaussZ Q :=
    setIntegral_le_integral hint_w (Eventually.of_forall hw_nn)
  refine ⟨?_, hub⟩
  have hZ_nn : 0 ≤ multidimGaussZ Q := integral_nonneg hw_nn
  have hcoord_tail : ∀ i₀ : I,
      (∫ v : I → ℝ, Set.indicator {v : I → ℝ | r < |v i₀|}
        (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) v) ≤
        2 * Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2) * multidimGaussZ Q := by
    intro i₀
    have ht_pos : 0 < c_min * r := mul_pos hc hr
    have hbound : ∀ s : ℝ, s = c_min * r ∨ s = -(c_min * r) →
        (∫ v : I → ℝ, Real.exp (-(c_min * r * r)) *
          Real.exp ((∑ j : I, (Pi.single i₀ s : I → ℝ) j * v j) -
            (1 / 2 : ℝ) * quadFormMat Q v)) ≤
          Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2) * multidimGaussZ Q := by
      intro s hs
      obtain ⟨hmgf, hq⟩ := gaussian_multidim_mgf_eq Q hQ hc hcoerc (Pi.single i₀ s)
      rw [integral_const_mul, hmgf, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hZ_nn
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (∑ j : I, ((Pi.single i₀ s : I → ℝ) j) ^ 2) = s ^ 2 := sum_sq_single_hd i₀ s
      have hs2 : s ^ 2 = (c_min * r) ^ 2 := by
        rcases hs with h | h <;> rw [h]
        ring
      rw [hsq, hs2] at hq
      have hkey : (1 / c_min) * (c_min * r) ^ 2 = c_min * r ^ 2 := by
        rw [one_div, mul_pow, ← mul_assoc, sq c_min, ← mul_assoc, inv_mul_cancel₀ hc.ne',
          one_mul]
      linarith
    have hint_tilt : ∀ s : ℝ, Integrable (fun v : I → ℝ ↦ Real.exp (-(c_min * r * r)) *
        Real.exp ((∑ j : I, (Pi.single i₀ s : I → ℝ) j * v j) -
          (1 / 2 : ℝ) * quadFormMat Q v)) volume :=
      fun s ↦ (gaussian_tilt_integrable_hd Q hQ hc hcoerc (Pi.single i₀ s)).const_mul _
    have hsingle : ∀ (s : ℝ) (v : I → ℝ),
        (∑ j : I, (Pi.single i₀ s : I → ℝ) j * v j) = s * v i₀ := by
      intro s v
      have h := single_dotProduct (v := v) s i₀
      exact h
    have hpt : ∀ v : I → ℝ,
        Set.indicator {v : I → ℝ | r < |v i₀|}
          (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) v ≤
        Real.exp (-(c_min * r * r)) *
            Real.exp ((∑ j : I, (Pi.single i₀ (c_min * r) : I → ℝ) j * v j) -
              (1 / 2 : ℝ) * quadFormMat Q v) +
          Real.exp (-(c_min * r * r)) *
            Real.exp ((∑ j : I, (Pi.single i₀ (-(c_min * r)) : I → ℝ) j * v j) -
              (1 / 2 : ℝ) * quadFormMat Q v) := by
      intro v
      rw [hsingle, hsingle, ← Real.exp_add, ← Real.exp_add]
      have hp_nn := Real.exp_pos (-(c_min * r * r) +
        (c_min * r * v i₀ - (1 / 2 : ℝ) * quadFormMat Q v))
      have hm_nn := Real.exp_pos (-(c_min * r * r) +
        (-(c_min * r) * v i₀ - (1 / 2 : ℝ) * quadFormMat Q v))
      by_cases hv : r < |v i₀|
      · rw [Set.indicator_of_mem (show v ∈ {v : I → ℝ | r < |v i₀|} from hv)]
        rcases lt_abs.mp hv with hpos | hneg
        · have hle : Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
              Real.exp (-(c_min * r * r) + (c_min * r * v i₀ - (1 / 2 : ℝ) * quadFormMat Q v)) :=
            Real.exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hpos ht_pos])
          linarith
        · have hle : Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
              Real.exp (-(c_min * r * r) +
                (-(c_min * r) * v i₀ - (1 / 2 : ℝ) * quadFormMat Q v)) :=
            Real.exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hneg ht_pos])
          linarith
      · rw [Set.indicator_of_notMem (show v ∉ {v : I → ℝ | r < |v i₀|} from hv)]
        linarith
    have hmeas_i : MeasurableSet {v : I → ℝ | r < |v i₀|} :=
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i₀))).measurableSet
    have hint_le := integral_mono (hint_w.indicator hmeas_i)
      ((hint_tilt (c_min * r)).add (hint_tilt (-(c_min * r)))) hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add (hint_tilt (c_min * r)) (hint_tilt (-(c_min * r)))] at hint_le
    have hb1 := hbound (c_min * r) (Or.inl rfl)
    have hb2 := hbound (-(c_min * r)) (Or.inr rfl)
    linarith
  have hsplit := integral_add_compl hmeas hint_w
  have hcompl_le : (∫ v in (SmallCube I r)ᶜ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤
      ∑ i₀ : I, ∫ v : I → ℝ, Set.indicator {v : I → ℝ | r < |v i₀|}
        (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) v := by
    have hmeas_i : ∀ i₀ : I, MeasurableSet {v : I → ℝ | r < |v i₀|} := fun i₀ ↦
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i₀))).measurableSet
    rw [← integral_indicator hmeas.compl,
      ← integral_finsetSum Finset.univ fun i₀ _ ↦ hint_w.indicator (hmeas_i i₀)]
    refine integral_mono (hint_w.indicator hmeas.compl)
      (integrable_finsetSum Finset.univ fun i₀ _ ↦ hint_w.indicator (hmeas_i i₀))
      fun v ↦ ?_
    by_cases hv : v ∈ SmallCube I r
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv)]
      exact Finset.sum_nonneg fun i₀ _ ↦ Set.indicator_nonneg (fun u _ ↦ hw_nn u) v
    · rw [Set.indicator_of_mem (Set.mem_compl hv)]
      have hex : ∃ i₀ : I, r < |v i₀| := by
        by_contra hall
        exact hv fun i₀ ↦ not_lt.mp fun hgt ↦ hall ⟨i₀, hgt⟩
      obtain ⟨i₀, hi₀⟩ := hex
      calc Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
          = Set.indicator {u : I → ℝ | r < |u i₀|}
              (fun u ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q u)) v :=
            (Set.indicator_of_mem (show v ∈ {u : I → ℝ | r < |u i₀|} from hi₀)
              (fun u ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q u))).symm
        _ ≤ ∑ j : I, Set.indicator {u : I → ℝ | r < |u j|}
              (fun u ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q u)) v :=
            Finset.single_le_sum (f := fun j : I ↦ Set.indicator {u : I → ℝ | r < |u j|}
              (fun u ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q u)) v)
              (fun j _ ↦ Set.indicator_nonneg (fun u _ ↦ hw_nn u) v) (Finset.mem_univ i₀)
  have hsum_coord : (∑ i₀ : I, ∫ v : I → ℝ, Set.indicator {v : I → ℝ | r < |v i₀|}
        (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) v) ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2) *
        multidimGaussZ Q := by
    calc (∑ i₀ : I, ∫ v : I → ℝ, Set.indicator {v : I → ℝ | r < |v i₀|}
          (fun v ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) v)
        ≤ ∑ _i₀ : I, 2 * Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2) * multidimGaussZ Q :=
          Finset.sum_le_sum fun i₀ _ ↦ hcoord_tail i₀
      _ = 2 * (Fintype.card I : ℝ) * Real.exp (-(1 / 2 : ℝ) * c_min * r ^ 2) *
            multidimGaussZ Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hfin : multidimGaussZ Q =
      (∫ v in SmallCube I r, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) +
        ∫ v in (SmallCube I r)ᶜ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := hsplit.symm
  linarith

private lemma gaussian_one_dim_odd_eq_zero {c : ℝ} :
    (∫ t : ℝ, t * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ ↦ t * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) volume
  have hfun : ∀ x : ℝ, -x * Real.exp (-(1 / 2 : ℝ) * c * (-x) ^ 2) =
      -(x * Real.exp (-(1 / 2 : ℝ) * c * x ^ 2)) := fun x ↦ by
    rw [neg_sq]
    ring
  simp only [hfun, integral_neg] at h
  linarith

private lemma integrable_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) volume ∧
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) volume := by
  have hdom : Integrable (fun t : ℝ ↦ (2 / b + 1) * Real.exp (-(b / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b + 1)
  have hsq_dom : ∀ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) ≤
      (2 / b) * Real.exp (-(b / 2) * t ^ 2) := by
    intro t
    have hexp_ge : (b / 2) * t ^ 2 ≤ Real.exp ((b / 2) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((b / 2) * t ^ 2)]
    have h2b : 0 ≤ 2 / b := div_nonneg zero_le_two hb.le
    have ht2 : t ^ 2 ≤ (2 / b) * Real.exp ((b / 2) * t ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hexp_ge h2b
      have hc : (2 / b) * ((b / 2) * t ^ 2) = t ^ 2 := by
        rw [← mul_assoc, div_mul_div_comm, mul_comm (2 : ℝ) b,
          div_self (mul_ne_zero hb.ne' two_ne_zero), one_mul]
      rwa [hc] at hm
    calc t ^ 2 * Real.exp (-b * t ^ 2)
        ≤ ((2 / b) * Real.exp ((b / 2) * t ^ 2)) * Real.exp (-b * t ^ 2) :=
          mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
      _ = (2 / b) * (Real.exp ((b / 2) * t ^ 2) * Real.exp (-b * t ^ 2)) := by ring
      _ = (2 / b) * Real.exp (-(b / 2) * t ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |t| ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hexp_le : Real.exp (-b * t ^ 2) ≤ Real.exp (-(b / 2) * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    nlinarith [hsq_dom t, mul_le_mul_of_nonneg_right habs (Real.exp_pos (-b * t ^ 2)).le,
      Real.exp_pos (-b * t ^ 2)]
  · have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) :=
      (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    nlinarith [hsq_dom t, Real.exp_pos (-(b / 2) * t ^ 2)]

private lemma gaussian_one_dim_second_moment {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      (1 / c) * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) := by
  have hb : 0 < c / 2 := half_pos hc
  have hball : Metric.ball (c / 2) (c / 2 / 2) ∈ 𝓝 (c / 2) :=
    Metric.ball_mem_nhds (c / 2) (half_pos hb)
  have hbound : ∀ᵐ t : ℝ ∂volume, ∀ b' ∈ Metric.ball (c / 2) (c / 2 / 2),
      ‖-t ^ 2 * Real.exp (-b' * t ^ 2)‖ ≤ t ^ 2 * Real.exp (-(c / 2 / 2) * t ^ 2) := by
    refine Eventually.of_forall fun t b' hb' ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb'
    have hb'_lo : c / 2 / 2 ≤ b' := by linarith [(abs_lt.mp hb').1]
    rw [Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) (sq_nonneg t)
  have hdiff : ∀ᵐ t : ℝ ∂volume, ∀ b' ∈ Metric.ball (c / 2) (c / 2 / 2),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x * t ^ 2)) (-t ^ 2 * Real.exp (-b' * t ^ 2)) b' := by
    refine Eventually.of_forall fun t b' _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * t ^ 2) (-t ^ 2) b' := by
      simpa using ((hasDerivAt_id b').neg).mul_const (t ^ 2)
    simpa [mul_comm] using h1.exp
  have hcont_d : Continuous (fun t : ℝ ↦ -t ^ 2 * Real.exp (-(c / 2) * t ^ 2)) :=
    ((continuous_pow 2).neg).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun (x : ℝ) (t : ℝ) ↦ Real.exp (-x * t ^ 2))
    (F' := fun (x : ℝ) (t : ℝ) ↦ -t ^ 2 * Real.exp (-x * t ^ 2))
    (x₀ := c / 2)
    (bound := fun t : ℝ ↦ t ^ 2 * Real.exp (-(c / 2 / 2) * t ^ 2))
    hball
    (Eventually.of_forall fun x ↦
      (show Continuous fun t : ℝ ↦ Real.exp (-x * t ^ 2) by fun_prop).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq hb)
    hcont_d.aestronglyMeasurable
    hbound
    (integrable_mul_exp_neg_sq (half_pos hb)).2
    hdiff).2
  have hderiv_rhs : HasDerivAt (fun x : ℝ ↦ Real.sqrt (Real.pi / x))
      (-(1 / (2 * (c / 2))) * Real.sqrt (Real.pi / (c / 2))) (c / 2) := by
    have hdiv' : HasDerivAt (fun x : ℝ ↦ Real.pi / x) (-(Real.pi / (c / 2) ^ 2)) (c / 2) := by
      have h := (hasDerivAt_inv hb.ne').const_mul Real.pi
      simp only [← div_eq_mul_inv, mul_neg] at h
      exact h
    have hs := hdiv'.sqrt (div_pos Real.pi_pos hb).ne'
    refine hs.congr_deriv ?_
    have hsq : Real.sqrt (Real.pi / (c / 2)) * Real.sqrt (Real.pi / (c / 2)) =
        Real.pi / (c / 2) := Real.mul_self_sqrt (div_pos Real.pi_pos hb).le
    have hrt_pos : 0 < Real.sqrt (Real.pi / (c / 2)) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hrt_pos.ne')
    calc -(Real.pi / (c / 2) ^ 2) / (2 * Real.sqrt (Real.pi / (c / 2))) *
            (2 * Real.sqrt (Real.pi / (c / 2)))
        = -(Real.pi / (c / 2) ^ 2) :=
          div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hrt_pos.ne')
      _ = -(1 / (c / 2)) * (Real.pi / (c / 2)) := by
          ring
      _ = -(1 / (c / 2)) * (Real.sqrt (Real.pi / (c / 2)) * Real.sqrt (Real.pi / (c / 2))) := by
          rw [hsq]
      _ = -(1 / (2 * (c / 2))) * Real.sqrt (Real.pi / (c / 2)) *
            (2 * Real.sqrt (Real.pi / (c / 2))) := by
          ring
  have hderiv_gauss : HasDerivAt (fun x : ℝ ↦ ∫ t : ℝ, Real.exp (-x * t ^ 2))
      (-(1 / (2 * (c / 2))) * Real.sqrt (Real.pi / (c / 2))) (c / 2) := by
    refine hderiv_rhs.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hb] with x _
    exact integral_gaussian x
  have heq_d := hderiv_int.unique hderiv_gauss
  have hneg_pull : (∫ t : ℝ, -t ^ 2 * Real.exp (-(c / 2) * t ^ 2)) =
      -∫ t : ℝ, t ^ 2 * Real.exp (-(c / 2) * t ^ 2) := by
    simp only [neg_mul, integral_neg]
  rw [hneg_pull, ← integral_gaussian (c / 2)] at heq_d
  have hrew1 : (∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      ∫ t : ℝ, t ^ 2 * Real.exp (-(c / 2) * t ^ 2) := by
    congr 1
    funext t
    ring_nf
  have hrew2 : (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      ∫ t : ℝ, Real.exp (-(c / 2) * t ^ 2) := by
    congr 1
    funext t
    ring_nf
  have h2b : 2 * (c / 2) = c := by ring
  rw [hrew1, hrew2]
  rw [h2b] at heq_d
  linarith

private lemma integrable_gauss_moments_hd {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) ∧
    Integrable (fun t : ℝ ↦ t * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) ∧
    Integrable (fun t : ℝ ↦ t * t * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) := by
  have hfun : ∀ t : ℝ, -(1 / 2 : ℝ) * c * t ^ 2 = -(c / 2) * t ^ 2 := fun t ↦ by ring
  simp only [hfun, ← sq]
  exact ⟨integrable_exp_neg_mul_sq (half_pos hc), (integrable_mul_exp_neg_sq (half_pos hc)).1,
    (integrable_mul_exp_neg_sq (half_pos hc)).2⟩

/-- **MGF2c (`gaussian_multidim_two_point_eq_inv`):**
    For every symmetric coercive matrix `Q : Matrix I I ℝ` (`0 < c_min`) and coordinates `x, y : I`,
    the unnormalized two-point Gaussian correlation equals `(Q⁻¹ x y) * multidimGaussZ Q`. -/
theorem gaussian_multidim_two_point_eq_inv {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (x y : I) :
    (∫ v : I → ℝ, v x * v y * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      Q⁻¹ x y * multidimGaussZ Q := by
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data Q hQ
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hQ.eigenvalues
  have hQ_diag : Q = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hlam_pos : ∀ i : I, 0 < lam i := by
    intro i
    have h1 := hcoerc (U.mulVec (Pi.single i 1))
    rw [hQ_diag, quadFormMat_mulVec_spectral_hd hUtU lam (Pi.single i 1)] at h1
    have hnorm : (∑ j : I, (U.mulVec (Pi.single i 1) j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec (Pi.single i 1) j) ^ 2) =
          dotProduct (U.mulVec (Pi.single i 1)) (U.mulVec (Pi.single i 1)) := by
        unfold dotProduct
        exact Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, dotProduct_orthogonal_mulVec_hd hUtU, single_dotProduct, Pi.single_eq_same,
        mul_one]
    have hrhs : (∑ j : I, lam j * ((Pi.single i (1 : ℝ) : I → ℝ) j) ^ 2) = lam i := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_pow, mul_one]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, zero_pow two_ne_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hnorm, mul_one, hrhs] at h1
    exact lt_of_lt_of_le hc h1
  have hexp : ∀ u : I → ℝ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (U.mulVec u)) =
      ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2) := by
    intro u
    rw [hQ_diag, quadFormMat_mulVec_spectral_hd hUtU lam u, Finset.mul_sum, ← Real.exp_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun m _ ↦ by ring)
  have hZ_prod : multidimGaussZ Q =
      ∏ m : I, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2) := by
    unfold multidimGaussZ
    rw [integral_comp_orthogonal_mulVec hUtU hUUt, integral_congr_ae (Eventually.of_forall hexp)]
    exact integral_fintype_prod_volume_eq_prod
      (fun (m : I) (t : ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2))
  have hfac : ∀ (k l : I) (u : I → ℝ),
      u k * u l * ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2) =
        ∏ m : I, ((if m = k then u m else 1) * (if m = l then u m else 1) *
          Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) := by
    intro k l u
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k), ite_eq_left (Finset.mem_univ l)]
  have hfac_int : ∀ m k l : I, Integrable (fun t : ℝ ↦ (if m = k then t else 1) *
      (if m = l then t else 1) * Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2)) := by
    intro m k l
    obtain ⟨h0, h1, h2⟩ := integrable_gauss_moments_hd (hlam_pos m)
    by_cases hmk : m = k <;> by_cases hml : m = l
    · simp only [ite_eq_left hmk, ite_eq_left hml]
      exact h2
    · simp only [ite_eq_left hmk, ite_eq_right hml, mul_one]
      exact h1
    · simp only [ite_eq_right hmk, ite_eq_left hml, one_mul]
      exact h1
    · simp only [ite_eq_right hmk, ite_eq_right hml, one_mul]
      exact h0
  have hPI : ∀ k l : I, Integrable (fun u : I → ℝ ↦ u k * u l *
      ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) := by
    intro k l
    have hprod : Integrable (fun u : I → ℝ ↦ ∏ m : I, ((if m = k then u m else 1) *
        (if m = l then u m else 1) * Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2))) :=
      Integrable.fintype_prod (f := fun (m : I) (t : ℝ) ↦ (if m = k then t else 1) *
        (if m = l then t else 1) * Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2))
        (μ := fun _ : I ↦ volume) fun m ↦ hfac_int m k l
    exact hprod.congr (Eventually.of_forall fun u ↦ (hfac k l u).symm)
  have hPE : ∀ k l : I, (∫ u : I → ℝ, u k * u l *
      ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) =
      if k = l then (lam k)⁻¹ * multidimGaussZ Q else 0 := by
    intro k l
    have h1 : (∫ u : I → ℝ, u k * u l *
        ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) =
        ∫ u : I → ℝ, ∏ m : I, ((if m = k then u m else 1) * (if m = l then u m else 1) *
          Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) :=
      integral_congr_ae (Eventually.of_forall (hfac k l))
    rw [h1, integral_fintype_prod_volume_eq_prod (fun (m : I) (t : ℝ) ↦
      (if m = k then t else 1) * (if m = l then t else 1) *
        Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2))]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, hZ_prod]
      calc (∏ m : I, ∫ t : ℝ, (if m = k then t else 1) * (if m = k then t else 1) *
            Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2))
          = ∏ m : I, ((if m = k then (lam k)⁻¹ else 1) *
              ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2)) := by
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            by_cases hmk : m = k
            · simp only [ite_eq_left hmk, ← sq]
              subst hmk
              rw [gaussian_one_dim_second_moment (hlam_pos m), one_div]
            · simp only [ite_eq_right hmk, one_mul]
        _ = (lam k)⁻¹ * ∏ m : I, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * lam m * t ^ 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]
    · rw [ite_eq_right hkl]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [ite_eq_right hkl, mul_one]
      exact gaussian_one_dim_odd_eq_zero
  have hexpand : ∀ u : I → ℝ, (U.mulVec u) x * (U.mulVec u) y *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (U.mulVec u)) =
      ∑ k : I, ∑ l : I, U x k * U y l *
        (u k * u l * ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) := by
    intro u
    rw [hexp u]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hQinv : Q⁻¹ = U * Matrix.diagonal (fun k : I ↦ (lam k)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Q * (U * Matrix.diagonal (fun k : I ↦ (lam k)⁻¹) * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun k : I ↦ (lam k)⁻¹) * Uᵀ := by
            rw [hQ_diag]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun k : I ↦ (lam k)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix I I ℝ) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun k : I ↦ lam k * (lam k)⁻¹) = fun _ : I ↦ (1 : ℝ) := by
              funext k
              exact mul_inv_cancel₀ (hlam_pos k).ne'
            rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  rw [integral_comp_orthogonal_mulVec hUtU hUUt]
  calc (∫ u : I → ℝ, (U.mulVec u) x * (U.mulVec u) y *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (U.mulVec u)))
      = ∫ u : I → ℝ, ∑ k : I, ∑ l : I, U x k * U y l *
          (u k * u l * ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2)) :=
        integral_congr_ae (Eventually.of_forall hexpand)
    _ = ∑ k : I, ∑ l : I, U x k * U y l * ∫ u : I → ℝ,
          u k * u l * ∏ m : I, Real.exp (-(1 / 2 : ℝ) * lam m * (u m) ^ 2) := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ
          fun l _ ↦ (hPI k l).const_mul (U x k * U y l)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun l _ ↦ (hPI k l).const_mul (U x k * U y l)]
        exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    _ = ∑ k : I, U x k * U y k * ((lam k)⁻¹ * multidimGaussZ Q) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [hPE k, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = Q⁻¹ x y * multidimGaussZ Q := by
        rw [hQinv, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        ring

/-- **MGF2d (`concrete_nonTree_bochner_two_point_exp_decay`):**
    For `a > 0` and `beta > 0` the Gaussian two-point function of two intra-block modes `x, y`
    under `Q = beta • nonTreeHessMat Nc a` equals `Q⁻¹ x y` and is bounded by
    `(2 / (beta * nonTreeCoercivityConst a)) * exp(-nonTreeCTRate a * cellInfDist Nc x y)`. -/
theorem concrete_nonTree_bochner_two_point_exp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (x y : Site4D Nc × CellNonTreeIdx) :
    let Q := β • nonTreeHessMat Nc a
    0 < multidimGaussZ Q ∧
    (∫ v : Site4D Nc × CellNonTreeIdx → ℝ,
        v x * v y * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q = Q⁻¹ x y ∧
    |(∫ v : Site4D Nc × CellNonTreeIdx → ℝ,
        v x * v y * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q| ≤
      (2 / (β * nonTreeCoercivityConst a)) *
        Real.exp (-nonTreeCTRate a * cellInfDist Nc x y) := by
  intro Q
  have hc_pos : 0 < β * nonTreeCoercivityConst a := mul_pos hβ (nonTreeCoercivityConst_pos ha)
  have hQh : Q.IsHermitian := by
    have hH : (nonTreeHessMat Nc a)ᴴ = nonTreeHessMat Nc a := nonTreeHessMat_isHermitian Nc a
    change (β • nonTreeHessMat Nc a)ᴴ = β • nonTreeHessMat Nc a
    rw [Matrix.conjTranspose_smul, hH, star_trivial]
  have hco : ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      (β * nonTreeCoercivityConst a) * (∑ i, (v i) ^ 2) ≤ quadFormMat Q v := by
    intro v
    change (β * nonTreeCoercivityConst a) * (∑ i, (v i) ^ 2) ≤
      quadFormMat (β • nonTreeHessMat Nc a) v
    rw [quadFormMat_smul_hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha v).1 hβ.le
  obtain ⟨hd_pos, -, hz_eq⟩ := gaussian_multidim_integral_eq_det Q hQh hc_pos hco
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hz_pos : 0 < multidimGaussZ Q := by
    rw [hz_eq]
    exact div_pos (pow_pos h2pi_pos _) (Real.sqrt_pos.mpr hd_pos)
  have hwick := gaussian_multidim_two_point_eq_inv Q hQh hc_pos hco x y
  have hdiv : (∫ v : Site4D Nc × CellNonTreeIdx → ℝ,
      v x * v y * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q = Q⁻¹ x y := by
    rw [hwick, mul_div_cancel_right₀ _ hz_pos.ne']
  refine ⟨hz_pos, hdiv, ?_⟩
  rw [hdiv]
  exact (nonTreeHessMat_inv_exp_decay (Nc := Nc) ha hβ).2 x y

/-! ## Variance inequalities on an interval and under two comparable weights -/

/-- **IBH4a (`brascampLieb_centered_interval_le`):**
    On `[a_lo, b_hi]` (`a_lo <= b_hi`), for a potential `u` with `u'' x >= c_bl > 0` and a
    `C^1` function `g` with `∫ x in a_lo..b_hi, g x * exp(-u x) = 0`,
    `∫ x in a_lo..b_hi, (g x)^2 * exp(-u x) <= ∫ x in a_lo..b_hi, ((g' x)^2 / u'' x) * exp(-u x)`
    `<= (1 / c_bl) * ∫ x in a_lo..b_hi, (g' x)^2 * exp(-u x)`. -/
theorem brascampLieb_centered_interval_le
    {a_lo b_hi c_bl : ℝ} (hab : a_lo ≤ b_hi) (hc_bl : 0 < c_bl)
    {u u' u'' g g' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hg : Continuous g) (hg' : Continuous g')
    (hdu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hdu' : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (hdg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hconv : ∀ x : ℝ, c_bl ≤ u'' x)
    (hmean0 : (∫ x in a_lo..b_hi, g x * Real.exp (-u x)) = 0) :
    (∫ x in a_lo..b_hi, (g x) ^ 2 * Real.exp (-u x)) ≤
      (∫ x in a_lo..b_hi, ((g' x) ^ 2 / u'' x) * Real.exp (-u x)) ∧
    (∫ x in a_lo..b_hi, ((g' x) ^ 2 / u'' x) * Real.exp (-u x)) ≤
      (1 / c_bl) * (∫ x in a_lo..b_hi, (g' x) ^ 2 * Real.exp (-u x)) := by
  have hu''_pos : ∀ x : ℝ, 0 < u'' x := fun x ↦ lt_of_lt_of_le hc_bl (hconv x)
  have hu''_ne : ∀ x : ℝ, u'' x ≠ 0 := fun x ↦ (hu''_pos x).ne'
  have hexp_cont : Continuous (fun x ↦ Real.exp (-u x)) := hu.neg.rexp
  have hE_cont : Continuous (fun x ↦ Real.exp (u x)) := hu.rexp
  have hf_cont : Continuous (fun t ↦ g t * Real.exp (-u t)) := hg.mul hexp_cont
  let H : ℝ → ℝ := fun x ↦ ∫ t in a_lo..x, g t * Real.exp (-u t)
  have hH_a : H a_lo = 0 := intervalIntegral.integral_same
  have hH_b : H b_hi = 0 := hmean0
  have hdH : ∀ x : ℝ, HasDerivAt H (g x * Real.exp (-u x)) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable a_lo x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hdH x).continuousAt
  let Ψ' : ℝ → ℝ := fun x ↦
    ((u' x * (H x * Real.exp (u x)) + g x) ^ 2 +
      u'' x * (H x * Real.exp (u x) + g' x / u'' x) ^ 2 -
      (g' x) ^ 2 / u'' x + (g x) ^ 2) * Real.exp (-u x)
  have hdΨ : ∀ x : ℝ,
      HasDerivAt (fun y ↦ u' y * (H y * H y) * Real.exp (u y) + 2 * H y * g y) (Ψ' x) x := by
    intro x
    have hHH : HasDerivAt (fun y ↦ H y * H y) _ x := (hdH x).mul (hdH x)
    have h1 : HasDerivAt (fun y ↦ u' y * (H y * H y)) _ x := (hdu' x).mul hHH
    have h2 : HasDerivAt (fun y ↦ u' y * (H y * H y) * Real.exp (u y)) _ x :=
      h1.mul (hdu x).exp
    have h3 : HasDerivAt (fun y ↦ 2 * H y * g y) _ x := ((hdH x).const_mul 2).mul (hdg x)
    refine (h2.add h3).congr_deriv ?_
    have hEe : Real.exp (u x) * Real.exp (-u x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hp : u'' x * (u'' x)⁻¹ = 1 := mul_inv_cancel₀ (hu''_ne x)
    simp only [Ψ']
    linear_combination (-(u' x ^ 2 * (H x * H x) * Real.exp (u x) +
        u'' x * (H x * H x) * Real.exp (u x) + 2 * H x * g' x * (u'' x * (u'' x)⁻¹))) * hEe +
      (-(2 * H x * g' x + g' x ^ 2 * (u'' x)⁻¹ * Real.exp (-u x))) * hp
  have hΨ'_cont : Continuous Ψ' := by
    have hq : Continuous (fun x ↦ g' x / u'' x) := hg'.div hu'' hu''_ne
    have hq2 : Continuous (fun x ↦ (g' x) ^ 2 / u'' x) := (hg'.pow 2).div hu'' hu''_ne
    have hHE : Continuous (fun x ↦ H x * Real.exp (u x)) := hH_cont.mul hE_cont
    exact ((((((hu'.mul hHE).add hg).pow 2).add (hu''.mul ((hHE.add hq).pow 2))).sub hq2).add
      (hg.pow 2)).mul hexp_cont
  have hint_zero : (∫ x in a_lo..b_hi, Ψ' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdΨ x)
      (hΨ'_cont.intervalIntegrable a_lo b_hi), hH_a, hH_b]
    ring
  have hpt_le : ∀ x ∈ Set.Icc a_lo b_hi,
      (g x) ^ 2 * Real.exp (-u x) - ((g' x) ^ 2 / u'' x) * Real.exp (-u x) ≤ Ψ' x := by
    intro x _
    have hsq_nn : 0 ≤ ((u' x * (H x * Real.exp (u x)) + g x) ^ 2 +
        u'' x * (H x * Real.exp (u x) + g' x / u'' x) ^ 2) * Real.exp (-u x) :=
      mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (hu''_pos x).le (sq_nonneg _)))
        (Real.exp_pos _).le
    simp only [Ψ']
    linarith
  have h1_cont : Continuous (fun x ↦ (g x) ^ 2 * Real.exp (-u x)) := (hg.pow 2).mul hexp_cont
  have h2_cont : Continuous (fun x ↦ ((g' x) ^ 2 / u'' x) * Real.exp (-u x)) :=
    ((hg'.pow 2).div hu'' hu''_ne).mul hexp_cont
  have h3_cont : Continuous (fun x ↦ (g' x) ^ 2 * Real.exp (-u x)) := (hg'.pow 2).mul hexp_cont
  have hmono1 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((h1_cont.sub h2_cont).intervalIntegrable a_lo b_hi)
    (hΨ'_cont.intervalIntegrable a_lo b_hi) hpt_le
  rw [hint_zero] at hmono1
  simp only [Pi.sub_apply] at hmono1
  rw [intervalIntegral.integral_sub
    (h1_cont.intervalIntegrable a_lo b_hi) (h2_cont.intervalIntegrable a_lo b_hi)] at hmono1
  refine ⟨by linarith, ?_⟩
  have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hab
    (h2_cont.intervalIntegrable a_lo b_hi)
    ((h3_cont.const_mul (1 / c_bl)).intervalIntegrable a_lo b_hi)
    (fun x _ ↦ by
      have hdiv_le : (g' x) ^ 2 / u'' x ≤ (1 / c_bl) * (g' x) ^ 2 := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hc_bl (hconv x)
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos (-u x)).le
      linarith)
  rwa [intervalIntegral.integral_const_mul] at hmono2

/-- **IBH4b (`brascampLieb_interval_var_le`):**
    On any nonempty interval `a_lo < b_hi` with a potential `u` satisfying `u'' x >= c_bl > 0`,
    every `C^1` observable `f` obeys `Var_u(f) <= (1 / c_bl) * E_u[(f')^2]`. -/
theorem brascampLieb_interval_var_le
    {a_lo b_hi c_bl : ℝ} (hab : a_lo < b_hi) (hc_bl : 0 < c_bl)
    {u u' u'' f f' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hf : Continuous f) (hf' : Continuous f')
    (hdu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hdu' : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hconv : ∀ x : ℝ, c_bl ≤ u'' x) :
    let Z := ∫ x in a_lo..b_hi, Real.exp (-u x)
    let μ := (∫ x in a_lo..b_hi, f x * Real.exp (-u x)) / Z
    0 < Z ∧
    (∫ x in a_lo..b_hi, (f x - μ) ^ 2 * Real.exp (-u x)) / Z ≤
      (1 / c_bl) * ((∫ x in a_lo..b_hi, (f' x) ^ 2 * Real.exp (-u x)) / Z) := by
  intro Z μ
  have hexp_cont : Continuous (fun x ↦ Real.exp (-u x)) := hu.neg.rexp
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    hexp_cont.continuousOn
  have hZ_ge : (b_hi - a_lo) * Real.exp (-u x₀) ≤ Z := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (continuous_const.intervalIntegrable a_lo b_hi)
      (hexp_cont.intervalIntegrable a_lo b_hi)
      (fun x hx ↦ hx₀ hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (Real.exp_pos _)) hZ_ge
  let g : ℝ → ℝ := fun x ↦ f x - μ
  have hg_cont : Continuous g := hf.sub continuous_const
  have hdg : ∀ x : ℝ, HasDerivAt g (f' x) x := fun x ↦ (hdf x).sub_const μ
  have hmean0 : (∫ x in a_lo..b_hi, g x * Real.exp (-u x)) = 0 := by
    have hsplit : (∫ x in a_lo..b_hi, (f x * Real.exp (-u x) - μ * Real.exp (-u x))) =
        (∫ x in a_lo..b_hi, f x * Real.exp (-u x)) -
          ∫ x in a_lo..b_hi, μ * Real.exp (-u x) :=
      intervalIntegral.integral_sub ((hf.mul hexp_cont).intervalIntegrable a_lo b_hi)
        ((hexp_cont.const_mul μ).intervalIntegrable a_lo b_hi)
    have hconst : (∫ x in a_lo..b_hi, μ * Real.exp (-u x)) = μ * Z :=
      intervalIntegral.integral_const_mul μ _
    have hμZ : μ * Z = ∫ x in a_lo..b_hi, f x * Real.exp (-u x) :=
      div_mul_cancel₀ _ hZ_pos.ne'
    calc (∫ x in a_lo..b_hi, g x * Real.exp (-u x))
        = ∫ x in a_lo..b_hi, (f x * Real.exp (-u x) - μ * Real.exp (-u x)) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            change (f x - μ) * Real.exp (-u x) = f x * Real.exp (-u x) - μ * Real.exp (-u x)
            ring
      _ = 0 := by rw [hsplit, hconst, hμZ, sub_self]
  obtain ⟨h1, h2⟩ := brascampLieb_centered_interval_le hab.le hc_bl hu hu' hu'' hg_cont hf'
    hdu hdu' hdg hconv hmean0
  refine ⟨hZ_pos, ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h1.trans h2) hZ_pos.le

/-- **MGF3a (`holley_stroock_var_le`):**
    On any measure space `(Ω, μ)`, if two nonnegative integrable densities `w₁, w₂` satisfy
    `m_lo * w₁ x ≤ w₂ x ≤ M_hi * w₁ x` (`0 < m_lo`, `0 < ∫ w₁ ∂μ`) and `F` has integrable square
    against both weights, then `Var_{w₂}(F) ≤ (M_hi / m_lo) * Var_{w₁}(F)`. -/
theorem holley_stroock_var_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w₁ w₂ F : Ω → ℝ} {m_lo M_hi : ℝ}
    (hm : 0 < m_lo) (hw₁_nn : ∀ x, 0 ≤ w₁ x) (hw₂_nn : ∀ x, 0 ≤ w₂ x)
    (hlo : ∀ x, m_lo * w₁ x ≤ w₂ x) (hhi : ∀ x, w₂ x ≤ M_hi * w₁ x)
    (hint_w₁ : Integrable w₁ μ) (hint_w₂ : Integrable w₂ μ)
    (hint_Fw₂ : Integrable (fun x ↦ F x * w₂ x) μ)
    (hint_sq₁ : Integrable (fun x ↦ (F x - (∫ y, F y * w₁ y ∂μ) / (∫ y, w₁ y ∂μ)) ^ 2 * w₁ x) μ)
    (hint_sq₂ : Integrable (fun x ↦ (F x - (∫ y, F y * w₁ y ∂μ) / (∫ y, w₁ y ∂μ)) ^ 2 * w₂ x) μ)
    (hint_var₂ : Integrable (fun x ↦ (F x - (∫ y, F y * w₂ y ∂μ) / (∫ y, w₂ y ∂μ)) ^ 2 * w₂ x) μ)
    (hZ₁ : 0 < ∫ x, w₁ x ∂μ) :
    let Z₁ := ∫ x, w₁ x ∂μ
    let Z₂ := ∫ x, w₂ x ∂μ
    let m₁ := (∫ x, F x * w₁ x ∂μ) / Z₁
    let m₂ := (∫ x, F x * w₂ x ∂μ) / Z₂
    0 < Z₂ ∧
    (∫ x, (F x - m₂) ^ 2 * w₂ x ∂μ) / Z₂ ≤
      (M_hi / m_lo) * ((∫ x, (F x - m₁) ^ 2 * w₁ x ∂μ) / Z₁) := by
  intro Z₁ Z₂ m₁ m₂
  have hZ₂_ge : m_lo * Z₁ ≤ Z₂ := by
    change m_lo * (∫ x, w₁ x ∂μ) ≤ ∫ x, w₂ x ∂μ
    rw [← integral_const_mul]
    exact integral_mono (hint_w₁.const_mul m_lo) hint_w₂ hlo
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le (mul_pos hm hZ₁) hZ₂_ge
  have hZ₂_nn : 0 ≤ ∫ x, w₂ x ∂μ := integral_nonneg hw₂_nn
  refine ⟨hZ₂_pos, ?_⟩
  have hopt : (∫ x, (F x - m₂) ^ 2 * w₂ x ∂μ) ≤ ∫ x, (F x - m₁) ^ 2 * w₂ x ∂μ := by
    have hpt : ∀ x, (F x - m₁) ^ 2 * w₂ x = (F x - m₂) ^ 2 * w₂ x +
        (2 * (m₂ - m₁) * (F x * w₂ x) + (-(2 * (m₂ - m₁) * m₂) + (m₂ - m₁) ^ 2) * w₂ x) :=
      fun x ↦ by ring
    have hint_rest : Integrable (fun x ↦ 2 * (m₂ - m₁) * (F x * w₂ x) +
        (-(2 * (m₂ - m₁) * m₂) + (m₂ - m₁) ^ 2) * w₂ x) μ :=
      (hint_Fw₂.const_mul _).add (hint_w₂.const_mul _)
    have hsplit : (∫ x, (F x - m₁) ^ 2 * w₂ x ∂μ) = (∫ x, (F x - m₂) ^ 2 * w₂ x ∂μ) +
        (2 * (m₂ - m₁) * (∫ x, F x * w₂ x ∂μ) +
          (-(2 * (m₂ - m₁) * m₂) + (m₂ - m₁) ^ 2) * ∫ x, w₂ x ∂μ) := by
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hint_var₂ hint_rest,
        integral_add (hint_Fw₂.const_mul _) (hint_w₂.const_mul _), integral_const_mul,
        integral_const_mul]
    have hm₂ : (∫ x, F x * w₂ x ∂μ) = m₂ * ∫ x, w₂ x ∂μ :=
      (div_mul_cancel₀ _ hZ₂_pos.ne').symm
    rw [hsplit, hm₂]
    nlinarith [mul_nonneg (sq_nonneg (m₂ - m₁)) hZ₂_nn]
  have hnum_le : (∫ x, (F x - m₁) ^ 2 * w₂ x ∂μ) ≤
      M_hi * ∫ x, (F x - m₁) ^ 2 * w₁ x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hint_sq₂ (hint_sq₁.const_mul M_hi) fun x ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hhi x) (sq_nonneg (F x - m₁))
    change (F x - m₁) ^ 2 * w₂ x ≤ M_hi * ((F x - m₁) ^ 2 * w₁ x)
    linarith
  have hM_nn : 0 ≤ M_hi := by
    have hint_hi : Z₂ ≤ M_hi * Z₁ := by
      change ∫ x, w₂ x ∂μ ≤ M_hi * ∫ x, w₁ x ∂μ
      rw [← integral_const_mul]
      exact integral_mono hint_w₂ (hint_w₁.const_mul M_hi) hhi
    nlinarith
  have hvar₁_nn : 0 ≤ ∫ x, (F x - m₁) ^ 2 * w₁ x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw₁_nn x)
  calc (∫ x, (F x - m₂) ^ 2 * w₂ x ∂μ) / Z₂
      ≤ (M_hi * ∫ x, (F x - m₁) ^ 2 * w₁ x ∂μ) / (m_lo * Z₁) :=
        div_le_div₀ (mul_nonneg hM_nn hvar₁_nn) (hopt.trans hnum_le) (mul_pos hm hZ₁) hZ₂_ge
    _ = (M_hi / m_lo) * ((∫ x, (F x - m₁) ^ 2 * w₁ x ∂μ) / Z₁) := by ring

/-- **MGF3b (`anharmonic_interval_brascampLieb_var_le`):**
    Combines `brascampLieb_interval_var_le` with `holley_stroock_var_le` on `[a_lo, b_hi]`: for a
    baseline `u'' ≥ c_bl > 0` and a continuous remainder `|R x| ≤ ε_anh`,
      `Var_{exp(-u - R)}(f) ≤ exp(2 * ε_anh) * (1 / c_bl) * E_{exp(-u)}[(f')^2]`. -/
theorem anharmonic_interval_brascampLieb_var_le
    {a_lo b_hi c_bl ε_anh : ℝ} (hab : a_lo < b_hi) (hc_bl : 0 < c_bl)
    {u u' u'' R f f' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hR : Continuous R) (hf : Continuous f) (hf' : Continuous f')
    (hdu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hdu' : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hconv : ∀ x : ℝ, c_bl ≤ u'' x)
    (hR_bd : ∀ x : ℝ, |R x| ≤ ε_anh) :
    let μ_int := volume.restrict (Set.Ioc a_lo b_hi)
    let w₁ := fun x : ℝ ↦ Real.exp (-u x)
    let w₂ := fun x : ℝ ↦ Real.exp (-u x - R x)
    let Z₁ := ∫ x, w₁ x ∂μ_int
    let Z₂ := ∫ x, w₂ x ∂μ_int
    let m₂ := (∫ x, f x * w₂ x ∂μ_int) / Z₂
    0 < Z₂ ∧
    (∫ x, (f x - m₂) ^ 2 * w₂ x ∂μ_int) / Z₂ ≤
      Real.exp (2 * ε_anh) * ((1 / c_bl) * ((∫ x, (f' x) ^ 2 * w₁ x ∂μ_int) / Z₁)) := by
  intro μ_int w₁ w₂ Z₁ Z₂ m₂
  obtain ⟨hZ_bl, hvar_bl⟩ := brascampLieb_interval_var_le hab hc_bl hu hu' hu'' hf hf'
    hdu hdu' hdf hconv
  have hint_eq : ∀ g : ℝ → ℝ, (∫ x in a_lo..b_hi, g x) = ∫ x, g x ∂μ_int :=
    fun _ ↦ intervalIntegral.integral_of_le hab.le
  rw [hint_eq] at hZ_bl
  simp only [hint_eq] at hvar_bl
  have hw₁_cont : Continuous w₁ := hu.neg.rexp
  have hw₂_cont : Continuous w₂ := (hu.neg.sub hR).rexp
  have hint_of_cont : ∀ g : ℝ → ℝ, Continuous g → Integrable g μ_int :=
    fun _ hg ↦ hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlo : ∀ x : ℝ, Real.exp (-ε_anh) * w₁ x ≤ w₂ x := by
    intro x
    change Real.exp (-ε_anh) * Real.exp (-u x) ≤ Real.exp (-u x - R x)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR_bd x)).2])
  have hhi : ∀ x : ℝ, w₂ x ≤ Real.exp ε_anh * w₁ x := by
    intro x
    change Real.exp (-u x - R x) ≤ Real.exp ε_anh * Real.exp (-u x)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR_bd x)).1])
  obtain ⟨hZ₂_pos, hhs⟩ := holley_stroock_var_le μ_int (Real.exp_pos (-ε_anh))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hlo hhi
    (hint_of_cont w₁ hw₁_cont) (hint_of_cont w₂ hw₂_cont)
    (hint_of_cont _ (hf.mul hw₂_cont))
    (hint_of_cont _ (((hf.sub continuous_const).pow 2).mul hw₁_cont))
    (hint_of_cont _ (((hf.sub continuous_const).pow 2).mul hw₂_cont))
    (hint_of_cont _ (((hf.sub continuous_const).pow 2).mul hw₂_cont))
    hZ_bl
  refine ⟨hZ₂_pos, ?_⟩
  have hrat : Real.exp ε_anh / Real.exp (-ε_anh) = Real.exp (2 * ε_anh) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hrat] at hhs
  exact hhs.trans (mul_le_mul_of_nonneg_left hvar_bl (Real.exp_pos _).le)

end

end Aperanton.IntraBlockHessianDecay4D
