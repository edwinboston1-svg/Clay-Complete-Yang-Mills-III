/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Iterated `3^{k(β)}` Dressed RG Descent, Post-Bulk `β ≥ 4 n^3` Center-Core Exclusion, and
# Compact-Window `[β_floor, β_IR]` Reduction of `(UNB)` (`IDDP1`–`IDDP4`)

`W = 0`: Reflection-plane Gaussian domination, Chernoff bounds, Fubini integration on compact
product groups, telescoping series, and completeness of `ℝ` are classical; only the concrete 4D
lattice weld and `62.41(2)` multi-step descent architecture are earned here.

## Resolution of Wave-10 Blueprint B-1 & Wave-11 Section B.2 / B.4(1)

1. **Post-bulk `β ≥ 30` (`SU(2)`) and `β ≥ 4 n^3` (`SU(n)`) center-core & antipodal exclusion
   (`IDDP1`, Eliminating Foils #4, #5, #6):**
   - On `SU2Group`, `charPlaq su2CenterNegOne = -2` (deficit `4`) whereas the center-blind `SO(3)`
     adjoint character `so3AdjointPlaq` obeys `so3AdjointPlaq su2CenterNegOne = so3AdjointPlaq 1`
     (`= 3`, Foil #5), and `GD3c` gives volume-free `wilsonProb4D ≤ exp(50 - 2 * β) ≤ exp(-10)` on
     `{charPlaq U_p ≤ 0}` for all `β ≥ 30` (paired with `su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1`
     excluding Foil #4).
   - On `SUNGroup n` (`2 ≤ n`), **every** nontrivial center element
     `z ∈ Subgroup.center (SUNGroup n)` (`z ≠ 1`) has fundamental deficit `8 / n ≤ n - charPlaq z`,
     **every** group element inside the intrinsic nontrivial center-core union
     `{∃ z ∈ Z(SU(n)), z ≠ 1 ∧ n - charPlaq (z⁻¹ * g) ≤ 1 / (50 * n)}` satisfies
     `7 / n ≤ n - charPlaq g` (proved without square roots via weighted AM-GM `(19 a - b)^2 ≥ 0`),
     and `GD3d` yields volume-free `wilsonProb4D ≤ exp(-7 * n^2)` and `≤ exp(-3 * n^2)` across all
     `β ≥ 4 * n^3` (excluding Foil #6 intermediate bulk coexistence).
2. **`62.41(2)` single-step `N = 3 M` Dobrushin obstruction & 1-step dressed-to-dressed `L = 3
   K_line` transfer (`IDDP2`):**
   - `singleStep_ratio3_oneLoop_violates_gradedKPDobrushin` proves both horns of the single-step
     `N = 3 M` dilemma: if `β_eff ≥ β - c_1 * log 3 - C_pert / β`, then `1 / 2 <
     gradedKPDobrushinAlpha` at large `β`, while at `a = 0` (`β_eff = 0`), `ASGK4a` forces fine
     `swapDefect4D ≤ 1 / 45`.
   - `klineDressedBlockedEffBoltzmann4D` and `klineDressedStep_partition_and_swapDefect_transfer`
     establish exact zero-dress Wilson recovery, Fubini partition conservation (`> 0`), and
     bulk-cancelling `3 * L ↦ L` `dressedSwapDefect4D` transfer (`|Δ| ≤ 2 * ε_h + ε_f`).
3. **`k(β)`-step `3^{k(β)} L ↦ L` asymptotic-freedom descent, Foil #1/`#3` refutations, and
   compact post-bulk `[β_floor, β_IR]` reduction of `(UNB)` (`IDDP3`):**
   - `af_linear_descent_invSq_sum_le_and_u1_5d_foils` proves the `k`-uniform inverse-square
     telescoping bound `∑_{j < k} C_step / β_j^2 ≤ C_step * (1 / β_IR^2 + 1 / (Δ * β_IR)) ≤
     1 / 500`, while refuting Foil #1 (`4D U(1)`, `Δ = 0` stalling) and Foil #3 (`5D SU(2)`,
     `β_{j+1} = 3 * (β_j - c_5d) → +∞`).
   - `unboundedCold_of_iteratedDressedDescent_and_postBulkWindow` proves by induction on
     `⌊(β - β_IR) / Δ⌋ + 1` that every `β ≥ β_IR` descends into `[β_floor, β_IR]` with drift
     `≤ 1 / 500`, turning `CompactPostBulkDressedColdHyp` (`1 / 50 + 1 / 500 = 11 / 500 ≤ 1 / 45`)
     into `UnboundedCold` across all 20 simple Lie families, complemented by the exact `FCCP4`
     post-bulk `↔` equivalence `unboundedCold_iff_postBulk_compact_window_divergent_slopes`.
4. **Concrete `SU(2)` & `#P1 SU(3)` anchor (`IDDP4`):**
   Unconditional `Rule 15.6` verification across `IDDP1`–`IDDP3` on `SU2Group`, `SUNGroup 2`, and
   `SUNGroup 3`, plus `¬ SimplyConnectedSpace (SONGroup 3)`.

## What this file does not prove

* `KlineIteratedDressedDescentSystem` and `CompactPostBulkDressedColdHyp` are conditional
  hypotheses: this file does not construct the multi-step curved small-field saddle fluctuation
  integrals unconditionally for 4D Wilson gauge theory, nor does it prove `dressedSwapDefect4D ≤
  1 / 50` across the compact post-bulk interval `[β_floor, β_IR]`.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved; the
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.PlaquetteChessboard4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

noncomputable section

/-! ## Section 1 (`IDDP1`): Post-Bulk Antipodal & Non-Trivial Center-Core Exponential Exclusion -/

/-- Center-blind `SO(3)` adjoint plaquette character `(charPlaq SU2Group su2FundRep g)^2 - 1`
(Foil #5: invariant under `g ↦ -g`, assigning zero action cost to `-I_2`). -/
def so3AdjointPlaq (g : SU2Group) : ℝ :=
  (charPlaq SU2Group su2FundRep g) ^ 2 - 1

/-- Nontrivial center element `-I_2 ∈ SU2Group`. -/
def su2CenterNegOne : SU2Group :=
  su2EquivSUN2.symm (sunScalarElem (-1 : ℂ) (by norm_num) (by norm_num))

/-- Explicit `k`-th center element `exp(2 π i k / n) • I_n ∈ SUNGroup n` (`k : Fin n`). -/
def sunCenterElem (n : ℕ) (k : Fin n) : SUNGroup n :=
  sunScalarElem (sunRoot n k) (sunRoot_pow n k) (sunRoot_norm n k)

/-- **`IDDP1a` (`su2_postBulk_negTrace_exp_le_and_so3_blind_foil`).**
Separates post-bulk `SU(2)` (`β ≥ 30`) from Foil #4 (Bhanot–Creutz mixed action) and Foil #5
(`SO(3)` center-blindness):
1. `charPlaq SU2Group su2FundRep su2CenterNegOne = -2` (maximal fundamental deficit `4`), whereas
   `so3AdjointPlaq su2CenterNegOne = so3AdjointPlaq 1 = 3` (zero adjoint deficit in `SO(3)`) and
   `su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1`;
2. On every 4D torus `N` with even sides `≥ 4` on `p`'s plane and `N ρ ≥ 2` on a third axis `ρ`,
   for every `30 ≤ β`, the negative-trace hemisphere `{charPlaq U_p ≤ 0}` has volume-free
   probability `≤ exp(50 - 2 * β) ≤ exp(-10)`. -/
theorem su2_postBulk_negTrace_exp_le_and_so3_blind_foil :
    charPlaq SU2Group su2FundRep su2CenterNegOne = -2 ∧
    so3AdjointPlaq su2CenterNegOne = 3 ∧
    so3AdjointPlaq 1 = 3 ∧
    su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1 ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
      {m₁ m₂ : ℕ}, N p.2.1.1 = 2 * m₁ → 2 ≤ m₁ → N p.2.1.2 = 2 * m₂ → 2 ≤ m₂ →
      ∀ (ρ : Fin 4), ρ ≠ p.2.1.1 → ρ ≠ p.2.1.2 → 2 ≤ N ρ →
      ∀ {β : ℝ}, 30 ≤ β →
        wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
          {U | charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0} ≤
            Real.exp (50 - 2 * β) ∧
        wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
          {U | charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0} ≤
            Real.exp (-10)) := by
  have hneg : charPlaq SU2Group su2FundRep su2CenterNegOne = -2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep su2CenterNegOne su2EquivSUN2 sunScalarElem
    simp [Matrix.trace, Matrix.diag]
  have hone : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hadj_neg : so3AdjointPlaq su2CenterNegOne = 3 := by
    unfold so3AdjointPlaq; rw [hneg]; norm_num
  have hadj_one : so3AdjointPlaq 1 = 3 := by
    unfold so3AdjointPlaq; rw [hone]; norm_num
  have hcurv : su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1 :=
    (unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}.2.1 1 0
      (u := 1 / 2) ⟨by norm_num, by norm_num⟩).2.2 le_rfl
  refine ⟨hneg, hadj_neg, hadj_one, hcurv, ?_⟩
  intro N _ p m₁ m₂ hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ β hβ30
  have hset : {U : Link4D N → SU2Group |
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0} =
      {U : Link4D N → SU2Group |
        (2 : ℝ) ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)} := by
    ext U
    constructor
    · intro (h : charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0)
      change (2 : ℝ) ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
      linarith
    · intro (h : (2 : ℝ) ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))
      change charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0
      linarith
  rw [hset]
  have hgd := su2_plaquette_largeField_exp50_4D p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    (by linarith : 0 < β) 2
  have hexp_eq : Real.exp 50 * Real.exp (-(β * 2)) = Real.exp (50 - 2 * β) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq] at hgd
  exact ⟨hgd, hgd.trans (Real.exp_le_exp.mpr (by linarith))⟩

private lemma sunRoot_re_eq_cos (n : ℕ) (k : Fin n) :
    (sunRoot n k).re = Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) := by
  unfold sunRoot
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))

private lemma sunCenterElem_charPlaq_eq (n : ℕ) (k : Fin n) :
    charPlaq (SUNGroup n) (sunFundRep n) (sunCenterElem n k) =
      (n : ℝ) * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) := by
  change (Matrix.trace ((sunCenterElem n k).1.1)).re = _
  rw [show ((sunCenterElem n k).1.1 : Matrix (Fin n) (Fin n) ℂ) =
      sunRoot n k • (1 : Matrix (Fin n) (Fin n) ℂ) from rfl,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
    sunRoot_re_eq_cos]
  ring

private lemma sunCenterElem_deficit_ge_eight_div {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    (hk0 : k.1 ≠ 0) :
    8 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (sunCenterElem n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
  have hk_le : (k.1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt : k.1 + 1 ≤ n := k.2
    have hc : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    push_cast at hc; linarith
  set α : ℝ := Real.pi * (k.1 : ℝ) / (n : ℝ)
  have hα_lo : Real.pi / (n : ℝ) ≤ α := by
    dsimp only [α]
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  have hα_hi : α ≤ Real.pi - Real.pi / (n : ℝ) := by
    dsimp only [α]
    have h1 : Real.pi * (k.1 : ℝ) ≤ Real.pi * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hk_le Real.pi_pos.le
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    have h3 : Real.pi * ((n : ℝ) - 1) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [h3] at h2
  set θ : ℝ := min α (Real.pi - α)
  have hθ_ge : Real.pi / (n : ℝ) ≤ θ := le_min hα_lo (by linarith)
  have hθ0 : 0 ≤ θ := (div_nonneg Real.pi_pos.le hn_pos.le).trans hθ_ge
  have hθ_pi2 : θ ≤ Real.pi / 2 := by
    have h1 : θ ≤ α := min_le_left _ _
    have h2 : θ ≤ Real.pi - α := min_le_right _ _
    linarith
  have hsin_eq : Real.sin θ = Real.sin α := by
    dsimp only [θ]
    rcases min_cases α (Real.pi - α) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
    · rw [heq, Real.sin_pi_sub]
  have hsin_lb : 2 / (n : ℝ) ≤ Real.sin α := by
    rw [← hsin_eq]
    have hjord : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ_pi2
    have hm : 2 / Real.pi * (Real.pi / (n : ℝ)) ≤ 2 / Real.pi * θ :=
      mul_le_mul_of_nonneg_left hθ_ge (by positivity)
    have hsimp : 2 / Real.pi * (Real.pi / (n : ℝ)) = 2 / (n : ℝ) := by
      field_simp [Real.pi_pos.ne', hn_pos.ne']
    rw [hsimp] at hm
    exact hm.trans hjord
  have hsin_sq : 4 / (n : ℝ) ^ 2 ≤ Real.sin α ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)) hsin_lb 2
    have h4 : (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) ^ 2 := by ring
    rwa [h4] at h
  have h2α : 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) = 2 * α := by dsimp only [α]; ring
  have hcos_id : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
    have hc2 := Real.cos_two_mul α
    have hsc := Real.sin_sq_add_cos_sq α
    linarith
  rw [sunCenterElem_charPlaq_eq, h2α]
  have hprod : (n : ℝ) - (n : ℝ) * Real.cos (2 * α) = (n : ℝ) * (2 * Real.sin α ^ 2) := by
    calc (n : ℝ) - (n : ℝ) * Real.cos (2 * α)
        = (n : ℝ) * (1 - Real.cos (2 * α)) := by ring
      _ = (n : ℝ) * (2 * Real.sin α ^ 2) := by rw [hcos_id]
  rw [hprod]
  have h8 : (n : ℝ) * (2 * (4 / (n : ℝ) ^ 2)) = 8 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  calc 8 / (n : ℝ)
      = (n : ℝ) * (2 * (4 / (n : ℝ) ^ 2)) := h8.symm
    _ ≤ (n : ℝ) * (2 * Real.sin α ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_sq zero_le_two) hn_pos.le

private lemma center_nontriv_iff_exists_sunCenterElem {n : ℕ} (hn : 2 ≤ n) (z : SUNGroup n) :
    (z ∈ Subgroup.center (SUNGroup n) ∧ z ≠ 1) ↔
      ∃ k : Fin n, k.1 ≠ 0 ∧ z = sunCenterElem n k := by
  constructor
  · rintro ⟨hz_mem, hz_ne⟩
    obtain ⟨ζ, hpow, _, hmat⟩ := (sun_mem_center_iff hn z).mp hz_mem
    obtain ⟨k, rfl⟩ := exists_sunRoot_of_pow_eq_one (by omega) hpow
    have hk0 : k.1 ≠ 0 := by
      intro hk_eq
      apply hz_ne
      apply sun_ext
      rw [hmat, sun_coe_one]
      have hr1 : sunRoot n k = 1 := by
        unfold sunRoot; rw [hk_eq]; simp
      rw [hr1, one_smul]
    refine ⟨k, hk0, sun_ext ?_⟩
    rw [hmat]; rfl
  · rintro ⟨k, hk0, rfl⟩
    refine ⟨(sun_mem_center_iff hn _).mpr
      ⟨sunRoot n k, sunRoot_pow n k, sunRoot_norm n k, rfl⟩, ?_⟩
    intro heq
    have hk_zero : k = ⟨0, by omega⟩ := by
      apply sunRoot_injective n
      have hmat := congrArg (fun x : SUNGroup n ↦ (x.1.1 : Matrix (Fin n) (Fin n) ℂ) ⟨0, by omega⟩
        ⟨0, by omega⟩) heq
      change (sunRoot n k • (1 : Matrix (Fin n) (Fin n) ℂ)) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (1 : Matrix (Fin n) (Fin n) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩ at hmat
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmat
      have hr0 : sunRoot n ⟨0, by omega⟩ = 1 := by unfold sunRoot; simp
      exact hmat.trans hr0.symm
    exact hk0 (congrArg Fin.val hk_zero)

private lemma sun_trace_core_deficit_ge_seven_div {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    (hk0 : k.1 ≠ 0) (g : SUNGroup n)
    (hcore : (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) ((sunCenterElem n k)⁻¹ * g) ≤
      1 / (50 * (n : ℝ))) :
    7 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) g := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set ω : ℂ := sunRoot n k
  set τ : ℂ := Matrix.trace g.1.1
  have hω_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have hn1 : ‖ω‖ = 1 := sunRoot_norm n k
    have hnsq : Complex.normSq ω = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
    rw [Complex.normSq_apply] at hnsq
    nlinarith
  have hτ_norm : ‖τ‖ ≤ (n : ℝ) := by
    dsimp only [τ]; rw [Matrix.trace]
    calc ‖∑ i : Fin n, Matrix.diag g.1.1 i‖
        ≤ ∑ i : Fin n, ‖g.1.1 i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ norm_entry_le_one_of_mem_unitaryGroup g.1.2 i i
      _ = (n : ℝ) := by simp
  have hτ_sq : τ.re ^ 2 + τ.im ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg τ) hτ_norm 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hω_gap : 8 ≤ (n : ℝ) ^ 2 * (1 - ω.re) := by
    have hcd := sunCenterElem_deficit_ge_eight_div hn k hk0
    have htr_z : charPlaq (SUNGroup n) (sunFundRep n) (sunCenterElem n k) = (n : ℝ) * ω.re := by
      rw [sunCenterElem_charPlaq_eq]; dsimp only [ω]; rw [sunRoot_re_eq_cos]
    rw [htr_z] at hcd
    have hm := mul_le_mul_of_nonneg_left hcd hn_pos.le
    have h8 : (n : ℝ) * (8 / (n : ℝ)) = 8 := by field_simp [hn_pos.ne']
    nlinarith
  have hinv_tr : charPlaq (SUNGroup n) (sunFundRep n) ((sunCenterElem n k)⁻¹ * g) =
      ω.re * τ.re + ω.im * τ.im := by
    change (Matrix.trace (((sunCenterElem n k)⁻¹ * g).1.1)).re = _
    have hmat : (((sunCenterElem n k)⁻¹ * g).1.1 : Matrix (Fin n) (Fin n) ℂ) =
        star ω • g.1.1 := by
      rw [sun_coe_mul, sun_coe_inv]
      change (ω • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * g.1.1 = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]
    rw [hmat, Matrix.trace_smul, smul_eq_mul]
    change (star ω * τ).re = _
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hinv_tr] at hcore
  have hball_prod : (n : ℝ) * ((n : ℝ) - (ω.re * τ.re + ω.im * τ.im)) ≤ 1 / 50 := by
    have hm := mul_le_mul_of_nonneg_left hcore hn_pos.le
    have hsimp : (n : ℝ) * (1 / (50 * (n : ℝ))) = 1 / 50 := by field_simp [hn_pos.ne']
    rwa [hsimp] at hm
  set dx1 : ℝ := τ.re - (n : ℝ) * ω.re
  set dy1 : ℝ := τ.im - (n : ℝ) * ω.im
  set dx2 : ℝ := (n : ℝ) - τ.re
  set dy2 : ℝ := -τ.im
  have hA : dx1 ^ 2 + dy1 ^ 2 ≤ 1 / 25 := by
    have hexp : dx1 ^ 2 + dy1 ^ 2 = (τ.re ^ 2 + τ.im ^ 2) + (n : ℝ) ^ 2 * (ω.re ^ 2 + ω.im ^ 2) -
        2 * (n : ℝ) * (ω.re * τ.re + ω.im * τ.im) := by dsimp only [dx1, dy1]; ring
    nlinarith
  have hsum_sq : 16 ≤ (dx1 + dx2) ^ 2 + (dy1 + dy2) ^ 2 := by
    have hexp : (dx1 + dx2) ^ 2 + (dy1 + dy2) ^ 2 =
        (n : ℝ) ^ 2 * (1 - 2 * ω.re + (ω.re ^ 2 + ω.im ^ 2)) := by
      dsimp only [dx1, dy1, dx2, dy2]; ring
    nlinarith
  have hB_lb : (361 : ℝ) / 25 ≤ dx2 ^ 2 + dy2 ^ 2 := by
    nlinarith [sq_nonneg (19 * dx1 - dx2), sq_nonneg (19 * dy1 - dy2)]
  have hB_ub : dx2 ^ 2 + dy2 ^ 2 ≤ 2 * (n : ℝ) * ((n : ℝ) - τ.re) := by
    have hexp : dx2 ^ 2 + dy2 ^ 2 = (n : ℝ) ^ 2 - 2 * (n : ℝ) * τ.re + (τ.re ^ 2 + τ.im ^ 2) := by
      dsimp only [dx2, dy2]; ring
    nlinarith
  have h14 : 14 ≤ 2 * (n : ℝ) * ((n : ℝ) - τ.re) := by linarith
  have h7 : 7 / (n : ℝ) ≤ (n : ℝ) - τ.re := by
    rw [div_le_iff₀ hn_pos]; linarith
  exact h7

/-- **`IDDP1b` (`sun_postBulk_centerCore_and_antipodal_exp_le`).**
Universal post-bulk `β ≥ 4 * n^3` center-vortex core & antipodal suppression on `SUNGroup n`
(`2 ≤ n`, eliminating Foil #6 `SU(n ≥ 5)` intermediate bulk coexistence above `β_floor(n) = 4 n^3`):
1. Exact trace `charPlaq (sunCenterElem n k) = n * cos(2 * π * k.1 / n)`;
2. Every nontrivial center element `z ∈ Subgroup.center (SUNGroup n)` (`z ≠ 1`) has fundamental
   plaquette deficit `8 / n ≤ n - charPlaq z`;
3. Every `g : SUNGroup n` within trace-core distance `1 / (50 * n)` of **any** nontrivial center
   element `z ∈ Subgroup.center (SUNGroup n)` (`z ≠ 1`) satisfies `7 / n ≤ n - charPlaq g`;
4. On every 4D torus `N` with even sides `≥ 4` on `p`'s plane and `N ρ ≥ 2` on a third axis `ρ`,
   for every `4 * n^3 ≤ β`, `wilsonProb4D` of `{8 / n ≤ n - charPlaq U_p}` is `≤ exp(-7 * n^2)` and
   `wilsonProb4D` of the intrinsic nontrivial center-core union is `≤ exp(-3 * n^2)`. -/
theorem sun_postBulk_centerCore_and_antipodal_exp_le {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : Fin n, charPlaq (SUNGroup n) (sunFundRep n) (sunCenterElem n k) =
      (n : ℝ) * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))) ∧
    (∀ z : SUNGroup n, z ∈ Subgroup.center (SUNGroup n) → z ≠ 1 →
      8 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) z) ∧
    (∀ g : SUNGroup n,
      (∃ z ∈ Subgroup.center (SUNGroup n), z ≠ 1 ∧
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (z⁻¹ * g) ≤ 1 / (50 * (n : ℝ))) →
      7 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) g) ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
      {m₁ m₂ : ℕ}, N p.2.1.1 = 2 * m₁ → 2 ≤ m₁ → N p.2.1.2 = 2 * m₂ → 2 ≤ m₂ →
      ∀ (ρ : Fin 4), ρ ≠ p.2.1.1 → ρ ≠ p.2.1.2 → 2 ≤ N ρ →
      ∀ {β : ℝ}, 4 * (n : ℝ) ^ 3 ≤ β →
        wilsonProb4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          {U | 8 / (n : ℝ) ≤
            (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p)} ≤
          Real.exp (-7 * (n : ℝ) ^ 2) ∧
        wilsonProb4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          {U | ∃ z ∈ Subgroup.center (SUNGroup n), z ≠ 1 ∧
            (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
              (z⁻¹ * plaquetteHolonomy4D U p) ≤ 1 / (50 * (n : ℝ))} ≤
          Real.exp (-3 * (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hz_def : ∀ z : SUNGroup n, z ∈ Subgroup.center (SUNGroup n) → z ≠ 1 →
      8 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) z := by
    intro z hz hne
    obtain ⟨k, hk0, rfl⟩ := (center_nontriv_iff_exists_sunCenterElem hn z).mp ⟨hz, hne⟩
    exact sunCenterElem_deficit_ge_eight_div hn k hk0
  have hcore_def : ∀ g : SUNGroup n,
      (∃ z ∈ Subgroup.center (SUNGroup n), z ≠ 1 ∧
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (z⁻¹ * g) ≤ 1 / (50 * (n : ℝ))) →
      7 / (n : ℝ) ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) g := by
    rintro g ⟨z, hz, hne, hc⟩
    obtain ⟨k, hk0, rfl⟩ := (center_nontriv_iff_exists_sunCenterElem hn z).mp ⟨hz, hne⟩
    exact sun_trace_core_deficit_ge_seven_div hn k hk0 g hc
  refine ⟨sunCenterElem_charPlaq_eq n, hz_def, hcore_def, ?_⟩
  intro N _ p m₁ m₂ hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ β hβ_fl
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_fl
  have hs := continuous_charPlaq (SUNGroup n) (sunFundRep n)
  have h1 : charPlaq (SUNGroup n) (sunFundRep n) 1 = (n : ℝ) := by
    unfold charPlaq ContUnitaryRep.char sunFundRep; simp [Matrix.trace, Matrix.diag]
  have hmom := sun_exp_plaquette_deficit_le_exp25nsq_4D n p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    hβ_pos hβ_pos.le le_rfl
  have hp8 : wilsonProb4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
      {U | 8 / (n : ℝ) ≤
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p)} ≤
      Real.exp (-7 * (n : ℝ) ^ 2) := by
    have hch := wilsonProb4D_deficit_le_of_expMoment hs β p
      (θ := β) (δ := 8 / (n : ℝ)) (K := Real.exp (25 * (n : ℝ) ^ 2)) hβ_pos.le
      (by rw [h1]; exact hmom)
    rw [h1, ← Real.exp_add] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hmul : 32 * (n : ℝ) ^ 2 ≤ β * (8 / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hβ_fl (by positivity : (0 : ℝ) ≤ 8 / (n : ℝ))
      have h32 : 4 * (n : ℝ) ^ 3 * (8 / (n : ℝ)) = 32 * (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      linarith
    linarith
  have hp_core : wilsonProb4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
      {U | ∃ z ∈ Subgroup.center (SUNGroup n), z ≠ 1 ∧
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
          (z⁻¹ * plaquetteHolonomy4D U p) ≤ 1 / (50 * (n : ℝ))} ≤
      Real.exp (-3 * (n : ℝ) ^ 2) := by
    set E_core : Set (Link4D N → SUNGroup n) :=
      {U | ∃ z ∈ Subgroup.center (SUNGroup n), z ≠ 1 ∧
        (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
          (z⁻¹ * plaquetteHolonomy4D U p) ≤ 1 / (50 * (n : ℝ))}
    have hE_eq : E_core = ⋃ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≠ 0),
        {U : Link4D N → SUNGroup n |
          (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
            ((sunCenterElem n k)⁻¹ * plaquetteHolonomy4D U p) ≤ 1 / (50 * (n : ℝ))} := by
      ext U
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨z, hz, hne, hc⟩
        obtain ⟨k, hk0, rfl⟩ := (center_nontriv_iff_exists_sunCenterElem hn z).mp ⟨hz, hne⟩
        exact ⟨k, hk0, hc⟩
      · rintro ⟨k, hk0, hc⟩
        obtain ⟨hz, hne⟩ := (center_nontriv_iff_exists_sunCenterElem hn _).mpr ⟨k, hk0, rfl⟩
        exact ⟨sunCenterElem n k, hz, hne, hc⟩
    have hE_meas : MeasurableSet E_core := by
      rw [hE_eq]
      refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
      refine (isClosed_le ?_ continuous_const).measurableSet
      exact continuous_const.sub (hs.comp (continuous_const.mul
        (continuous_plaquetteHolonomy4D (SUNGroup n) p)))
    have hFcont : Continuous (fun U : Link4D N → SUNGroup n ↦
        Real.exp (-(β * (7 / (n : ℝ)))) *
          Real.exp (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U p)))) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D (SUNGroup n) p)))))
    have hle := wilsonProb4D_le_ymExpect4D (SUNGroup n) hs β N hE_meas hFcont
      (fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
      (fun U hU ↦ by
        have h7 := hcore_def (plaquetteHolonomy4D U p) hU
        have h1' : (1 : ℝ) ≤ Real.exp (-(β * (7 / (n : ℝ))) +
            β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p))) :=
          Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left h7 hβ_pos.le])
        rwa [Real.exp_add] at h1')
    have hEq : ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ Real.exp (-(β * (7 / (n : ℝ)))) *
          Real.exp (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U p)))) =
        Real.exp (-(β * (7 / (n : ℝ)))) *
          ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
            (fun U ↦ Real.exp (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
              (plaquetteHolonomy4D U p)))) := by
      unfold ymExpect4D
      dsimp only
      have hcomm : ∀ U : Link4D N → SUNGroup n,
          wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U *
            (Real.exp (-(β * (7 / (n : ℝ)))) *
              Real.exp (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
                (plaquetteHolonomy4D U p)))) =
          Real.exp (-(β * (7 / (n : ℝ)))) *
            (wilsonBoltzmann4D (charPlaq (SUNGroup n) (sunFundRep n)) β U *
              Real.exp (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
                (plaquetteHolonomy4D U p)))) := fun _ ↦ by ring
      simp_rw [hcomm]
      rw [integral_const_mul, mul_div_assoc]
    have hbd := (hle.trans (le_of_eq hEq)).trans
      (mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le)
    rw [← Real.exp_add] at hbd
    refine hbd.trans (Real.exp_le_exp.mpr ?_)
    have hmul : 28 * (n : ℝ) ^ 2 ≤ β * (7 / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hβ_fl (by positivity : (0 : ℝ) ≤ 7 / (n : ℝ))
      have h28 : 4 * (n : ℝ) ^ 3 * (7 / (n : ℝ)) = 28 * (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      linarith
    linarith
  exact ⟨hp8, hp_core⟩

/-! ## Section 2 (`IDDP2`): Single-Step `N = 3 M` Obstruction & Dressed-to-Dressed Block Transfer -/

/-- Blocked coarse effective Boltzmann weight of a **dressed** fine measure
`dressedBoltzmann4D s β_f cr_f Φ_f` under `klineGlobalBlockKer4D G s a`. -/
def klineDressedBlockedEffBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (s : G → ℝ) (β_f cr_f : ℝ) (Φ_f : (Link4D N → G) → ℝ) (a : ℝ)
    (V : Link4D M → G) : ℝ :=
  ∫ U : Link4D N → G,
    dressedBoltzmann4D s β_f cr_f Φ_f U * klineGlobalBlockKer4D G s a U V ∂(linkHaar4D G N)

/-- **`IDDP2a` (`singleStep_ratio3_oneLoop_violates_gradedKPDobrushin`, `62.41(2)` Catch).**
Formalizes both horns of Wave-11 §B.2.1 showing why single-step `N = 3 M` Wilson-to-KP matching
cannot close `(UNB)` as `β → +∞`:
1. Whenever `0 < b`, `0 ≤ c₁`, `0 ≤ C_pert`, `max 1 (1 / (36 * b) + c₁ * Real.log 3 + C_pert) < β`,
   and `β - c₁ * Real.log 3 - C_pert / β ≤ β_eff`, **every** `c_rect : ℝ`, `0 ≤ A`, and `0 ≤ ρ < 1`
   violates `gradedKPDobrushinAlpha b β_eff c_rect A ρ ≤ 1 / 2` (`1 / 2 < gradedKPDobrushinAlpha`);
2. Conversely, setting `a = 0` (`β_eff = 0, c_rect = 0, w = 0`) requires the fine lattice
   **already** to satisfy `swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45`. -/
theorem singleStep_ratio3_oneLoop_violates_gradedKPDobrushin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {b c₁ C_pert β β_eff : ℝ}, 0 < b → 0 ≤ c₁ → 0 ≤ C_pert →
      max 1 (1 / (36 * b) + c₁ * Real.log 3 + C_pert) < β →
      β - c₁ * Real.log 3 - C_pert / β ≤ β_eff →
      ∀ (c_rect A ρ : ℝ), 0 ≤ A → 0 ≤ ρ → ρ < 1 →
        1 / 2 < gradedKPDobrushinAlpha b β_eff c_rect A ρ) ∧
    (∀ (L_half : ℕ) [NeZero L_half] {β c_bulk η_h η_f : ℝ},
      1 ≤ β → 2 * η_h + η_f ≤ 11 / 720 →
      (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
        |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
            (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
            β 0 (klineBalabanEpsilon4D d L_half β) V_h) -
          c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ)| ≤ η_h) →
      (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
        |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
            (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
            β 0 (klineBalabanEpsilon4D d L_half β) V_f) -
          c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ)| ≤ η_f) →
      swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45) := by
  refine ⟨?_, fun L_half _ β c_bulk η_h η_f hβ1 hη hm_h hm_f ↦
    ((klineZeroWire_antiCheat_requires_fineCold_4D F).2 L_half hβ1 hη hm_h hm_f).1⟩
  intro b c₁ C_pert β β_eff hb hc₁ hCp hβ_gt hβ_eff c_rect A ρ hA hρ0 hρ1
  have hβ1 : 1 < β := lt_of_le_of_lt (le_max_left _ _) hβ_gt
  have hβ_thr : 1 / (36 * b) + c₁ * Real.log 3 + C_pert < β :=
    lt_of_le_of_lt (le_max_right _ _) hβ_gt
  have hdiv_le : C_pert / β ≤ C_pert := div_le_self hCp hβ1.le
  have hβ_eff_gt : 1 / (36 * b) < β_eff := by linarith
  have hβ_eff_pos : 0 < β_eff := lt_trans (by positivity) hβ_eff_gt
  unfold gradedKPDobrushinAlpha
  rw [abs_of_pos hβ_eff_pos]
  have hrect_nn : 0 ≤ 90 * b * |c_rect| := by positivity
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hkp_nn : 0 ≤ 82575360 * A * ρ / (1 - ρ) ^ 9 := by positivity
  have hmul : 1 / 2 < 18 * b * β_eff := by
    have hm := mul_lt_mul_of_pos_left hβ_eff_gt (by positivity : 0 < 18 * b)
    have hsimp : 18 * b * (1 / (36 * b)) = 1 / 2 := by field_simp [hb.ne']; ring
    rwa [hsimp] at hm
  linarith

private lemma continuous_klineGlobalBlockKer4D_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    Continuous (fun p : (Link4D M → G) × (Link4D N → G) ↦ klineGlobalBlockKer4D G s a p.2 p.1) := by
  unfold klineGlobalBlockKer4D
  refine continuous_finsetProd _ fun b _ ↦ ?_
  have hraw : Continuous (fun U : Link4D N → G ↦ raw3LinkLineProd4D U b) := by
    unfold raw3LinkLineProd4D
    let x0 : Site4D N := fun ν ↦ ((3 * (b.1 ν).val : ℕ) : ZMod (N ν))
    let x1 : Site4D N := shiftSite4D x0 b.2
    let x2 : Site4D N := shiftSite4D x1 b.2
    exact ((continuous_apply (x0, b.2)).mul (continuous_apply (x1, b.2))).mul
      (continuous_apply (x2, b.2))
  exact (Real.continuous_exp.comp (continuous_const.mul
    (hs.comp (((continuous_apply b).comp continuous_fst).inv.mul
      (hraw.comp continuous_snd))))).div_const _

private lemma continuous_dressedBoltzmann4D_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β cr : ℝ) {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (dressedBoltzmann4D s β cr Φ) := by
  unfold dressedBoltzmann4D symanzikPolymerTilt symanzikRectAction4D
  refine (continuous_wilsonBoltzmann4D G hs β).mul (Real.continuous_exp.comp ?_)
  refine (continuous_const.mul ?_).add hΦ
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
  unfold rect1x2Holonomy4D
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  exact (((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
    (continuous_apply (x_2μ, ν))).mul
    (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
    (continuous_apply (x, ν)).inv

private lemma dressedPartition4D_sandwich_log_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] {s : G → ℝ} (hs : Continuous s)
    (c_bulk β_c cr_c ε : ℝ) {Φ_c : (Link4D M → G) → ℝ} (hΦ_c : Continuous Φ_c)
    {Z_eff : (Link4D M → G) → ℝ} (hint_Z : Integrable Z_eff (linkHaar4D G M))
    (hZ_pos : ∀ V, 0 < Z_eff V)
    (hZ_int_pos : 0 < ∫ V : Link4D M → G, Z_eff V ∂(linkHaar4D G M))
    (hm : ∀ V : Link4D M → G,
      |Real.log (Z_eff V) -
        (c_bulk * (Fintype.card (Site4D M) : ℝ) +
          Real.log (dressedBoltzmann4D s β_c cr_c Φ_c V))| ≤ ε) :
    0 < dressedPartition4D G s β_c cr_c M Φ_c ∧
    |Real.log (∫ V : Link4D M → G, Z_eff V ∂(linkHaar4D G M)) -
      (c_bulk * (Fintype.card (Site4D M) : ℝ) +
        Real.log (dressedPartition4D G s β_c cr_c M Φ_c))| ≤ ε := by
  have hZc_cont := continuous_dressedBoltzmann4D_aux G hs β_c cr_c hΦ_c
  have hZc_pos_pt : ∀ V : Link4D M → G, 0 < dressedBoltzmann4D s β_c cr_c Φ_c V := fun V ↦
    mul_pos (wilsonBoltzmann4D_pos s β_c V) (Real.exp_pos _)
  have hZc_int_pos : 0 < dressedPartition4D G s β_c cr_c M Φ_c := by
    obtain ⟨V₀, _, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hZc_cont.continuousOn
    have hint := integrable_continuous_linkHaar4D G hZc_cont
    have hle := integral_mono (integrable_const _) hint (fun V ↦ hV₀ (Set.mem_univ V))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hZc_pos_pt V₀) hle
  set B : ℝ := Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ))
  have hB_pos : 0 < B := Real.exp_pos _
  have hlo_pt : ∀ V : Link4D M → G,
      Real.exp (-ε) * (B * dressedBoltzmann4D s β_c cr_c Φ_c V) ≤ Z_eff V := by
    intro V
    have h1 := (abs_le.mp (hm V)).1
    have h2 : c_bulk * (Fintype.card (Site4D M) : ℝ) +
        Real.log (dressedBoltzmann4D s β_c cr_c Φ_c V) - ε ≤ Real.log (Z_eff V) := by linarith
    have h3 := Real.exp_le_exp.mpr h2
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (hZc_pos_pt V),
      Real.exp_log (hZ_pos V)] at h3
    dsimp only [B]; linarith
  have hhi_pt : ∀ V : Link4D M → G,
      Z_eff V ≤ Real.exp ε * (B * dressedBoltzmann4D s β_c cr_c Φ_c V) := by
    intro V
    have h1 := (abs_le.mp (hm V)).2
    have h2 : Real.log (Z_eff V) ≤ c_bulk * (Fintype.card (Site4D M) : ℝ) +
        Real.log (dressedBoltzmann4D s β_c cr_c Φ_c V) + ε := by linarith
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_add, Real.exp_log (hZc_pos_pt V),
      Real.exp_log (hZ_pos V)] at h3
    dsimp only [B]; linarith
  have hint_c := integrable_continuous_linkHaar4D G hZc_cont
  have hlo_int : Real.exp (-ε) * (B * dressedPartition4D G s β_c cr_c M Φ_c) ≤
      ∫ V : Link4D M → G, Z_eff V ∂(linkHaar4D G M) := by
    have h := integral_mono ((hint_c.const_mul B).const_mul (Real.exp (-ε))) hint_Z hlo_pt
    rwa [integral_const_mul, integral_const_mul] at h
  have hhi_int : (∫ V : Link4D M → G, Z_eff V ∂(linkHaar4D G M)) ≤
      Real.exp ε * (B * dressedPartition4D G s β_c cr_c M Φ_c) := by
    have h := integral_mono hint_Z ((hint_c.const_mul B).const_mul (Real.exp ε)) hhi_pt
    rwa [integral_const_mul, integral_const_mul] at h
  have hlo_log := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hB_pos hZc_int_pos)) hlo_int
  have hhi_log := Real.log_le_log hZ_int_pos hhi_int
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hB_pos hZc_int_pos).ne',
    Real.log_mul hB_pos.ne' hZc_int_pos.ne', Real.log_exp, Real.log_exp] at hlo_log hhi_log
  exact ⟨hZc_int_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **`IDDP2b` (`klineDressedStep_partition_and_swapDefect_transfer`).**
Exact 1-step dressed-to-dressed `L = 3 K_line` RG identities:
1. Zero-dress Wilson recovery (`klineDressedBlockedEffBoltzmann4D ... 0 (fun _ ↦ 0) =
   klineBlockedEffBoltzmann4D` and `dressedSwapDefect4D ... 0 L (fun _ ↦ 0) (fun _ ↦ 0) =
   swapDefect4D ... L`);
2. Strict positivity & exact Fubini partition conservation
   `∫ V, klineDressedBlockedEffBoltzmann4D ... V dV = dressedPartition4D G s β_f cr_f N Φ_f > 0`;
3. Exact `3 * L ↦ L` bulk-cancelling `dressedSwapDefect4D` transfer (`2 * 8 L^4 = 16 L^4`):
   `|dressedSwapDefect4D ... (3 * L) - dressedSwapDefect4D ... L| ≤ 2 * ε_h + ε_f`. -/
theorem klineDressedStep_partition_and_swapDefect_transfer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    (∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (β a : ℝ) (V : Link4D M → G),
      klineDressedBlockedEffBoltzmann4D G (N := N) s β 0 (fun _ ↦ 0) a V =
        klineBlockedEffBoltzmann4D G (N := N) s β a V) ∧
    (∀ (L : ℕ) [NeZero L] {β : ℝ}, 0 ≤ β →
      dressedSwapDefect4D G s β 0 L (fun _ ↦ 0) (fun _ ↦ 0) = swapDefect4D G s β L) ∧
    (∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)],
      (∀ μ, N μ = 3 * M μ) → ∀ (β_f cr_f a : ℝ) {Φ_f : (Link4D N → G) → ℝ},
      Continuous Φ_f →
      (∀ V : Link4D M → G, 0 < klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V) ∧
      0 < dressedPartition4D G s β_f cr_f N Φ_f ∧
      (∫ V : Link4D M → G, klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V
        ∂(linkHaar4D G M)) = dressedPartition4D G s β_f cr_f N Φ_f) ∧
    (∀ (L : ℕ) [NeZero L] (β_f cr_f β_c cr_c a c_bulk ε_h ε_f : ℝ)
      {Φ_fh : (Link4D (boxHalf4D (3 * L)) → G) → ℝ}
      {Φ_ff : (Link4D (boxFull4D (3 * L)) → G) → ℝ}
      {Φ_ch : (Link4D (boxHalf4D L) → G) → ℝ}
      {Φ_cf : (Link4D (boxFull4D L) → G) → ℝ},
      Continuous Φ_fh → Continuous Φ_ff → Continuous Φ_ch → Continuous Φ_cf →
      (∀ V_h : Link4D (boxHalf4D L) → G,
        |Real.log (klineDressedBlockedEffBoltzmann4D G
            (N := boxHalf4D (3 * L)) (M := boxHalf4D L) s β_f cr_f Φ_fh a V_h) -
          (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) +
            Real.log (dressedBoltzmann4D s β_c cr_c Φ_ch V_h))| ≤ ε_h) →
      (∀ V_f : Link4D (boxFull4D L) → G,
        |Real.log (klineDressedBlockedEffBoltzmann4D G
            (N := boxFull4D (3 * L)) (M := boxFull4D L) s β_f cr_f Φ_ff a V_f) -
          (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ) +
            Real.log (dressedBoltzmann4D s β_c cr_c Φ_cf V_f))| ≤ ε_f) →
      |dressedSwapDefect4D G s β_f cr_f (3 * L) Φ_fh Φ_ff -
        dressedSwapDefect4D G s β_c cr_c L Φ_ch Φ_cf| ≤ 2 * ε_h + ε_f) := by
  have hzero_eff : ∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (β a : ℝ) (V : Link4D M → G),
      klineDressedBlockedEffBoltzmann4D G (N := N) s β 0 (fun _ ↦ 0) a V =
        klineBlockedEffBoltzmann4D G (N := N) s β a V := by
    intro N M _ _ β a V
    unfold klineDressedBlockedEffBoltzmann4D klineBlockedEffBoltzmann4D dressedBoltzmann4D
      symanzikPolymerTilt
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one]
  have hzero_def : ∀ (L : ℕ) [NeZero L] {β : ℝ}, 0 ≤ β →
      dressedSwapDefect4D G s β 0 L (fun _ ↦ 0) (fun _ ↦ 0) = swapDefect4D G s β L :=
    fun L _ _ hβ ↦ dressedSwapDefect4D_zero_eq_swapDefect4D G s hβ
  have hpart : ∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (hNM : ∀ μ, N μ = 3 * M μ) (β_f cr_f a : ℝ) {Φ_f : (Link4D N → G) → ℝ},
      Continuous Φ_f →
      Integrable (klineDressedBlockedEffBoltzmann4D G (N := N) (M := M) s β_f cr_f Φ_f a)
        (linkHaar4D G M) ∧
      (∀ V : Link4D M → G, 0 < klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V) ∧
      0 < dressedPartition4D G s β_f cr_f N Φ_f ∧
      (∫ V : Link4D M → G, klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V
        ∂(linkHaar4D G M)) = dressedPartition4D G s β_f cr_f N Φ_f := by
    intro N M _ _ hNM β_f cr_f a Φ_f hΦ
    have hbolt_cont := continuous_dressedBoltzmann4D_aux G hs β_f cr_f hΦ
    have hker_cont := continuous_klineGlobalBlockKer4D_joint G (N := N) (M := M) hs a
    have hjoint_cont : Continuous (fun p : (Link4D M → G) × (Link4D N → G) ↦
        dressedBoltzmann4D s β_f cr_f Φ_f p.2 * klineGlobalBlockKer4D G s a p.2 p.1) :=
      (hbolt_cont.comp continuous_snd).mul hker_cont
    have hint : Integrable (fun p : (Link4D M → G) × (Link4D N → G) ↦
        dressedBoltzmann4D s β_f cr_f Φ_f p.2 * klineGlobalBlockKer4D G s a p.2 p.1)
        ((linkHaar4D G M).prod (linkHaar4D G N)) :=
      hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heff_pos : ∀ V : Link4D M → G,
        0 < klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V := by
      intro V
      have hcU : Continuous (fun U : Link4D N → G ↦
          dressedBoltzmann4D s β_f cr_f Φ_f U * klineGlobalBlockKer4D G s a U V) :=
        hjoint_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcU.continuousOn
      have hker_pos := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G hNM
        hs hs_conj hs_inv β_f a 1 U₀ V).2.1
      have hmin_pos : 0 < dressedBoltzmann4D s β_f cr_f Φ_f U₀ * klineGlobalBlockKer4D G s a U₀ V :=
        mul_pos (mul_pos (wilsonBoltzmann4D_pos s β_f U₀) (Real.exp_pos _)) hker_pos
      have hintU := integrable_continuous_linkHaar4D G hcU
      have hle := integral_mono (integrable_const _) hintU (fun U ↦ hU₀ (Set.mem_univ U))
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le hmin_pos hle
    have hdp_pos : 0 < dressedPartition4D G s β_f cr_f N Φ_f := by
      obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hbolt_cont.continuousOn
      have hintU := integrable_continuous_linkHaar4D G hbolt_cont
      have hle := integral_mono (integrable_const _) hintU (fun U ↦ hU₀ (Set.mem_univ U))
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (mul_pos (wilsonBoltzmann4D_pos s β_f U₀) (Real.exp_pos _)) hle
    have hfub : (∫ V : Link4D M → G,
        klineDressedBlockedEffBoltzmann4D G (N := N) s β_f cr_f Φ_f a V ∂(linkHaar4D G M)) =
        dressedPartition4D G s β_f cr_f N Φ_f := by
      unfold klineDressedBlockedEffBoltzmann4D dressedPartition4D
      rw [MeasureTheory.integral_integral_swap hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      have hmk := (klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D G hNM
        hs hs_conj hs_inv β_f a 1 U 1).2.2.2.1
      rw [integral_const_mul, hmk, mul_one]
    exact ⟨hint.integral_prod_left, heff_pos, hdp_pos, hfub⟩
  refine ⟨hzero_eff, hzero_def, fun hNM β_f cr_f a _ hΦ ↦ (hpart hNM β_f cr_f a hΦ).2, ?_⟩
  intro L _ β_f cr_f β_c cr_c a c_bulk ε_h ε_f Φ_fh Φ_ff Φ_ch Φ_cf hΦ_fh hΦ_ff hΦ_ch hΦ_cf hm_h hm_f
  have hNM_h : ∀ μ : Fin 4, boxHalf4D (3 * L) μ = 3 * boxHalf4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxHalf4D] <;> ring
  have hNM_f : ∀ μ : Fin 4, boxFull4D (3 * L) μ = 3 * boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxFull4D] <;> ring
  obtain ⟨hint_eff_h, hpos_h, hdp_fh, hfub_h⟩ := hpart hNM_h β_f cr_f a hΦ_fh
  obtain ⟨hint_eff_f, hpos_f, hdp_ff, hfub_f⟩ := hpart hNM_f β_f cr_f a hΦ_ff
  obtain ⟨_, hbd_h⟩ := dressedPartition4D_sandwich_log_aux G hs c_bulk β_c cr_c ε_h hΦ_ch
    hint_eff_h hpos_h (by rw [hfub_h]; exact hdp_fh) hm_h
  obtain ⟨_, hbd_f⟩ := dressedPartition4D_sandwich_log_aux G hs c_bulk β_c cr_c ε_f hΦ_cf
    hint_eff_f hpos_f (by rw [hfub_f]; exact hdp_ff) hm_f
  rw [hfub_h] at hbd_h
  rw [hfub_f] at hbd_f
  have hcard : 2 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) =
      (Fintype.card (Site4D (boxFull4D L)) : ℝ) := by
    have hch : Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
      unfold Site4D boxHalf4D
      simp [Fintype.card_pi, Fin.prod_univ_four, ZMod.card]
      ring
    have hcf : Fintype.card (Site4D (boxFull4D L)) = 16 * L ^ 4 := by
      unfold Site4D boxFull4D
      simp [Fintype.card_pi, Fin.prod_univ_four, ZMod.card]
      ring
    rw [hch, hcf]; push_cast; ring
  have hc_bulk : 2 * (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ)) =
      c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ) := by
    rw [← hcard]; ring
  unfold dressedSwapDefect4D
  set X_h := Real.log (dressedPartition4D G s β_f cr_f (boxHalf4D (3 * L)) Φ_fh) -
    (c_bulk * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) +
      Real.log (dressedPartition4D G s β_c cr_c (boxHalf4D L) Φ_ch))
  set X_f := Real.log (dressedPartition4D G s β_f cr_f (boxFull4D (3 * L)) Φ_ff) -
    (c_bulk * (Fintype.card (Site4D (boxFull4D L)) : ℝ) +
      Real.log (dressedPartition4D G s β_c cr_c (boxFull4D L) Φ_cf))
  have hdiff : (2 * Real.log (dressedPartition4D G s β_f cr_f (boxHalf4D (3 * L)) Φ_fh) -
      Real.log (dressedPartition4D G s β_f cr_f (boxFull4D (3 * L)) Φ_ff)) -
      (2 * Real.log (dressedPartition4D G s β_c cr_c (boxHalf4D L) Φ_ch) -
        Real.log (dressedPartition4D G s β_c cr_c (boxFull4D L) Φ_cf)) =
      2 * X_h - X_f := by
    dsimp only [X_h, X_f]; linarith [hc_bulk]
  rw [hdiff]
  have hXh := abs_le.mp hbd_h
  have hXf := abs_le.mp hbd_f
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 3 (`IDDP3`): `k(β)`-Step Asymptotic-Freedom Descent & Compact Post-Bulk Window -/

/-- `5D` ratio-`3` classical coupling recursion `β_{j+1} = 3 * (β_j - c_5d)` (Foil #3). -/
def fiveDimClassicalIterCoupling (c_5d β₀ : ℝ) : ℕ → ℝ :=
  fun j ↦ match j with
    | 0 => β₀
    | m + 1 => 3 * (fiveDimClassicalIterCoupling c_5d β₀ m - c_5d)

private lemma inv_sq_arith_sum_le_aux {X Δ : ℝ} (hX : 0 < X) (hΔ : 0 < Δ) (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / (X + (i : ℝ) * Δ) ^ 2 ≤ 1 / X ^ 2 + 1 / (Δ * X) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m _ =>
    have htel : ∀ r : ℕ,
        ∑ j ∈ Finset.range r, 1 / (X + ((j + 1 : ℕ) : ℝ) * Δ) ^ 2 ≤
          (1 / Δ) * (1 / X - 1 / (X + (r : ℝ) * Δ)) := by
      intro r
      induction r with
      | zero => simp
      | succ s ihs =>
        rw [Finset.sum_range_succ]
        have hs0 : 0 < X + (s : ℝ) * Δ := by positivity
        have hs1 : 0 < X + ((s + 1 : ℕ) : ℝ) * Δ := by positivity
        have hstep : 1 / (X + ((s + 1 : ℕ) : ℝ) * Δ) ^ 2 ≤
            (1 / Δ) * (1 / (X + (s : ℝ) * Δ) - 1 / (X + ((s + 1 : ℕ) : ℝ) * Δ)) := by
          have hrhs : (1 / Δ) * (1 / (X + (s : ℝ) * Δ) - 1 / (X + ((s + 1 : ℕ) : ℝ) * Δ)) =
              1 / ((X + (s : ℝ) * Δ) * (X + ((s + 1 : ℕ) : ℝ) * Δ)) := by
            push_cast
            field_simp [hΔ.ne', hs0.ne', hs1.ne']
            ring
          rw [hrhs]
          refine one_div_le_one_div_of_le (mul_pos hs0 hs1) ?_
          have hle : X + (s : ℝ) * Δ ≤ X + ((s + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
          nlinarith
        linarith
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have ht := htel m
    have hm_pos : 0 < X + (m : ℝ) * Δ := by positivity
    have hdrop : (1 / Δ) * (1 / X - 1 / (X + (m : ℝ) * Δ)) ≤ 1 / (Δ * X) := by
      have hpos_term : 0 ≤ (1 / Δ) * (1 / (X + (m : ℝ) * Δ)) := by positivity
      have heq : (1 / Δ) * (1 / X) = 1 / (Δ * X) := by ring
      linarith
    linarith

/-- **`IDDP3a` (`af_linear_descent_invSq_sum_le_and_u1_5d_foils`).**
1. **4D Asymptotic-Freedom Telescoping Sum:** For any `0 < Δ`, `0 < β_IR`, `0 ≤ C_step`, `k : ℕ`,
   and sequence `β_seq : ℕ → ℝ` with `∀ j < k, β_IR ≤ β_seq j` and `∀ j, j + 1 < k →
   β_seq (j + 1) ≤ β_seq j - Δ`, the accumulated `O(1 / β_j^2)` drift across all `k` octaves obeys
   `∑_{j < k} C_step / (β_seq j)^2 ≤ C_step * (1 / β_IR^2 + 1 / (Δ * β_IR))` (and `≤ 1 / 500`
   whenever `1 ≤ β_IR` and `500 * C_step * (1 + 1 / Δ) ≤ β_IR`);
2. **Foil #1 (`4D U(1)`, `Δ = 0`):** Any non-descending sequence `β_seq (j + 1) ≥ β_seq j` starting
   at `β_IR < β_seq 0` stays strictly above `β_IR` for all `j : ℕ`;
3. **Foil #3 (`5D SU(2)`):** Whenever `(3 / 2) * c_5d < β₀`, `fiveDimClassicalIterCoupling c_5d β₀`
   equals `(3 / 2) * c_5d + 3 ^ j * (β₀ - (3 / 2) * c_5d)`, is strictly increasing, and diverges
   to `+∞`. -/
theorem af_linear_descent_invSq_sum_le_and_u1_5d_foils :
    (∀ {Δ β_IR C_step : ℝ}, 0 < Δ → 0 < β_IR → 0 ≤ C_step →
      ∀ (k : ℕ) (β_seq : ℕ → ℝ),
        (∀ j, j < k → β_IR ≤ β_seq j) →
        (∀ j, j + 1 < k → β_seq (j + 1) ≤ β_seq j - Δ) →
        ∑ j ∈ Finset.range k, C_step / (β_seq j) ^ 2 ≤
          C_step * (1 / β_IR ^ 2 + 1 / (Δ * β_IR)) ∧
        (1 ≤ β_IR → 500 * C_step * (1 + 1 / Δ) ≤ β_IR →
          ∑ j ∈ Finset.range k, C_step / (β_seq j) ^ 2 ≤ 1 / 500)) ∧
    (∀ {β_IR : ℝ} (β_seq : ℕ → ℝ), β_IR < β_seq 0 →
      (∀ j : ℕ, β_seq j ≤ β_seq (j + 1)) → ∀ j : ℕ, β_IR < β_seq j) ∧
    (∀ {c_5d β₀ : ℝ}, (3 / 2) * c_5d < β₀ →
      (∀ j : ℕ, fiveDimClassicalIterCoupling c_5d β₀ j =
        (3 / 2) * c_5d + (3 : ℝ) ^ j * (β₀ - (3 / 2) * c_5d)) ∧
      StrictMono (fiveDimClassicalIterCoupling c_5d β₀) ∧
      Tendsto (fiveDimClassicalIterCoupling c_5d β₀) atTop atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ β_IR C_step hΔ hβ_IR hC k β_seq hge hstep
    have hsum_bd : ∑ j ∈ Finset.range k, C_step / (β_seq j) ^ 2 ≤
        C_step * (1 / β_IR ^ 2 + 1 / (Δ * β_IR)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Finset.range_zero, Finset.sum_empty]
        positivity
      · have hback : ∀ m : ℕ, m < k → β_IR + (m : ℝ) * Δ ≤ β_seq (k - 1 - m) := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
            exact hge (k - 1) (by omega)
          | succ r ihr =>
            have hr_lt : r < k := by omega
            have h1 := ihr hr_lt
            have hidx : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
            have hst := hstep (k - 1 - (r + 1)) (by omega)
            rw [hidx] at hst
            push_cast
            linarith
        have hterm : ∑ j ∈ Finset.range k, 1 / (β_seq j) ^ 2 ≤
            ∑ m ∈ Finset.range k, 1 / (β_IR + (m : ℝ) * Δ) ^ 2 := by
          have hrefl : ∑ j ∈ Finset.range k, 1 / (β_seq j) ^ 2 =
              ∑ m ∈ Finset.range k, 1 / (β_seq (k - 1 - m)) ^ 2 := by
            refine Finset.sum_bij (fun j hj ↦ k - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨k - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j hj
              rw [Finset.mem_range] at hj
              have hk_sub : k - 1 - (k - 1 - j) = j := by omega
              rw [hk_sub]
          rw [hrefl]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : m < k := Finset.mem_range.mp hm
          have hb := hback m hm_lt
          have hpos_l : 0 < β_IR + (m : ℝ) * Δ := by positivity
          exact one_div_le_one_div_of_le (sq_pos_of_pos hpos_l) (pow_le_pow_left₀ hpos_l.le hb 2)
        have hfac : ∑ j ∈ Finset.range k, C_step / (β_seq j) ^ 2 =
            C_step * ∑ j ∈ Finset.range k, 1 / (β_seq j) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (hterm.trans (inv_sq_arith_sum_le_aux hβ_IR hΔ k)) hC
    refine ⟨hsum_bd, fun hβ1 h500 ↦ hsum_bd.trans ?_⟩
    have hsq : 1 / β_IR ^ 2 ≤ 1 / β_IR := by
      refine one_div_le_one_div_of_le hβ_IR ?_
      nlinarith
    have hcomb : C_step * (1 / β_IR ^ 2 + 1 / (Δ * β_IR)) ≤
        C_step * (1 + 1 / Δ) / β_IR := by
      have heq : C_step * (1 / β_IR + 1 / (Δ * β_IR)) = C_step * (1 + 1 / Δ) / β_IR := by
        field_simp [hβ_IR.ne', hΔ.ne']
      linarith [mul_le_mul_of_nonneg_left hsq hC]
    refine hcomb.trans ?_
    rw [div_le_iff₀ hβ_IR]
    linarith
  · intro β_IR β_seq h0 hmono j
    induction j with
    | zero => exact h0
    | succ j ih => exact ih.trans_le (hmono j)
  · intro c_5d β₀ hgt
    have hform : ∀ j : ℕ, fiveDimClassicalIterCoupling c_5d β₀ j =
        (3 / 2) * c_5d + (3 : ℝ) ^ j * (β₀ - (3 / 2) * c_5d) := by
      intro j
      induction j with
      | zero => simp [fiveDimClassicalIterCoupling]
      | succ j ih =>
        simp only [fiveDimClassicalIterCoupling, ih, pow_succ]
        ring
    have hpos : 0 < β₀ - (3 / 2) * c_5d := sub_pos.mpr hgt
    have hsm : StrictMono (fiveDimClassicalIterCoupling c_5d β₀) :=
      strictMono_nat_of_lt_succ fun j ↦ by
        rw [hform j, hform (j + 1), pow_succ]
        have hp : 0 < (3 : ℝ) ^ j := by positivity
        nlinarith
    have htend : Tendsto (fiveDimClassicalIterCoupling c_5d β₀) atTop atTop := by
      have h1 : Tendsto (fun j : ℕ ↦ (3 : ℝ) ^ j * (β₀ - (3 / 2) * c_5d)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hpos
      have h2 := tendsto_atTop_add_const_left atTop ((3 / 2) * c_5d) h1
      exact h2.congr fun j ↦ (hform j).symm
    exact ⟨hform, hsm, htend⟩

/-- Logarithmic wrapping-polymer diameter cutoff `K_s` at base half-side `L_half` guaranteeing
both `(2 * L_half)^4` truncation `≤ 1 / 1440` AND ratio-`3` octave contraction
`81 * ρ ^ (2 * K_s) ≤ 1 / 2` across all `3^m * L_half` (`Wave-12` Trap B). -/
def ratio3WrappingPolymerCutoff (L_half : ℕ) (A ρ : ℝ) : ℕ :=
  max (gradedKPSqLogCutoff L_half A ρ) (Nat.ceil (Real.log 162 / (2 * (-Real.log ρ))))

/-- **`IDDP3b` (`ratio3_wrapping_polymer_superexp_sum_le`, `Wave-12` Trap B Resolution).**
Along the ratio-`3` torus ladder `3 ^ m * L_half` (`m : ℕ`), torus-wrapping polymers of diameter
`> 3 ^ m * K_s` (`K_s := ratio3WrappingPolymerCutoff L_half A ρ`) decay **super-exponentially**
despite the `81 ^ m = (3 ^ m) ^ 4` volume growth:
1. For every `m : ℕ`, `32 * (2 * (3 ^ m * L_half))^4 * (A * ρ ^ (3 ^ m * K_s + 1) / (1 - ρ)) ≤
   (1 / 1440) * (1 / 2) ^ m`;
2. Summing across arbitrarily many RG octaves `k : ℕ` yields `≤ 1 / 720` (`0` `81^k` union blowup!).
-/
theorem ratio3_wrapping_polymer_superexp_sum_le (L_half : ℕ) {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ m : ℕ,
      32 * ((2 * (3 ^ m * L_half) : ℕ) : ℝ) ^ 4 *
        (A * ρ ^ (3 ^ m * ratio3WrappingPolymerCutoff L_half A ρ + 1) / (1 - ρ)) ≤
        (1 / 1440 : ℝ) * (1 / 2 : ℝ) ^ m) ∧
    (∀ k : ℕ,
      ∑ m ∈ Finset.range k,
        32 * ((2 * (3 ^ m * L_half) : ℕ) : ℝ) ^ 4 *
          (A * ρ ^ (3 ^ m * ratio3WrappingPolymerCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 720) := by
  set K_s : ℕ := ratio3WrappingPolymerCutoff L_half A ρ
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hK_ge0 : gradedKPSqLogCutoff L_half A ρ ≤ K_s := le_max_left _ _
  have hK_ge1 : Nat.ceil (Real.log 162 / (2 * (-Real.log ρ))) ≤ K_s := le_max_right _ _
  have hbase : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) ≤ 1 / 1440 := by
    set K₀ : ℕ := gradedKPSqLogCutoff L_half A ρ
    set X : ℝ := 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ))
    have hK₀_ceil : Nat.ceil (Real.log (X + 1) / (-Real.log ρ)) ≤ K₀ := le_max_right 2 _
    have hreal : Real.log (X + 1) / (-Real.log ρ) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK₀_ceil)
    have hmul : Real.log (X + 1) ≤ (K₀ : ℝ) * (-Real.log ρ) := (div_le_iff₀ hneglog).mp hreal
    have hexp : (X + 1) * ρ ^ K₀ ≤ 1 := by
      have h1 : Real.log (X + 1) + (K₀ : ℝ) * Real.log ρ ≤ 0 := by linarith
      have h2 := Real.exp_le_exp.mpr h1
      have hX_nn : 0 ≤ X := by positivity
      rwa [Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log hρ0,
        Real.exp_zero] at h2
    have hX_le : X * ρ ^ K₀ ≤ 1 := by
      have hnn : 0 ≤ ρ ^ K₀ := pow_nonneg hρ0.le K₀
      rw [add_mul, one_mul] at hexp; linarith
    have hpow_le : ρ ^ (K_s + 1) ≤ ρ ^ K₀ :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have hX_Ks : X * ρ ^ (K_s + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ X)).trans hX_le
    have hden : 0 < (1 / 1440 : ℝ) * (1 - ρ) := by positivity
    have hquot1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1)) /
        ((1 / 1440 : ℝ) * (1 - ρ)) ≤ 1 := by
      have heq : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1)) /
          ((1 / 1440 : ℝ) * (1 - ρ)) = X * ρ ^ (K_s + 1) := by dsimp only [X]; ring
      rw [heq]; exact hX_Ks
    have hdiv1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1)) ≤
        (1 / 1440 : ℝ) * (1 - ρ) := by
      have h := (div_le_iff₀ hden).mp hquot1
      linarith
    have hdiv2 := (div_le_iff₀ h1m).mpr hdiv1
    linarith [show 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) =
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1)) / (1 - ρ) by ring]
  have h81_half : 81 * ρ ^ (2 * K_s) ≤ 1 / 2 := by
    have h2pos : 0 < 2 * (-Real.log ρ) := by positivity
    have hreal : Real.log 162 / (2 * (-Real.log ρ)) ≤ (K_s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK_ge1)
    have hmul : Real.log 162 ≤ (K_s : ℝ) * (2 * (-Real.log ρ)) := (div_le_iff₀ h2pos).mp hreal
    have h1 : Real.log 162 + ((2 * K_s : ℕ) : ℝ) * Real.log ρ ≤ 0 := by push_cast; linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 162), Real.exp_nat_mul,
      Real.exp_log hρ0, Real.exp_zero] at h2
    linarith
  have h3m_ge : ∀ m : ℕ, 1 + 2 * m ≤ 3 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  have hterm : ∀ m : ℕ,
      32 * ((2 * (3 ^ m * L_half) : ℕ) : ℝ) ^ 4 * (A * ρ ^ (3 ^ m * K_s + 1) / (1 - ρ)) ≤
        (1 / 1440 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    have hexp_ge : K_s + 1 + m * (2 * K_s) ≤ 3 ^ m * K_s + 1 := by
      have hm := Nat.mul_le_mul_right K_s (h3m_ge m)
      nlinarith
    have hρ_le : ρ ^ (3 ^ m * K_s + 1) ≤ ρ ^ (K_s + 1) * (ρ ^ (2 * K_s)) ^ m := by
      rw [← pow_mul, ← pow_add, mul_comm (2 * K_s) m]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le hexp_ge
    have h81_m : (81 : ℝ) ^ m * (ρ ^ (2 * K_s)) ^ m ≤ (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h81_half m
    have hvol : ((2 * (3 ^ m * L_half) : ℕ) : ℝ) ^ 4 =
        (81 : ℝ) ^ m * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      push_cast
      have h34 : ((3 : ℝ) ^ m) ^ 4 = (81 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 4, pow_mul]; norm_num
      calc (2 * ((3 : ℝ) ^ m * (L_half : ℝ))) ^ 4
          = ((3 : ℝ) ^ m) ^ 4 * (2 * (L_half : ℝ)) ^ 4 := by ring
        _ = (81 : ℝ) ^ m * (2 * (L_half : ℝ)) ^ 4 := by rw [h34]
    rw [hvol]
    calc 32 * ((81 : ℝ) ^ m * ((2 * L_half : ℕ) : ℝ) ^ 4) *
          (A * ρ ^ (3 ^ m * K_s + 1) / (1 - ρ))
        ≤ 32 * ((81 : ℝ) ^ m * ((2 * L_half : ℕ) : ℝ) ^ 4) *
            (A * (ρ ^ (K_s + 1) * (ρ ^ (2 * K_s)) ^ m) / (1 - ρ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le hA) h1m.le
      _ = ((81 : ℝ) ^ m * (ρ ^ (2 * K_s)) ^ m) *
            (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ))) := by ring
      _ ≤ (1 / 2 : ℝ) ^ m * (1 / 1440 : ℝ) :=
          mul_le_mul h81_m hbase (by positivity) (by positivity)
      _ = (1 / 1440 : ℝ) * (1 / 2 : ℝ) ^ m := mul_comm _ _
  refine ⟨hterm, fun k ↦ ?_⟩
  have hgeom : ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m ≤ 2 := by
    have htel : ∀ r : ℕ, ∑ m ∈ Finset.range r, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ s ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [htel k]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  calc ∑ m ∈ Finset.range k,
        32 * ((2 * (3 ^ m * L_half) : ℕ) : ℝ) ^ 4 * (A * ρ ^ (3 ^ m * K_s + 1) / (1 - ρ))
      ≤ ∑ m ∈ Finset.range k, (1 / 1440 : ℝ) * (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (1 / 1440 : ℝ) * ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 1440 : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 1 / 720 := by norm_num

private def pow3Mul (n M : ℕ) : ℕ :=
  match n with
  | 0 => M
  | m + 1 => 3 * pow3Mul m M

private lemma pow3Mul_eq (n M : ℕ) : pow3Mul n M = 3 ^ n * M := by
  induction n with
  | zero => simp [pow3Mul]
  | succ n ih =>
    simp only [pow3Mul, ih, pow_succ]
    ring

private lemma pow3Mul_pos {M : ℕ} (n : ℕ) (hM : 0 < M) : 0 < pow3Mul n M := by
  rw [pow3Mul_eq]
  exact Nat.mul_pos (pow_pos (by decide : 0 < 3) n) hM

private instance instNeZeroPow3Mul (n M : ℕ) [NeZero M] : NeZero (pow3Mul n M) :=
  ⟨(pow3Mul_pos n (NeZero.pos M)).ne'⟩

private lemma le_pow3Mul (n M : ℕ) : M ≤ pow3Mul n M := by
  rw [pow3Mul_eq]
  exact Nat.le_mul_of_pos_left M (pow_pos (by decide : 0 < 3) n)

/-- Bundled multi-step `3 * L ↦ L` asymptotic-freedom dressed RG descent structure on `(G, F)`
driving arbitrary ultraviolet couplings `β ≥ β_IR` down into `[β_floor, β_IR]` with summable
`O(1 / β_j^2)` defect error `≤ 1 / 500`. -/
structure KlineIteratedDressedDescentSystem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) where
  /-- Base lattice side `L₀ > 0` at the infrared landing window. -/
  L₀ : ℕ
  hL₀_pos : 0 < L₀
  /-- Post-bulk floor `β_floor` (e.g. `4 * n^3`) and perturbative descent threshold `β_IR`. -/
  β_floor : ℝ
  β_IR : ℝ
  /-- One-step 4D asymptotic-freedom coupling drop `Δ > 0` (e.g. `(1 / 2) * c₁ * log 3`). -/
  Δ : ℝ
  C_step : ℝ
  hΔ_pos : 0 < Δ
  hC_nn : 0 ≤ C_step
  hβ_IR_ge_one : 1 ≤ β_IR
  hfloor_gap : β_floor + 2 * Δ ≤ β_IR
  hsum_budget : 500 * C_step * (1 + 1 / Δ) ≤ β_IR
  /-- Admissible dressed effective action class `(β_j, cr_j, L, Φ_h, Φ_f)` preserved under
  `3 * L ↦ L`. -/
  Adm : ℝ → ℝ → ∀ L : ℕ, ((Link4D (boxHalf4D L) → G) → ℝ) →
    ((Link4D (boxFull4D L) → G) → ℝ) → Prop
  /-- Bare Wilson action `(β, 0, L, 0, 0)` belongs to `Adm` at every `β ≥ β_IR` and `L > 0`. -/
  adm_wilson : ∀ {β : ℝ} (L : ℕ), β_IR ≤ β → 0 < L → Adm β 0 L (fun _ ↦ 0) (fun _ ↦ 0)
  /-- Single `3 * L ↦ L` dressed RG descent step above `β_IR`. -/
  step : ∀ {β_f cr_f : ℝ} (L : ℕ) [NeZero L]
    {Φ_fh : (Link4D (boxHalf4D (3 * L)) → G) → ℝ}
    {Φ_ff : (Link4D (boxFull4D (3 * L)) → G) → ℝ},
    β_IR ≤ β_f → Adm β_f cr_f (3 * L) Φ_fh Φ_ff →
    ∃ (β_c cr_c : ℝ) (Φ_ch : (Link4D (boxHalf4D L) → G) → ℝ)
      (Φ_cf : (Link4D (boxFull4D L) → G) → ℝ),
      β_f - 2 * Δ ≤ β_c ∧
      β_c ≤ β_f - Δ ∧
      Adm β_c cr_c L Φ_ch Φ_cf ∧
      |dressedSwapDefect4D G F.wilsonPlaq β_f cr_f (3 * L) Φ_fh Φ_ff -
        dressedSwapDefect4D G F.wilsonPlaq β_c cr_c L Φ_ch Φ_cf| ≤ C_step / β_f ^ 2

/-- Compact post-bulk `[S.β_floor, S.β_IR]` cold-base hypothesis across sides `L ≥ S.L₀`: every
admissible IR landing state `(β_end, cr_end, L, Φ_h, Φ_f)` in `[S.β_floor, S.β_IR]` satisfies
`dressedSwapDefect4D ≤ 1 / 50`. -/
def CompactPostBulkDressedColdHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {F : FaithfulGaugeCarrier G d}
    (S : KlineIteratedDressedDescentSystem F) : Prop :=
  ∀ {L : ℕ} [NeZero L] {β_end cr_end : ℝ}
    {Φ_h : (Link4D (boxHalf4D L) → G) → ℝ}
    {Φ_f : (Link4D (boxFull4D L) → G) → ℝ},
    S.L₀ ≤ L → S.β_floor ≤ β_end → β_end ≤ S.β_IR → S.Adm β_end cr_end L Φ_h Φ_f →
    dressedSwapDefect4D G F.wilsonPlaq β_end cr_end L Φ_h Φ_f ≤ 1 / 50

/-- **`IDDP3c` (`unboundedCold_of_iteratedDressedDescent_and_postBulkWindow`).**
1. For **every** `β ≥ S.β_IR`, induction on `⌊(β - S.β_IR) / S.Δ⌋ + 1` descends from bare Wilson
   theory at side `3 ^ k * S.L₀` (`1 ≤ k`) to an admissible IR state at some side `L_end ≥ S.L₀`
   inside the **fixed compact post-bulk window `[S.β_floor, S.β_IR]`**, with total defect drift
   bounded by `1 / 500`;
2. Consequently, `CompactPostBulkDressedColdHyp S` (`1 / 50 + 1 / 500 = 11 / 500 ≤ 1 / 45`)
   implies `swapDefect4D G F.wilsonPlaq β (16 * (3 ^ k * S.L₀)) ≤ 1 / 80` for all `β ≥ S.β_IR`,
   yielding `UnboundedCold (swapDefect4D G F.wilsonPlaq)` and `UnboundedCold (cubicDefect G F.rep)`.
-/
theorem unboundedCold_of_iteratedDressedDescent_and_postBulkWindow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (S : KlineIteratedDressedDescentSystem F) :
    (∀ {β : ℝ}, S.β_IR ≤ β →
      ∃ (k L_end : ℕ) (_ : NeZero L_end) (β_end cr_end : ℝ)
        (Φ_h : (Link4D (boxHalf4D L_end) → G) → ℝ)
        (Φ_f : (Link4D (boxFull4D L_end) → G) → ℝ),
        1 ≤ k ∧ S.L₀ ≤ L_end ∧
        S.β_floor ≤ β_end ∧ β_end ≤ S.β_IR ∧
        S.Adm β_end cr_end L_end Φ_h Φ_f ∧
        |swapDefect4D G F.wilsonPlaq β (3 ^ k * S.L₀) -
          dressedSwapDefect4D G F.wilsonPlaq β_end cr_end L_end Φ_h Φ_f| ≤ 1 / 500) ∧
    (CompactPostBulkDressedColdHyp S →
      UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G F.rep)) := by
  have hchain : ∀ (n : ℕ) {M : ℕ} [NeZero M],
      ∀ {β₀ cr₀ : ℝ}
        {Φ_h₀ : (Link4D (boxHalf4D (pow3Mul (n + 1) M)) → G) → ℝ}
        {Φ_f₀ : (Link4D (boxFull4D (pow3Mul (n + 1) M)) → G) → ℝ},
        S.β_IR ≤ β₀ → β₀ < S.β_IR + ((n + 1 : ℕ) : ℝ) * S.Δ →
        S.Adm β₀ cr₀ (pow3Mul (n + 1) M) Φ_h₀ Φ_f₀ →
        ∃ (r : ℕ) (β_seq : ℕ → ℝ) (L_end : ℕ) (_ : NeZero L_end) (β_end cr_end : ℝ)
          (Φ_h : (Link4D (boxHalf4D L_end) → G) → ℝ)
          (Φ_f : (Link4D (boxFull4D L_end) → G) → ℝ),
          1 ≤ r ∧ M ≤ L_end ∧ β_seq 0 = β₀ ∧
          (∀ j, j < r → S.β_IR ≤ β_seq j) ∧
          (∀ j, j + 1 < r → β_seq (j + 1) ≤ β_seq j - S.Δ) ∧
          S.β_floor ≤ β_end ∧ β_end ≤ S.β_IR ∧
          S.Adm β_end cr_end L_end Φ_h Φ_f ∧
          |dressedSwapDefect4D G F.wilsonPlaq β₀ cr₀ (pow3Mul (n + 1) M) Φ_h₀ Φ_f₀ -
            dressedSwapDefect4D G F.wilsonPlaq β_end cr_end L_end Φ_h Φ_f| ≤
            ∑ j ∈ Finset.range r, S.C_step / (β_seq j) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro M hM_nz β₀ cr₀ Φ_h₀ Φ_f₀ hβ₀_lo hβ₀_hi hadm₀
      obtain ⟨β_c, cr_c, Φ_ch, Φ_cf, hlo, hhi, hadm_c, hdef⟩ :=
        S.step M hβ₀_lo hadm₀
      have hfl : S.β_floor ≤ β_c := by linarith [S.hfloor_gap]
      have hir : β_c ≤ S.β_IR := by push_cast at hβ₀_hi; linarith
      refine ⟨1, fun _ ↦ β₀, M, hM_nz, β_c, cr_c, Φ_ch, Φ_cf, le_rfl, le_rfl, rfl,
        fun _ _ ↦ hβ₀_lo, fun j hj ↦ by omega, hfl, hir, hadm_c, ?_⟩
      rw [Finset.range_one, Finset.sum_singleton]
      exact hdef
    | succ n ih =>
      intro M hM_nz β₀ cr₀ Φ_h₀ Φ_f₀ hβ₀_lo hβ₀_hi hadm₀
      obtain ⟨β_c, cr_c, Φ_ch, Φ_cf, hlo, hhi, hadm_c, hdef⟩ :=
        S.step (pow3Mul (n + 1) M) hβ₀_lo hadm₀
      by_cases hlt : β_c < S.β_IR
      · have hfl : S.β_floor ≤ β_c := by linarith [S.hfloor_gap]
        refine ⟨1, fun _ ↦ β₀, pow3Mul (n + 1) M, inferInstance, β_c, cr_c, Φ_ch, Φ_cf,
          le_rfl, le_pow3Mul (n + 1) M, rfl, fun _ _ ↦ hβ₀_lo, fun j hj ↦ by omega,
          hfl, hlt.le, hadm_c, ?_⟩
        rw [Finset.range_one, Finset.sum_singleton]
        exact hdef
      · have hβc_lo : S.β_IR ≤ β_c := not_lt.mp hlt
        have hβc_hi : β_c < S.β_IR + ((n + 1 : ℕ) : ℝ) * S.Δ := by
          push_cast at hβ₀_hi ⊢; linarith
        obtain ⟨r', β_seq', L_end, hL_nz, β_end, cr_end, Φ_h, Φ_f,
          hr'_ge1, hM_le, hseq0, hge', hstep', hfl_end, hir_end, hadm_end, hdef'⟩ :=
          ih hβc_lo hβc_hi hadm_c
        let β_seq : ℕ → ℝ := fun j ↦ match j with
          | 0 => β₀
          | j' + 1 => β_seq' j'
        refine ⟨r' + 1, β_seq, L_end, hL_nz, β_end, cr_end, Φ_h, Φ_f,
          by omega, hM_le, rfl, ?_, ?_, hfl_end, hir_end, hadm_end, ?_⟩
        · intro j hj
          rcases j with _ | j'
          · exact hβ₀_lo
          · exact hge' j' (by omega)
        · intro j hj
          rcases j with _ | j'
          · change β_seq' 0 ≤ β₀ - S.Δ
            rwa [hseq0]
          · exact hstep' j' (by omega)
        · set D₀ := dressedSwapDefect4D G F.wilsonPlaq β₀ cr₀
            (pow3Mul (n + 2) M) Φ_h₀ Φ_f₀
          set D₁ := dressedSwapDefect4D G F.wilsonPlaq β_c cr_c
            (pow3Mul (n + 1) M) Φ_ch Φ_cf
          set D_end := dressedSwapDefect4D G F.wilsonPlaq β_end cr_end L_end Φ_h Φ_f
          have htri : |D₀ - D_end| ≤ |D₀ - D₁| + |D₁ - D_end| := by
            have h := abs_add_le (D₀ - D₁) (D₁ - D_end)
            have heq : (D₀ - D₁) + (D₁ - D_end) = D₀ - D_end := by ring
            rwa [heq] at h
          have hsum_eq : ∑ j ∈ Finset.range (r' + 1), S.C_step / (β_seq j) ^ 2 =
              S.C_step / β₀ ^ 2 + ∑ j ∈ Finset.range r', S.C_step / (β_seq' j) ^ 2 := by
            rw [Finset.sum_range_succ']
            change (∑ k ∈ Finset.range r', S.C_step / (β_seq' k) ^ 2) + S.C_step / β₀ ^ 2 = _
            ring
          rw [hsum_eq]
          exact htri.trans (add_le_add hdef hdef')
  have hdesc : ∀ {β : ℝ}, S.β_IR ≤ β →
      ∃ (k L_end : ℕ) (_ : NeZero L_end) (β_end cr_end : ℝ)
        (Φ_h : (Link4D (boxHalf4D L_end) → G) → ℝ)
        (Φ_f : (Link4D (boxFull4D L_end) → G) → ℝ),
        1 ≤ k ∧ S.L₀ ≤ L_end ∧
        S.β_floor ≤ β_end ∧ β_end ≤ S.β_IR ∧
        S.Adm β_end cr_end L_end Φ_h Φ_f ∧
        |swapDefect4D G F.wilsonPlaq β (3 ^ k * S.L₀) -
          dressedSwapDefect4D G F.wilsonPlaq β_end cr_end L_end Φ_h Φ_f| ≤ 1 / 500 := by
    intro β hβ_IR
    let _ : NeZero S.L₀ := ⟨S.hL₀_pos.ne'⟩
    let n : ℕ := Nat.floor ((β - S.β_IR) / S.Δ)
    have hdiv_lt : (β - S.β_IR) / S.Δ < ((n + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hβ_lt : β < S.β_IR + ((n + 1 : ℕ) : ℝ) * S.Δ := by
      have hm := (div_lt_iff₀ S.hΔ_pos).mp hdiv_lt
      linarith
    have hN_pos : 0 < pow3Mul (n + 1) S.L₀ := pow3Mul_pos (n + 1) S.hL₀_pos
    have hadm₀ := S.adm_wilson (pow3Mul (n + 1) S.L₀) hβ_IR hN_pos
    obtain ⟨r, β_seq, L_end, hL_nz, β_end, cr_end, Φ_h, Φ_f,
      _, hL_le, _, hge, hstep, hfl, hir, hadm_end, hdef⟩ :=
      hchain n hβ_IR hβ_lt hadm₀
    have h500 := (af_linear_descent_invSq_sum_le_and_u1_5d_foils.1 S.hΔ_pos
      (lt_of_lt_of_le zero_lt_one S.hβ_IR_ge_one) S.hC_nn r β_seq hge hstep).2
      S.hβ_IR_ge_one S.hsum_budget
    have hzero : dressedSwapDefect4D G F.wilsonPlaq β 0 (pow3Mul (n + 1) S.L₀)
        (fun _ ↦ 0) (fun _ ↦ 0) =
        swapDefect4D G F.wilsonPlaq β (pow3Mul (n + 1) S.L₀) :=
      dressedSwapDefect4D_zero_eq_swapDefect4D G F.wilsonPlaq
        (by linarith [S.hβ_IR_ge_one])
    rw [hzero, pow3Mul_eq] at hdef
    exact ⟨n + 1, L_end, hL_nz, β_end, cr_end, Φ_h, Φ_f, by omega, hL_le, hfl, hir, hadm_end,
      hdef.trans h500⟩
  refine ⟨hdesc, fun hcold ↦ ?_⟩
  have hunb_sw : UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
    intro B
    set β : ℝ := max B S.β_IR
    have hB : B ≤ β := le_max_left B S.β_IR
    have hIR : S.β_IR ≤ β := le_max_right B S.β_IR
    obtain ⟨k, L_end, hL_nz, β_end, cr_end, Φ_h, Φ_f,
      _, hL_le, hfl, hir, hadm_end, hdiff⟩ := hdesc hIR
    have hdr_le := hcold hL_le hfl hir hadm_end
    have hN_pos : 0 < 3 ^ k * S.L₀ := Nat.mul_pos (pow_pos (by decide : 0 < 3) k) S.hL₀_pos
    let _ : NeZero (3 ^ k * S.L₀) := ⟨hN_pos.ne'⟩
    have h45 : swapDefect4D G F.wilsonPlaq β (3 ^ k * S.L₀) ≤ 1 / 45 := by
      have hhi := (abs_le.mp hdiff).2
      linarith
    have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
    rw [hplaq] at h45
    have h80 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep β (3 ^ k * S.L₀) h45
    rw [← hplaq] at h80
    exact ⟨β, hB, 16 * (3 ^ k * S.L₀), Nat.mul_pos (by norm_num) hN_pos, h80⟩
  have hunb_cu : UnboundedCold (cubicDefect G F.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G F.rep).mpr hunb_sw
  exact ⟨hunb_sw, hunb_cu⟩

/-- **`IDDP3d` (`unboundedCold_iff_postBulk_compact_window_divergent_slopes`).**
Welds `FCCP4a` (`unboundedCold_iff_compact_ceiling_divergent_slopes`) with `carrier_far` to excise
the pre-bulk interval `[0, β_floor)` completely: given a single cold seed
`swapDefect4D G L.carrier.wilsonPlaq β_floor M₀ ≤ 1 / 80` (`0 < M₀`), `UnboundedCold` holds **if
and only if** for every finite ceiling `B > max 0 β_floor`, sublevel slopes on
`[max β_floor (lastColdOf G L (2 ^ k * (32 * M₀))), B]` possess a divergent reciprocal series. -/
theorem unboundedCold_iff_postBulk_compact_window_divergent_slopes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {β_floor : ℝ}
    (hcold_fl : swapDefect4D G L.carrier.wilsonPlaq β_floor M₀ ≤ 1 / 80) :
    (∀ k : ℕ, β_floor ≤ lastColdOf G L (2 ^ k * (32 * M₀))) ∧
    (UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, max 0 β_floor < B →
        ∃ (J : Set ℕ) (K : ℕ → ℝ),
          (∀ k ∈ J, 0 < K k) ∧
          (∀ k ∈ J, ∀ β : ℝ,
            β_floor ≤ β →
            lastColdOf G L (2 ^ k * (32 * M₀)) ≤ β → β ≤ B →
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (32 * M₀)) ≤ 1 / 75 →
            defectSlope L.carrier.wilsonPlaq β (2 ^ k * (32 * M₀)) ≤ K k) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
            atTop atTop) := by
  set M : ℕ := 32 * M₀
  have hM : 0 < M := Nat.mul_pos (by norm_num) hM₀
  have hfl_le : ∀ k : ℕ, β_floor ≤ lastColdOf G L (2 ^ k * M) := fun k ↦ by
    have hge : 32 * M₀ ≤ 2 ^ k * M :=
      Nat.le_mul_of_pos_left M (pow_pos two_pos k)
    have h700 := (carrier_far L.carrier β_floor hM₀ hcold_fl hge).2
    exact le_lastColdOf G L (Nat.mul_pos (pow_pos two_pos k) hM) (by linarith)
  refine ⟨hfl_le, ?_⟩
  constructor
  · intro hunb B hB
    have hB_pos : 0 < B := lt_of_le_of_lt (le_max_left 0 β_floor) hB
    obtain ⟨J, K, hK_pos, hslope, hdiv⟩ :=
      (unboundedCold_iff_compact_ceiling_divergent_slopes G L hM).mp hunb hB_pos
    exact ⟨J, K, hK_pos, fun k hk β _ hlo hhi h75 ↦ hslope k hk β hlo hhi h75, hdiv⟩
  · intro hpost
    refine (unboundedCold_iff_compact_ceiling_divergent_slopes G L hM).mpr fun {B} _hB ↦ ?_
    set B' : ℝ := max B (max 0 β_floor + 1)
    have hB'_gt : max 0 β_floor < B' := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    obtain ⟨J, K, hK_pos, hslope_B', hdiv⟩ := hpost hB'_gt
    exact ⟨J, K, hK_pos, fun k hk β hlo hhi h75 ↦
      hslope_B' k hk β ((hfl_le k).trans hlo) hlo (hhi.trans (le_max_left _ _)) h75, hdiv⟩

/-! ## Section 4 (`IDDP4`): Concrete `SU(2)` & `#P1 SU(3)` Post-Bulk, Foils, & Descent Anchor -/

/-- **`IDDP4` (`iddp_su2_su3_postBulk_foils_and_descent_anchor`).**
Unconditional `Rule 15.6` verification across `IDDP1`–`IDDP3` on `SU2Group`, `SUNGroup 2`, and
`#P1 SUNGroup 3` (`β_floor(3) = 4 * 3^3 = 108`):
1. `SU(2)` negative-trace hemisphere `wilsonProb4D ≤ exp(-10)` at `β ≥ 30` vs `SO(3)` center
   blindness `so3AdjointPlaq su2CenterNegOne = so3AdjointPlaq 1 = 3`;
2. `#P1 SU(3)` nontrivial center deficits `≥ 8 / 3` (`sunCenterElem 3 ⟨1, _⟩`, `⟨2, _⟩`) and
   volume-free center-core union suppression `≤ exp(-63)` / `≤ exp(-27)` on `boxFull4D 2` at all
   `β ≥ 108`;
3. `62.41(2)` single-step ratio-`3` Dobrushin violation at `b = 3`, super-exponential wrapping
   polymer sum `≤ 1 / 720`, AF inverse-square sum `≤ 1 / 500`, `5D` UV run-up, and
   `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem iddp_su2_su3_postBulk_foils_and_descent_anchor :
    so3AdjointPlaq su2CenterNegOne = so3AdjointPlaq 1 ∧
    (∀ {β : ℝ}, 30 ≤ β →
      wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D 2)
        {U | charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (0, plane01_4D)) ≤ 0} ≤
        Real.exp (-10)) ∧
    (8 / (3 : ℝ) ≤ (3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
      (sunCenterElem 3 ⟨1, by decide⟩)) ∧
    (8 / (3 : ℝ) ≤ (3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
      (sunCenterElem 3 ⟨2, by decide⟩)) ∧
    (∀ {β : ℝ}, 108 ≤ β →
      wilsonProb4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D 2)
        {U | 8 / (3 : ℝ) ≤
          (3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
            (plaquetteHolonomy4D U (0, plane01_4D))} ≤ Real.exp (-63) ∧
      wilsonProb4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D 2)
        {U | ∃ z ∈ Subgroup.center (SUNGroup 3), z ≠ 1 ∧
          (3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
            (z⁻¹ * plaquetteHolonomy4D U (0, plane01_4D)) ≤ 1 / 150} ≤ Real.exp (-27)) ∧
    (∀ (c_rect A ρ : ℝ), 0 ≤ A → 0 ≤ ρ → ρ < 1 →
      1 / 2 < gradedKPDobrushinAlpha 3 1 c_rect A ρ) ∧
    (∀ k : ℕ,
      ∑ m ∈ Finset.range k,
        32 * ((2 * (3 ^ m * 1) : ℕ) : ℝ) ^ 4 *
          ((1 : ℝ) * (1 / 2 : ℝ) ^ (3 ^ m * ratio3WrappingPolymerCutoff 1 1 (1 / 2) + 1) /
            (1 - (1 / 2 : ℝ))) ≤ 1 / 720) ∧
    StrictMono (fiveDimClassicalIterCoupling 1 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have hsu2 := su2_postBulk_negTrace_exp_le_and_so3_blind_foil
  have hsu3 := sun_postBulk_centerCore_and_antipodal_exp_le (n := 3) (by decide)
  refine ⟨hsu2.2.1.trans hsu2.2.2.1.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    so3_not_simplyConnectedSpace_and_guard_refusal.1⟩
  · intro β hβ30
    exact (hsu2.2.2.2.2 (N := boxFull4D 2) (0, plane01_4D) (m₁ := 2) (m₂ := 2)
      rfl (by decide) rfl (by decide) 2 (by decide) (by decide) (by decide) hβ30).2
  · obtain ⟨hz1, hne1⟩ := (center_nontriv_iff_exists_sunCenterElem (n := 3) (by decide)
      (sunCenterElem 3 ⟨1, by decide⟩)).mpr ⟨⟨1, by decide⟩, by decide, rfl⟩
    exact hsu3.2.1 _ hz1 hne1
  · obtain ⟨hz2, hne2⟩ := (center_nontriv_iff_exists_sunCenterElem (n := 3) (by decide)
      (sunCenterElem 3 ⟨2, by decide⟩)).mpr ⟨⟨2, by decide⟩, by decide, rfl⟩
    exact hsu3.2.1 _ hz2 hne2
  · intro β hβ108
    have h4 : 4 * ((3 : ℕ) : ℝ) ^ 3 ≤ β := by norm_num at hβ108 ⊢; linarith
    have hp := hsu3.2.2.2 (N := boxFull4D 2) (0, plane01_4D) (m₁ := 2) (m₂ := 2)
      rfl (by decide) rfl (by decide) 2 (by decide) (by decide) (by decide) h4
    have h63 : (-7 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = -63 := by norm_num
    have h27 : (-3 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = -27 := by norm_num
    have h150 : (1 : ℝ) / (50 * ((3 : ℕ) : ℝ)) = 1 / 150 := by norm_num
    rw [h63, h27, h150] at hp
    exact hp
  · intro c_rect A ρ hA hρ0 hρ1
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    exact (singleStep_ratio3_oneLoop_violates_gradedKPDobrushin
      (sunFaithfulGaugeCarrier 3 (by decide))).1
      (by norm_num : (0 : ℝ) < 3) zero_le_one (le_rfl : (0 : ℝ) ≤ 0)
      (max_lt (by linarith) (by linarith) :
        max 1 (1 / (36 * (3 : ℝ)) + (1 : ℝ) * Real.log 3 + 0) < 1 + Real.log 3)
      (by simp only [one_mul, zero_div, sub_zero, add_sub_cancel_right]; exact le_rfl :
        (1 + Real.log 3) - (1 : ℝ) * Real.log 3 - 0 / (1 + Real.log 3) ≤ 1)
      c_rect A ρ hA hρ0 hρ1
  · exact (ratio3_wrapping_polymer_superexp_sum_le 1 zero_le_one
      (by norm_num) (by norm_num)).2
  · exact (af_linear_descent_invSq_sum_le_and_u1_5d_foils.2.2
      (c_5d := 1) (β₀ := 2) (by norm_num)).2.1

end

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D
