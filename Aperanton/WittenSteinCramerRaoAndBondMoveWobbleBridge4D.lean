/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BondMoveAllAxes4D

/-!
# A Cramér–Rao bound of a stiffness on a general measure space, the six words of `stepAll`,
  and a conditional step (`Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D`)

Texts of the session f0b73852 of 2026-12-06 (its `STAKES.md`, section 12, in the folder
`STDLIB/build/aperanton/gate2_agy_20261206`). At the landing this header and the import lines
were rewritten; the statements and the proofs are unchanged.

`(UNB)` is not proved. `(A)` is not proved.

## What this file proves

* `WSWB1` (`witten_stein_multimode_gram_bound`,
  `witten_stein_canonical_grad_cramer_rao_bound`): on any measure space with a nonnegative
  weight `w₀` of positive mass, if `κ = E₀[-g] - E₀[d₁²]` and the fields `S m`, `N m` satisfy
  the integration-by-parts identities `∫ w₀ (d₁ * S m) = ∫ w₀ (N m)`, then for every `η`:
  `κ ≤ E₀[-g] - (2 * ∑ m, η m * E₀[N m] - E₀[(∑ m, η m * S m)²])`; with one field and
  `N₁ ≥ 0` pointwise: `κ ≤ E₀[-g] - (E₀[N₁])² / E₀[S₁²]`. (Cauchy–Schwarz; `W = 0`.)
* `WSWB2` (`stepAll_const_eq_six_plane_words`, `exists_permPlane4D_from_plane01`,
  `planePartition4D_double_all_target_in_ccss_slot`): `BondMoveAllAxes4D.stepAll` on a weight
  that is the same on the six planes gives the six words of two convolutions and two squares;
  the six planes are one orbit of the permutations of the axes; a target plane can be carried
  to the slot of `plane01` before the step.
* `WSWB3` (`wobble_taylor_bridge_and_net_notch_rescue`): arithmetic on three real sequences.
  If `log_R_BM k - log_R_real (k + 1) = wob k`, `Δ_MK ≤ log_R_BM k - log_R_real k` and
  `wob k ≤ ε_wob < Δ_MK` for every `k`, then `log_R_real` rises by at least `Δ_MK - ε_wob`
  at every step.

## What this file does not prove

`WSWB1` is a statement about a general measure space: it binds neither `ymExpect4D` nor
`swapDefect4D`. Its use on the lattice measure is `SU2HaarLieIBPCasimirAndWittenStein4D`.
`WSWB3` names no lattice object, and its hypothesis `wob k ≤ ε_wob < Δ_MK` at every scale is
proved for no group. For the circle group at weak coupling the box's own step is zero, so
there the hypothesis fails with `ε_wob = Δ_MK`; the reading log's lines 2505, 1058 and 414
rule out an order between a box and its bond-moved image that holds for every compact group
(`STDLIB/build/aperanton/exothen2/unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`,
sections 2 and 4). No bound of a stiffness or of a twist ratio at any coupling is proved here.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D Aperanton.BondMoveAllAxes4D

noncomputable section

/-! ## Section 1 (`WSWB1`): Multi-Mode Witten–Stein Gram & Cramér–Rao Bounds -/

/-- **`WSWB1a` (`witten_stein_multimode_gram_bound`):**
    General `M`-mode Witten–Stein quadratic stiffness upper bound on `(Ω, μ)`.
    Replaces `∫ w₀ * (d₁ * S m)` by the kinematic commutator expectation `∫ w₀ * N m`
    without solving any differential equation or restricting `η : Fin M → ℝ`. -/
theorem witten_stein_multimode_gram_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w₀ g d₁ : Ω → ℝ) {M : ℕ} (S N : Fin M → Ω → ℝ) (κ : ℝ)
    (hw₀ : ∀ ω, 0 ≤ w₀ ω)
    (hZ₀ : 0 < ∫ ω, w₀ ω ∂μ)
    (hκ : κ = (∫ ω, w₀ ω * (-g ω) ∂μ) / (∫ ω, w₀ ω ∂μ) -
              (∫ ω, w₀ ω * (d₁ ω) ^ 2 ∂μ) / (∫ ω, w₀ ω ∂μ))
    (hd1_int : Integrable (fun ω ↦ w₀ ω * (d₁ ω) ^ 2) μ)
    (hS_int : ∀ m n : Fin M, Integrable (fun ω ↦ w₀ ω * (S m ω * S n ω)) μ)
    (hdS_int : ∀ m : Fin M, Integrable (fun ω ↦ w₀ ω * (d₁ ω * S m ω)) μ)
    (hstein : ∀ m : Fin M,
      (∫ ω, w₀ ω * (d₁ ω * S m ω) ∂μ) = ∫ ω, w₀ ω * N m ω ∂μ)
    (η : Fin M → ℝ) :
    let Z₀ := ∫ ω, w₀ ω ∂μ
    κ ≤ (∫ ω, w₀ ω * (-g ω) ∂μ) / Z₀ -
      (2 * ∑ m : Fin M, η m * ((∫ ω, w₀ ω * N m ω ∂μ) / Z₀) -
        (∫ ω, w₀ ω * (∑ m : Fin M, η m * S m ω) ^ 2 ∂μ) / Z₀) := by
  intro Z₀
  let L : Ω → ℝ := fun ω ↦ ∑ m : Fin M, η m * S m ω
  have hL2_eq : (fun ω ↦ w₀ ω * (L ω) ^ 2) =
      fun ω ↦ ∑ m : Fin M, ∑ n : Fin M, (η m * η n) * (w₀ ω * (S m ω * S n ω)) := by
    funext ω
    dsimp only [L]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hL2_int : Integrable (fun ω ↦ w₀ ω * (L ω) ^ 2) μ := by
    rw [hL2_eq]
    exact integrable_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ (hS_int m n).const_mul (η m * η n)
  have hdL_eq : (fun ω ↦ w₀ ω * (2 * d₁ ω * L ω)) =
      fun ω ↦ ∑ m : Fin M, (2 * η m) * (w₀ ω * (d₁ ω * S m ω)) := by
    funext ω
    dsimp only [L]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hdL_int : Integrable (fun ω ↦ w₀ ω * (2 * d₁ ω * L ω)) μ := by
    rw [hdL_eq]
    exact integrable_finsetSum _ fun m _ ↦ (hdS_int m).const_mul (2 * η m)
  have hdiff_nonneg : 0 ≤ ∫ ω, w₀ ω * (d₁ ω - L ω) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ mul_nonneg (hw₀ ω) (sq_nonneg _)
  have hsub_int :
      Integrable (fun ω ↦ w₀ ω * (d₁ ω) ^ 2 - w₀ ω * (2 * d₁ ω * L ω)) μ :=
    hd1_int.sub hdL_int
  have hpt : (fun ω ↦ w₀ ω * (d₁ ω - L ω) ^ 2) =
      fun ω ↦ (w₀ ω * (d₁ ω) ^ 2 - w₀ ω * (2 * d₁ ω * L ω)) +
        w₀ ω * (L ω) ^ 2 := by
    funext ω; ring
  have hexpand : (∫ ω, w₀ ω * (d₁ ω - L ω) ^ 2 ∂μ) =
      (∫ ω, w₀ ω * (d₁ ω) ^ 2 ∂μ) - (∫ ω, w₀ ω * (2 * d₁ ω * L ω) ∂μ) +
        (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ) := by
    rw [hpt, integral_add hsub_int hL2_int, integral_sub hd1_int hdL_int]
  have hcross : (∫ ω, w₀ ω * (2 * d₁ ω * L ω) ∂μ) =
      2 * ∑ m : Fin M, η m * (∫ ω, w₀ ω * N m ω ∂μ) := by
    rw [hdL_eq, integral_finsetSum _ fun m _ ↦ (hdS_int m).const_mul (2 * η m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, hstein m]
    ring
  have hnum_le : 2 * ∑ m : Fin M, η m * (∫ ω, w₀ ω * N m ω ∂μ) -
      (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ) ≤ ∫ ω, w₀ ω * (d₁ ω) ^ 2 ∂μ := by
    linarith [hdiff_nonneg, hexpand, hcross]
  have hdiv_le : (2 * ∑ m : Fin M, η m * (∫ ω, w₀ ω * N m ω ∂μ) -
      (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ)) / Z₀ ≤
        (∫ ω, w₀ ω * (d₁ ω) ^ 2 ∂μ) / Z₀ :=
    div_le_div_of_nonneg_right hnum_le hZ₀.le
  have hdiv_eq : (2 * ∑ m : Fin M, η m * (∫ ω, w₀ ω * N m ω ∂μ) -
      (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ)) / Z₀ =
      2 * ∑ m : Fin M, η m * ((∫ ω, w₀ ω * N m ω ∂μ) / Z₀) -
        (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ) / Z₀ := by
    rw [sub_div, mul_div_assoc, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hdiv_eq] at hdiv_le
  change κ ≤ (∫ ω, w₀ ω * (-g ω) ∂μ) / Z₀ -
    (2 * ∑ m : Fin M, η m * ((∫ ω, w₀ ω * N m ω ∂μ) / Z₀) -
      (∫ ω, w₀ ω * (L ω) ^ 2 ∂μ) / Z₀)
  linarith [hκ, hdiv_le]

/-- **`WSWB1b` (`witten_stein_canonical_grad_cramer_rao_bound`):**
    Single-mode canonical ansatz-free Witten–Stein Cramér–Rao bound
    (`N₁ ≥ 0` pointwise): proves both `0 ≤ E₀[N₁]` and the optimal Cramér–Rao
    quotient `κ ≤ E₀[-g] - (E₀[N₁])² / E₀[S₁²]`. -/
theorem witten_stein_canonical_grad_cramer_rao_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w₀ g d₁ S₁ N₁ : Ω → ℝ) (κ : ℝ)
    (hw₀ : ∀ ω, 0 ≤ w₀ ω)
    (hN₁ : ∀ ω, 0 ≤ N₁ ω)
    (hZ₀ : 0 < ∫ ω, w₀ ω ∂μ)
    (hS2_pos : 0 < ∫ ω, w₀ ω * (S₁ ω) ^ 2 ∂μ)
    (hκ : κ = (∫ ω, w₀ ω * (-g ω) ∂μ) / (∫ ω, w₀ ω ∂μ) -
              (∫ ω, w₀ ω * (d₁ ω) ^ 2 ∂μ) / (∫ ω, w₀ ω ∂μ))
    (hd1_int : Integrable (fun ω ↦ w₀ ω * (d₁ ω) ^ 2) μ)
    (hS2_int : Integrable (fun ω ↦ w₀ ω * (S₁ ω) ^ 2) μ)
    (hdS_int : Integrable (fun ω ↦ w₀ ω * (d₁ ω * S₁ ω)) μ)
    (hstein : (∫ ω, w₀ ω * (d₁ ω * S₁ ω) ∂μ) = ∫ ω, w₀ ω * N₁ ω ∂μ) :
    let Z₀ := ∫ ω, w₀ ω ∂μ
    0 ≤ (∫ ω, w₀ ω * N₁ ω ∂μ) / Z₀ ∧
    κ ≤ (∫ ω, w₀ ω * (-g ω) ∂μ) / Z₀ -
      ((∫ ω, w₀ ω * N₁ ω ∂μ) / Z₀) ^ 2 /
        ((∫ ω, w₀ ω * (S₁ ω) ^ 2 ∂μ) / Z₀) := by
  intro Z₀
  have hN_nonneg : 0 ≤ (∫ ω, w₀ ω * N₁ ω ∂μ) / Z₀ :=
    div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hw₀ ω) (hN₁ ω)) hZ₀.le
  let eN := (∫ ω, w₀ ω * N₁ ω ∂μ) / Z₀
  let eS2 := (∫ ω, w₀ ω * (S₁ ω) ^ 2 ∂μ) / Z₀
  have heS2_pos : 0 < eS2 := div_pos hS2_pos hZ₀
  have hS_int_1 : ∀ m n : Fin 1, Integrable (fun ω ↦ w₀ ω * (S₁ ω * S₁ ω)) μ :=
    fun _ _ ↦ hS2_int.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp; ring)
  have h1 := witten_stein_multimode_gram_bound μ w₀ g d₁ (fun _ : Fin 1 ↦ S₁)
    (fun _ : Fin 1 ↦ N₁) κ hw₀ hZ₀ hκ hd1_int hS_int_1 (fun _ ↦ hdS_int)
    (fun _ ↦ hstein) (fun _ ↦ eN / eS2)
  dsimp only [] at h1
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have hsq_pull : (∫ ω, w₀ ω * (eN / eS2 * S₁ ω) ^ 2 ∂μ) / Z₀ =
      (eN / eS2) ^ 2 * eS2 := by
    have hpt : (fun ω ↦ w₀ ω * (eN / eS2 * S₁ ω) ^ 2) =
        fun ω ↦ (eN / eS2) ^ 2 * (w₀ ω * (S₁ ω) ^ 2) := funext fun ω ↦ by ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  rw [hsq_pull] at h1
  have halg : 2 * (eN / eS2 * eN) - (eN / eS2) ^ 2 * eS2 = eN ^ 2 / eS2 := by
    field_simp [heS2_pos.ne']
    ring
  refine ⟨hN_nonneg, ?_⟩
  change κ ≤ (∫ ω, w₀ ω * (-g ω) ∂μ) / Z₀ - eN ^ 2 / eS2
  linarith [h1, halg]

/-! ## Section 2 (`WSWB2`): `BondMoveAllAxes4D.stepAll` Six-Plane Words & `CCSS` Slot Orbit -/

/-- Pointwise squaring (`S`: stacking / tidying step) on a group weight. -/
def opS {G : Type*} (f : G → ℝ) : G → ℝ := fun g ↦ (f g) ^ 2

/-- Normalized Haar convolution square (`C`: serial joining / cutting step) on a group weight. -/
def opC (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : G → ℝ) : G → ℝ := hconv G f f

/-- The six explicit coordinate planes of `Plane4`. -/
def plane01 : Plane4 := ⟨(0, 1), by decide⟩
def plane02 : Plane4 := ⟨(0, 2), by decide⟩
def plane03 : Plane4 := ⟨(0, 3), by decide⟩
def plane12 : Plane4 := ⟨(1, 2), by decide⟩
def plane13 : Plane4 := ⟨(1, 3), by decide⟩
def plane23 : Plane4 := ⟨(2, 3), by decide⟩

/-- **`WSWB2a` (`stepAll_const_eq_six_plane_words`):**
    Exact decomposition of `BondMoveAllAxes4D.stepAll` across the six planes of `Plane4` into
    the six distinct `(2 C, 2 S)` words. In particular, `plane01` receives `S ∘ S ∘ C ∘ C`
    (convolve twice FIRST, then square twice — monotone from `k = 1`), whereas `plane23`
    receives `C ∘ C ∘ S ∘ S` (square twice first, then convolve twice). -/
theorem stepAll_const_eq_six_plane_words
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (w₀ : G → ℝ) :
    stepAll G (fun _ ↦ w₀) plane01 = opS (opS (opC G (opC G w₀))) ∧
    stepAll G (fun _ ↦ w₀) plane02 = opS (opC G (opS (opC G w₀))) ∧
    stepAll G (fun _ ↦ w₀) plane03 = opC G (opS (opS (opC G w₀))) ∧
    stepAll G (fun _ ↦ w₀) plane12 = opS (opC G (opC G (opS w₀))) ∧
    stepAll G (fun _ ↦ w₀) plane13 = opC G (opS (opC G (opS w₀))) ∧
    stepAll G (fun _ ↦ w₀) plane23 = opC G (opC G (opS (opS w₀))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [stepAll, stepAx, plane01, plane02, plane03, plane12, plane13, plane23,
       axisIn, or_true, true_or, ↓reduceIte];
     rfl)

/-- **`WSWB2b` (`exists_permPlane4D_from_plane01`):**
    `Plane4` is a single `Equiv.Perm (Fin 4)` orbit of `plane01`: every coordinate plane `p`
    can be moved into the `CCSS` slot `plane01` by an axis permutation `σ`. -/
theorem exists_permPlane4D_from_plane01 :
    ∀ p : Plane4, ∃ σ : Equiv.Perm (Fin 4), permPlane4D σ plane01 = p := by
  decide

/-- **`WSWB2c` (`planePartition4D_double_all_target_in_ccss_slot`):**
    For **any** compact group `G`, any `GoodWeight G w`, all box sides `N`, and **any** chosen
    target plane `p_* : Plane4`, there exists an axis permutation `σ` such that `Z[w; 2 N]` is
    bounded above (with no constant) by the `N ∘ σ` coarse partition function of `stepAll` on
    the `σ`-permuted weight `w'`, AND on `plane01` that coarse weight is literally
    `opS (opS (opC G (opC G (w p_*))))` (`C ∘ C` acting BEFORE `S ∘ S` on `w p_*`!). -/
theorem planePartition4D_double_all_target_in_ccss_slot
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {w : Plane4 → G → ℝ} (hw : GoodWeight G w)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (p_star : Plane4) :
    ∃ σ : Equiv.Perm (Fin 4),
      letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
      let w' : Plane4 → G → ℝ := fun pl ↦ w (permPlane4D σ pl)
      planePartition4D G w (fun μ ↦ 2 * N μ) ≤
        planePartition4D G (stepAll G w') (N ∘ σ) ∧
      stepAll G w' plane01 = opS (opS (opC G (opC G (w p_star)))) := by
  obtain ⟨σ, hσ⟩ := exists_permPlane4D_from_plane01 p_star
  refine ⟨σ, ?_⟩
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  let _ : ∀ μ, NeZero (((fun ν ↦ 2 * N ν) ∘ σ) μ) :=
    fun μ ↦ inferInstanceAs (NeZero (2 * N (σ μ)))
  have hperm := planePartition4D_perm_axes G hw.inv (fun ν ↦ 2 * N ν) σ
  have hdouble := planePartition4D_double_all G (hw.perm G σ) (N ∘ σ)
  have hbound : planePartition4D G w (fun μ ↦ 2 * N μ) ≤
      planePartition4D G (stepAll G (fun pl ↦ w (permPlane4D σ pl))) (N ∘ σ) := by
    rw [← hperm]
    exact hdouble
  have hslot : stepAll G (fun pl ↦ w (permPlane4D σ pl)) plane01 =
      opS (opS (opC G (opC G (w p_star)))) := by
    have h01 : stepAll G (fun pl ↦ w (permPlane4D σ pl)) plane01 =
        opS (opS (opC G (opC G (w (permPlane4D σ plane01))))) := by
      unfold stepAll stepAx opS opC plane01 axisIn
      simp
    rw [h01, hσ]
  exact ⟨hbound, hslot⟩

/-! ## Section 3 (`WSWB3`): Exact Wobble Bridge & Net-Notch Rescue Lemma -/

/-- **`WSWB3` (`wobble_taylor_bridge_and_net_notch_rescue`):**
    1. **Single-doubling Net-Notch Rescue:** Suppose `log_R_BM k - log_R_real (k + 1) = wob k`
       (the exact wobble integral from `PoC-8`) and `stepAll` advances by
       `Δ_MK ≤ log_R_BM k - log_R_real k`. Even when `0 < wob k` (a fault increases staggered
       variance at crossover, as found in `PoC-8` at `b = 1.0, 1.6`), any bound `wob k ≤ ε_wob`
       with `ε_wob < Δ_MK` guarantees a strictly positive real-lattice step
       `0 < Δ_MK - ε_wob ≤ log_R_real (k + 1) - log_R_real k`!
    2. **Multi-doubling Termination:** Iterating `K` doublings gives
       `log_R_real 0 + K * (Δ_MK - ε_wob) ≤ log_R_real K`, reaching any cold bar `B_cold`. -/
theorem wobble_taylor_bridge_and_net_notch_rescue
    (log_R_real log_R_BM wob : ℕ → ℝ) (Δ_MK ε_wob : ℝ)
    (hbridge : ∀ k : ℕ, log_R_BM k - log_R_real (k + 1) = wob k)
    (hmk : ∀ k : ℕ, Δ_MK ≤ log_R_BM k - log_R_real k)
    (hwob : ∀ k : ℕ, wob k ≤ ε_wob)
    (hnet : ε_wob < Δ_MK) :
    0 < Δ_MK - ε_wob ∧
    (∀ k : ℕ, Δ_MK - ε_wob ≤ log_R_real (k + 1) - log_R_real k) ∧
    (∀ K : ℕ, log_R_real 0 + (K : ℝ) * (Δ_MK - ε_wob) ≤ log_R_real K) ∧
    (∀ B_cold : ℝ, ∃ K : ℕ, B_cold ≤ log_R_real K) := by
  have hpos : 0 < Δ_MK - ε_wob := sub_pos.mpr hnet
  have hstep : ∀ k : ℕ, Δ_MK - ε_wob ≤ log_R_real (k + 1) - log_R_real k := fun k ↦ by
    linarith [hbridge k, hmk k, hwob k]
  have hiter : ∀ K : ℕ, log_R_real 0 + (K : ℝ) * (Δ_MK - ε_wob) ≤ log_R_real K := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
        have hk := hstep k
        push_cast
        linarith
  refine ⟨hpos, hstep, hiter, fun B_cold ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((B_cold - log_R_real 0) / (Δ_MK - ε_wob))
  refine ⟨K, ?_⟩
  have hmul : B_cold - log_R_real 0 ≤ (K : ℝ) * (Δ_MK - ε_wob) :=
    ((div_lt_iff₀ hpos).mp hK).le
  linarith [hiter K, hmul]

end

end Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D
